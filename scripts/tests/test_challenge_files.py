#!/usr/bin/env python3
"""Runs the build-configuration check of `.github/workflows/challenge-files.yml` on small
repositories made here; no network calls.

The check is the Python script in that workflow's `run` step. This file takes it out of the
workflow's text and runs it as the workflow does: with a repository `pr` in the working directory,
and the head commit and the commits the pull request branched off at as arguments. The check asks
GitHub, with `gh api`, where the packages' commits are and what Mathlib's manifest lists; here a
stand-in `gh` answers from `GITHUB` below.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import textwrap
import tomllib
import unittest

WORKFLOW = Path(__file__).resolve().parents[2] / ".github" / "workflows" / "challenge-files.yml"
CHANGED = "changes lakefile.toml other than"
ADDED = "The added requirement"


def script():
    lines = WORKFLOW.read_text().splitlines()
    start = next(i for i, line in enumerate(lines) if line.rstrip().endswith("<<'PY' || status=1"))
    end = next(i for i in range(start + 1, len(lines)) if lines[i].strip() == "PY")
    return textwrap.dedent("\n".join(lines[start + 1:end])) + "\n"


def require(name, git, rev="0" * 40, more=""):
    return f'[[require]]\nname = "{name}"\ngit = {git if git.startswith("{") else json.dumps(git)}\nrev = "{rev}"\n{more}\n'


MATHLIB = require("mathlib", "https://github.com/leanprover-community/mathlib4")
TAUCETI = require("TauCeti", "https://github.com/TauCetiProject/TauCeti")
BATTERIES = require("batteries", "https://github.com/leanprover-community/batteries")


def lakefile(*requires, top='name = "GRH"\nsrcDir = "src"\n', exe="cache"):
    return (f'{top}\n{"".join(requires)}[[lean_lib]]\nname = "Main"\n\n'
            f'[[lean_exe]]\nname = "{exe}"\nroot = "Cache"\n')


def package(name, url, rev="0" * 40, **fields):
    """A package as Lake lists it in lake-manifest.json."""
    return {"url": url, "type": "git", "subDir": None, "scope": "", "rev": rev, "name": name,
            "manifestFile": "lake-manifest.json", "inputRev": rev, "inherited": False,
            "configFile": "lakefile.toml", **fields}


# Batteries as Mathlib's manifest lists it, and as ours lists it once inherited from Mathlib.
BATTERIES_OF_MATHLIB = package("batteries", "https://github.com/leanprover-community/batteries", "b" * 40,
                               scope="leanprover-community", inputRev="main")
INHERITED = dict(BATTERIES_OF_MATHLIB, inherited=True)


def packages(text):
    """The packages of the manifest that Lake would write for the lakefile `text`: those it requires,
    with the `rev` they give, and Batteries inherited from Mathlib unless it requires that itself."""
    own = [package(require["name"], require["git"], require.get("rev", "0" * 40))
           for require in tomllib.loads(text).get("require", [])
           if isinstance(require.get("name"), str) and isinstance(require.get("git"), str)]
    return own + [dict(INHERITED)] * all(listed["name"] != "batteries" for listed in own)


def manifest(packages):
    return json.dumps({"version": "1.1.0", "packagesDir": ".lake/packages", "packages": packages})


# What the stand-in `gh` answers: the commits on each default branch, the commits under each tag,
# and Mathlib's manifest.
GITHUB = {"branch": ["0" * 40, "1" * 40, "b" * 40], "tags": {"v1": ["2" * 40]},
          "manifest": manifest([BATTERIES_OF_MATHLIB])}

GH = r"""#!/usr/bin/env python3
import json, os, re, sys
github = json.loads(os.environ["FAKE_GITHUB"])
path = next(arg for arg in sys.argv[2:] if arg.startswith("repos/"))
if match := re.fullmatch(r"repos/[^/]+/[^/]+", path):
    print(json.dumps({"default_branch": "main"}))
elif match := re.fullmatch(r"repos/[^/]+/[^/]+/compare/(.+)\.\.\.([0-9a-f]{40})\?per_page=1", path):
    base, rev = match.groups()
    tag = base.removeprefix("refs/tags/")
    revs = github["branch"] if base == "main" else github["tags"].get(tag) if tag != base else None
    if revs is None:
        sys.exit("gh: Not Found (HTTP 404)")
    print("behind" if rev in revs else "diverged")
elif re.fullmatch(r"repos/leanprover-community/mathlib4/contents/lake-manifest.json\?ref=[0-9a-f]{40}", path):
    if github["manifest"] is None:
        sys.exit("gh: Not Found (HTTP 404)")
    print(github["manifest"])
else:
    sys.exit(f"gh: unexpected request {path}")
"""

BASE = lakefile(MATHLIB, TAUCETI)


def changing(name, **fields):
    """An edit of lake-manifest.json that changes these fields of the package `name`."""
    return lambda listed: next(entry for entry in listed if entry["name"] == name).update(fields)


class BuildConfiguration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.script = script()

    def check(self, head, *bases, edit=None, text=None, github=GITHUB):
        """The check's exit code and output for a pull request whose `lakefile.toml` is `head` and
        that branched off at commits whose `lakefile.toml` are `bases`. Each lake-manifest.json is
        the one Lake would write, except that `edit` changes the packages of the head's, or `text`
        replaces it."""
        with tempfile.TemporaryDirectory() as folder:
            repo = Path(folder, "pr")
            repo.mkdir()

            def git(*args):
                return subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@example.com", *args],
                                      cwd=repo, capture_output=True, text=True, check=True).stdout.strip()

            def commit(lakefile, edit=None, text=None):
                listed = packages(lakefile)
                if edit:
                    edit(listed)
                (repo / "lakefile.toml").write_text(lakefile)
                (repo / "lake-manifest.json").write_text(text or manifest(listed))
                (repo / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n")
                git("add", "-A")
                git("commit", "-q", "--allow-empty", "-m", "files")
                return git("rev-parse", "HEAD")

            git("init", "-q")
            forks = [commit(base) for base in bases]
            bin = Path(folder, "bin")
            bin.mkdir()
            (bin / "gh").write_text(GH)
            (bin / "gh").chmod(0o755)
            env = dict(os.environ, PATH=f"{bin}{os.pathsep}{os.environ['PATH']}", FAKE_GITHUB=json.dumps(github))
            run = subprocess.run([sys.executable, "-I", "-", commit(head, edit, text), *forks], cwd=folder,
                                 input=self.script, capture_output=True, text=True, env=env)
            self.assertIn(run.returncode, (0, 1), run.stderr)
            return run.returncode, run.stdout

    def passes(self, head, *bases, **options):
        code, output = self.check(head, *(bases or (BASE,)), **options)
        self.assertEqual((code, output.count("::error")), (0, 0), output)

    def fails(self, message, head, *bases, **options):
        code, output = self.check(head, *(bases or (BASE,)), **options)
        self.assertEqual(code, 1, output)
        self.assertIn(message, output)
        return output

    def test_what_passed_before_still_passes(self):
        self.passes(BASE)
        self.passes(lakefile(require("mathlib", "https://github.com/leanprover-community/mathlib4", "1" * 40), TAUCETI))
        self.passes(lakefile(MATHLIB, TAUCETI, exe="other"))

    def test_what_failed_before_still_fails(self):
        self.fails(CHANGED, lakefile(MATHLIB, TAUCETI, top='name = "GRH"\nsrcDir = "elsewhere"\n'))
        self.fails("The package package is not a Git repository", BASE,
                   edit=lambda listed: listed.append(package("package", "https://github.com/someone/package")))

    def test_a_requirement_of_a_trusted_repository_may_be_added(self):
        for head in (lakefile(MATHLIB, TAUCETI, BATTERIES), lakefile(MATHLIB, BATTERIES, TAUCETI),
                     lakefile(BATTERIES, MATHLIB, TAUCETI)):
            with self.subTest(head=head):
                self.passes(head)
        # One listed by its exact address, and a requirement that only one of two merge bases has.
        self.passes(BASE, lakefile(MATHLIB))
        self.passes(BASE, lakefile(MATHLIB), BASE)
        self.passes(lakefile(MATHLIB, TAUCETI, BATTERIES), lakefile(MATHLIB), BASE)

    def test_an_added_requirement_must_be_plain_and_trusted(self):
        for added in (
                require("package", "https://github.com/someone/package"),
                require("package", "https://github.com/leanprover/../someone/package"),
                require("package", "https://github.com/TauCetiProject/TauCeti.git"),
                require("package", "git@github.com:leanprover-community/batteries"),
                require("batteries", '{ url = "https://github.com/leanprover-community/batteries" }'),
                require("batteries", "https://github.com/leanprover-community/batteries", more='subDir = "inner"'),
                require("batteries", "https://github.com/leanprover-community/batteries", more='scope = "someone"'),
                require("batteries", "https://github.com/leanprover-community/batteries", more='path = "../copy"'),
                '[[require]]\nname = "batteries"\npath = "../copy"\n\n',
                '[[require]]\nname = "batteries"\nscope = "leanprover-community"\n\n',
                '[[require]]\ngit = "https://github.com/leanprover-community/batteries"\n\n',
                require("mathlib", "https://github.com/leanprover-community/batteries"),
                MATHLIB,
        ):
            with self.subTest(added=added):
                output = self.fails(ADDED, lakefile(MATHLIB, TAUCETI, added))
                self.assertNotIn(CHANGED, output)

    def test_the_requirements_already_there_stay(self):
        for head in (
                lakefile(MATHLIB),
                lakefile(TAUCETI, MATHLIB),
                lakefile(MATHLIB, require("TauCeti", "https://github.com/leanprover-community/batteries")),
                lakefile(MATHLIB, require("Other", "https://github.com/TauCetiProject/TauCeti")),
                lakefile(MATHLIB, require("TauCeti", "https://github.com/TauCetiProject/TauCeti", more='subDir = "inner"')),
                lakefile(require("mathlib", "https://github.com/leanprover-community/mathlib4", more='path = "../copy"'), TAUCETI),
                lakefile(MATHLIB, BATTERIES),
        ):
            with self.subTest(head=head):
                self.fails(CHANGED, head)
        # Relative to one of two merge bases.
        self.fails(CHANGED, lakefile(MATHLIB), lakefile(MATHLIB), BASE)


    def test_a_package_is_listed_once(self):
        self.fails("lists the package mathlib more than once", BASE,
                   edit=lambda listed: listed.insert(0, package("mathlib", "https://github.com/leanprover-community/batteries")))
        # Lake writes «» around a name that is not an identifier.
        self.fails("lists the package mathlib more than once", BASE,
                   edit=lambda listed: listed.append(package("«mathlib»", "https://github.com/leanprover-community/mathlib4")))
        self.fails("gives a key twice", BASE,
                   text=manifest(packages(BASE)).replace('"version": "1.1.0"', '"version": "1.1.0", "version": "1.1.0"'))

    def test_where_lake_loads_a_package_from_stays(self):
        for field, value in (("subDir", "../../src"), ("configFile", "lakefile.lean"), ("manifestFile", "other.json")):
            with self.subTest(field=field):
                self.fails("changes configFile, subDir or manifestFile of the package TauCeti", BASE,
                           edit=changing("TauCeti", **{field: value}))
                # A new package has the defaults.
                self.fails("changes configFile, subDir or manifestFile of the package batteries",
                           lakefile(MATHLIB, TAUCETI, BATTERIES), edit=changing("batteries", **{field: value}))

    def test_a_package_is_required_or_inherited(self):
        self.fails("The package other is neither required in lakefile.toml nor inherited from Mathlib", BASE,
                   edit=lambda listed: listed.append(package("other", "https://github.com/leanprover-community/batteries")))
        self.fails("lakefile.toml requires TauCeti, but lake-manifest.json does not list it", BASE,
                   edit=lambda listed: listed.remove(next(entry for entry in listed if entry["name"] == "TauCeti")))

    def test_a_required_package_is_published(self):
        unpublished = "The rev of the package mathlib is not a commit on the default branch"
        self.fails(unpublished, BASE, edit=changing("mathlib", rev="3" * 40))
        self.fails(unpublished, BASE, edit=changing("mathlib", rev="main"))
        # A commit under a tag, named by inputRev.
        self.passes(BASE, edit=changing("mathlib", rev="2" * 40, inputRev="v1"))
        self.fails(unpublished, BASE, edit=changing("mathlib", rev="2" * 40, inputRev="v2"))
        self.fails(unpublished, BASE, edit=changing("mathlib", rev="2" * 40, inputRev="../pull/1/head"))

    def test_inherited_packages_are_as_in_mathlib(self):
        differs = "The package batteries is not listed as it is in Mathlib's lake-manifest.json"
        self.fails(differs, BASE, edit=changing("batteries", rev="0" * 40))
        self.fails(differs, BASE, edit=changing("batteries", subDir="../../src"))
        self.fails(differs, BASE, edit=changing("batteries", url="https://github.com/leanprover-community/mathlib4"))
        self.fails("The package other is not listed as it is in Mathlib's", BASE,
                   edit=lambda listed: listed.append(dict(INHERITED, name="other")))
        self.fails("there is no published Mathlib to compare them with", BASE, edit=changing("mathlib", rev="3" * 40))
        self.fails("The check could not finish", BASE, github=dict(GITHUB, manifest=None))


if __name__ == "__main__":
    unittest.main()
