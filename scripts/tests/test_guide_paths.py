#!/usr/bin/env python3
"""Checks of scripts/guide-paths.py on small repositories written to a temporary directory.

The stale paths are those that #17444 removed from the guides."""
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "guide-paths.py"
spec = importlib.util.spec_from_file_location("guide_paths", SCRIPT)
guide_paths = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guide_paths)

FILES = ["Lib/SiegelWeil/OneVector/SiegelClassSum.lean", "Lib/General/Groups/CharacterTheory.lean",
         "New/Reduction/MainInequality.lean"]
CONTENTS = """\
- `Lib/SiegelWeil/OneVector/SiegelClassSum` (649): Siegel's class sum formula
- `Lib/General/Groups/CharacterTheory` (100): Characters
- `New/Reduction/MainInequality` (300): The main inequality
"""


class GuidePathsTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        for f in FILES:
            (self.root / "src" / f).parent.mkdir(parents=True, exist_ok=True)
            (self.root / "src" / f).write_text("", encoding="utf-8")
        self.write("CONTENTS.md", CONTENTS)
        self.write("INDEX.md", "")
        self.write("REFERENCES.md", "")

    def tearDown(self):
        self.tmp.cleanup()

    def write(self, name, text):
        (self.root / name).write_text(text, encoding="utf-8")

    def test_existing_paths_in_every_form(self):
        self.write("INDEX.md",
                   "| result | `Lib/SiegelWeil/OneVector/SiegelClassSum` | `New/Reduction` |\n"
                   "See `src/New/Reduction/MainInequality.lean` and "
                   "[the inequality](src/New/Reduction/MainInequality.lean#L3).\n")
        self.assertEqual(guide_paths.path_problems(self.root), [])

    def test_deleted_modules_of_17444(self):
        self.write("INDEX.md", "| Kneser's neighbours | `Lib/SiegelWeil/NeighbourLattices` |  |\n")
        self.write("REFERENCES.md",
                   "| Harish-Chandra | work found | `New/Appendix/DiscreteSeries/OneMinor` |\n")
        self.assertEqual(guide_paths.path_problems(self.root), [
            "INDEX.md:1: `Lib/SiegelWeil/NeighbourLattices` names no file or folder in src",
            "REFERENCES.md:1: `New/Appendix/DiscreteSeries/OneMinor` names no file or folder "
            "in src"])

    def test_broken_link(self):
        self.write("INDEX.md", "[gone](src/New/Determinant/Exchange/ConeImage.lean)\n")
        self.assertEqual(guide_paths.path_problems(self.root), [
            "INDEX.md:1: `src/New/Determinant/Exchange/ConeImage.lean` names no file or "
            "folder in src"])

    def test_files_of_a_folder_row(self):
        # The row of the general lemmas in INDEX.md that #17444 removed.
        self.write("INDEX.md", "| `Lib/General/Groups` | `CharacterTheory` |\n"
                               "| `Lib/SiegelWeil/OneVector` | `ResidueClasses` |\n")
        self.assertEqual(guide_paths.path_problems(self.root), [
            "INDEX.md:2: `ResidueClasses` is no file of `Lib/SiegelWeil/OneVector`"])

    def test_module_missing_from_contents(self):
        self.assertEqual(guide_paths.contents_problems(self.root), [])
        new = self.root / "src" / "Lib" / "SiegelWeil" / "RallisInner" / "DualDatum.lean"
        new.parent.mkdir(parents=True)
        new.write_text("", encoding="utf-8")
        self.assertEqual(guide_paths.contents_problems(self.root), [
            "CONTENTS.md: `Lib/SiegelWeil/RallisInner/DualDatum` is not listed"])

    def test_exit_status(self):
        def run():
            return subprocess.run([sys.executable, "-I", str(SCRIPT), "--root", str(self.root)],
                                  capture_output=True, text=True, encoding="utf-8")
        self.assertEqual(run().returncode, 0)
        self.write("INDEX.md", "`Lib/Adelic/Witt/SmoothWitt`\n")
        self.assertEqual(run().returncode, 1)


if __name__ == "__main__":
    unittest.main()
