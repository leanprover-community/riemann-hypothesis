#!/usr/bin/env python3
"""Check that the guides name only files that exist, and that CONTENTS.md lists every module.

Two checks, without building Lean:

  paths     every backticked path `Lib/...`, `New/...` or `src/...`, and every link target
            under `src/`, in INDEX.md, CONTENTS.md and REFERENCES.md names a file or a folder
            under `src` (a module path may omit `.lean`); in a table row that starts with a
            folder, as in `| `Lib/General/Groups` | `CharacterTheory`, ... |`, each further
            backticked name without a slash is a file of that folder;
  contents  every Lean file under `src/Lib` and `src/New` is named in CONTENTS.md.

Usage, from the repository root:

    python3 scripts/guide-paths.py

It prints one line per problem and exits with status 1 if there is any.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

GUIDES = ("INDEX.md", "CONTENTS.md", "REFERENCES.md")
# A backticked path, with an optional `src/` and `.lean`, and a link target under `src/`.
BACKTICK_PATH = re.compile(r"`((?:src/)?(?:Lib|New)/[^`\s]*)`")
LINK_PATH = re.compile(r"\]\((src/[^)#\s]+)")
FOLDER_ROW = re.compile(r"^\|\s*`((?:src/)?(?:Lib|New)/[^`\s]*)`\s*\|(.*)$")


def module_of(path: str) -> str:
    """`src/Lib/A/B.lean` and `Lib/A/B` both give `Lib/A/B`."""
    return path.removeprefix("src/").removesuffix(".lean").rstrip("/")


def path_problems(root: Path, guides=GUIDES) -> list[str]:
    src = root / "src"
    problems = []
    for name in guides:
        guide = root / name
        if not guide.is_file():
            problems.append(f"{name}: missing")
            continue
        for i, line in enumerate(guide.read_text(encoding="utf-8").splitlines(), 1):
            for m in [*BACKTICK_PATH.finditer(line), *LINK_PATH.finditer(line)]:
                target = module_of(m.group(1))
                if not ((src / f"{target}.lean").is_file() or (src / target).is_dir()):
                    problems.append(f"{name}:{i}: `{m.group(1)}` names no file or folder in src")
            row = FOLDER_ROW.match(line)
            if row and (src / module_of(row.group(1))).is_dir():
                folder = module_of(row.group(1))
                for f in re.findall(r"`([^`/\s]+)`", row.group(2)):
                    if not (src / folder / f"{f}.lean").is_file():
                        problems.append(f"{name}:{i}: `{f}` is no file of `{folder}`")
    return problems


def contents_problems(root: Path) -> list[str]:
    contents = root / "CONTENTS.md"
    if not contents.is_file():
        return ["CONTENTS.md: missing"]
    named = {module_of(m.group(1)) for m in BACKTICK_PATH.finditer(
        contents.read_text(encoding="utf-8"))}
    problems = []
    for folder in ("Lib", "New"):
        for f in sorted((root / "src" / folder).rglob("*.lean")):
            module = f.relative_to(root / "src").with_suffix("").as_posix()
            if module not in named:
                problems.append(f"CONTENTS.md: `{module}` is not listed")
    return problems


def main() -> int:
    # The Windows console code page cannot encode most mathematical symbols.
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--root", type=Path, default=Path("."), help="the repository root")
    args = ap.parse_args()
    problems = path_problems(args.root) + contents_problems(args.root)
    for p in problems:
        print(p)
    print(f"{len(problems)} problem(s)", file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
