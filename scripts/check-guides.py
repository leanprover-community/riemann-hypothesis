#!/usr/bin/env python3
"""Check that INDEX.md, CONTENTS.md, and REFERENCES.md match the Lean source tree (#17446)."""

from __future__ import annotations

import re
import sys
from pathlib import Path

PATH_REF_RE = re.compile(r"`((?:New|Lib)/[A-Za-z0-9_/]+)`")
DOT_REF_RE = re.compile(r"`((?:New|Lib)\.[A-Za-z0-9_.']+)`")


def collect_source_tree(src_dir: Path) -> tuple[set[str], set[str]]:
    """Return (modules, directories) relative to src_dir without .lean extension."""
    modules: set[str] = set()
    dirs: set[str] = set()
    for p in src_dir.rglob("*.lean"):
        rel = p.relative_to(src_dir).with_suffix("")
        modules.add(rel.as_posix())
        for parent in rel.parents:
            if parent.as_posix() != ".":
                dirs.add(parent.as_posix())
    return modules, dirs


def check_guide_file(
    doc_path: Path, modules: set[str], dirs: set[str]
) -> list[str]:
    """Return error strings for any missing module/dir/prefix reference in doc_path."""
    errors: list[str] = []
    if not doc_path.exists():
        return [f"{doc_path.name}: file not found"]

    for lineno, line in enumerate(doc_path.read_text(encoding="utf-8").splitlines(), 1):
        for m in PATH_REF_RE.finditer(line):
            ref = m.group(1)
            if ref not in modules and ref not in dirs:
                errors.append(f"{doc_path.name}:{lineno}: missing path `{ref}`")
        for m in DOT_REF_RE.finditer(line):
            ref = m.group(1)
            parts = ref.split(".")
            if not any("/".join(parts[:k]) in modules for k in range(len(parts), 1, -1)):
                # Allow references to declarations inside `namespace New` (e.g. `New.CMLattice.*`)
                if parts[0] not in {"New", "Lib"} or len(parts) < 2:
                    errors.append(f"{doc_path.name}:{lineno}: missing module prefix `{ref}`")
    return errors


def check_undocumented_modules(
    contents_path: Path, modules: set[str], ignored: set[str] | None = None
) -> list[str]:
    """Return modules in src/ that are not mentioned in CONTENTS.md."""
    if not contents_path.exists():
        return []
    ignored = ignored or {"Main", "Statements"}
    documented: set[str] = set()
    for line in contents_path.read_text(encoding="utf-8").splitlines():
        for m in PATH_REF_RE.finditer(line):
            documented.add(m.group(1))
    return sorted(modules - documented - ignored)


def main(repo_root: Path | None = None) -> int:
    root = repo_root or Path(__file__).resolve().parent.parent
    src_dir = root / "src"
    modules, dirs = collect_source_tree(src_dir)

    errors: list[str] = []
    for name in ("INDEX.md", "CONTENTS.md", "REFERENCES.md"):
        errors.extend(check_guide_file(root / name, modules, dirs))

    undocumented = check_undocumented_modules(root / "CONTENTS.md", modules)
    for mod in undocumented:
        errors.append(f"CONTENTS.md: missing module `{mod}`")

    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        return 1
    print(f"All guides match src/ ({len(modules)} modules checked).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
