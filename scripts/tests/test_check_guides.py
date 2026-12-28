"""Tests for scripts/check-guides.py."""

from __future__ import annotations

import importlib.util
import tempfile
import unittest
from pathlib import Path

SCRIPT_PATH = Path(__file__).resolve().parent.parent / "check-guides.py"
SPEC = importlib.util.spec_from_file_location("check_guides", SCRIPT_PATH)
assert SPEC and SPEC.loader
check_guides = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(check_guides)


def _setup_repo(tmp_path: Path) -> Path:
    (tmp_path / "src" / "New" / "Foo").mkdir(parents=True)
    (tmp_path / "src" / "Lib" / "Bar").mkdir(parents=True)
    (tmp_path / "src" / "New" / "Foo" / "Baz.lean").write_text("-- ok\n")
    (tmp_path / "src" / "Lib" / "Bar" / "Qux.lean").write_text("-- ok\n")
    (tmp_path / "src" / "Main.lean").write_text("-- main\n")
    (tmp_path / "src" / "Statements.lean").write_text("-- stmts\n")
    return tmp_path


class TestCheckGuides(unittest.TestCase):
    def test_passes_when_guides_match(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = _setup_repo(Path(tmp))
            (repo / "INDEX.md").write_text("- `New/Foo/Baz` and `Lib/Bar`\n")
            (repo / "CONTENTS.md").write_text("- `New/Foo/Baz`\n- `Lib/Bar/Qux`\n")
            (repo / "REFERENCES.md").write_text("- `Lib/Bar/Qux`\n")
            self.assertEqual(check_guides.main(repo), 0)

    def test_fails_on_missing_path_and_undocumented_module(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = _setup_repo(Path(tmp))
            (repo / "INDEX.md").write_text("- `New/Foo/Deleted`\n")
            (repo / "CONTENTS.md").write_text("- `New/Foo/Baz`\n")
            (repo / "REFERENCES.md").write_text("")
            self.assertEqual(check_guides.main(repo), 1)


if __name__ == "__main__":
    unittest.main()
