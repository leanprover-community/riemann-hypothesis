#!/usr/bin/env python3
"""Tests for scripts/CompareDecls.lean on compiled Lean object files."""

import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPT = REPO_ROOT / "scripts" / "CompareDecls.lean"


def compile_module(root: Path, name: str, source: str) -> Path:
    """Compile a temporary Lean module and return its .olean path."""
    lean_file = root / f"{name}.lean"
    olean_file = root / f"{name}.olean"
    lean_file.write_text(source, encoding="utf-8")
    proc = subprocess.run(
        ["lake", "env", "lean", "-R", str(root), "-o", str(olean_file), str(lean_file)],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"failed to compile {lean_file}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return olean_file


def run_compare(before: Path, after: Path) -> subprocess.CompletedProcess[str]:
    """Run scripts/CompareDecls.lean on two compiled .olean files."""
    return subprocess.run(
        ["lake", "env", "lean", "--run", str(SCRIPT), str(before), str(after)],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )


@unittest.skipUnless(shutil.which("lake") is not None, "requires lake on PATH")
class CompareDeclsTest(unittest.TestCase):
    """End-to-end tests for declaration and hoisted-proof comparison."""

    def compare_sources(self, before_src: str, after_src: str, mod: str = "Sample"):
        """Compile two versions of a module and compare their declarations."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            dir_a = root / "a"
            dir_b = root / "b"
            dir_a.mkdir()
            dir_b.mkdir()
            olean_a = compile_module(dir_a, mod, before_src)
            olean_b = compile_module(dir_b, mod, after_src)
            return run_compare(olean_a, olean_b)

    def test_identical_module_passes(self):
        """Identical modules report no differences."""
        src = """\
module

public def f (n : Nat) : Fin (n + 2) := ⟨n, by omega⟩
public theorem t (n : Nat) : n + 1 > 0 := by omega
"""
        res = self.compare_sources(src, src)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertEqual(res.stdout, "")

    def test_theorem_proof_edit_with_hoisted_proofs_passes(self):
        """Proof-only edits that introduce or renumber hoisted proofs are ignored."""
        before = """\
module

public theorem t (n : Nat) : n + 1 > 0 := by
  have h : n + 2 > 1 := by omega
  omega
"""
        after = """\
module

public theorem t (n : Nat) : n + 1 > 0 := by
  have h1 : n + 3 > 2 := by omega
  have h2 : n + 2 > 1 := by omega
  omega
"""
        res = self.compare_sources(before, after)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertEqual(res.stdout, "")

    def test_hoisted_proof_renumbering_in_def_passes(self):
        """Renumbering hoisted proofs inside a definition body does not trigger a false diff."""
        before = """\
module

public def g (n : Nat) : Fin (n + 2) :=
  ⟨n, by omega⟩
"""
        after = """\
module

public def g (n : Nat) : Fin (n + 2) :=
  ⟨n, by
    have h : n < n + 3 := by omega
    omega⟩
"""
        res = self.compare_sources(before, after)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertEqual(res.stdout, "")

    def test_hoisted_proof_proposition_change_is_reported(self):
        """Changing the proposition proved by a hoisted proof inside a definition is detected."""
        before = """\
module

public def g (n : Nat) : Nat :=
  (⟨n, by omega⟩ : Fin (n + 2)).val
"""
        after = """\
module

public def g (n : Nat) : Nat :=
  (⟨n, by omega⟩ : Fin (n + 3)).val
"""
        res = self.compare_sources(before, after)
        self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
        self.assertIn("definition body changed g", res.stdout)

    def test_binder_info_change_is_reported(self):
        """Explicit vs implicit binder changes on theorem types are detected."""
        before = """\
module

public theorem t (n : Nat) : n = n := rfl
"""
        after = """\
module

public theorem t {n : Nat} : n = n := rfl
"""
        res = self.compare_sources(before, after)
        self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
        self.assertIn("type changed t", res.stdout)

    def test_same_name_hoisted_proof_binder_info_change_is_reported(self):
        """Binder-info changes inside a same-named hoisted proof proposition are detected."""
        before = """\
module

public def g : { P : Prop // P } :=
  ⟨∀ (m : Nat), m = m, by intro m; rfl⟩
"""
        after = """\
module

public def g : { P : Prop // P } :=
  ⟨∀ {m : Nat}, m = m, by intro m; rfl⟩
"""
        res = self.compare_sources(before, after)
        self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
        self.assertIn("definition body changed g", res.stdout)

    def test_public_and_private_def_body_changes_are_reported(self):
        """Body changes in both public and private definitions are detected."""
        before = """\
module

private def helper (n : Nat) : Nat := n + 1
public def f (n : Nat) : Nat := helper n
"""
        after = """\
module

private def helper (n : Nat) : Nat := n + 2
public def f (n : Nat) : Nat := helper n + 0
"""
        res = self.compare_sources(before, after)
        self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
        self.assertIn("definition body changed f", res.stdout)
        self.assertIn("definition body changed _private.Sample.0.helper", res.stdout)

    def test_added_removed_and_kind_changed_are_reported(self):
        """Added, removed, and kind-changed declarations are reported."""
        before = """\
module

public def a : Nat := 1
public def b : Nat := 2
"""
        after = """\
module

public opaque a : Nat := 1
public def c : Nat := 3
"""
        res = self.compare_sources(before, after)
        self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
        self.assertIn("kind changed a", res.stdout)
        self.assertIn("removed b", res.stdout)
        self.assertIn("added c", res.stdout)

    def test_shared_dag_with_renumbered_hoisted_proofs_passes(self):
        """Deeply shared expression DAGs stay linear when hoisted proof names shift."""
        chain = "u0"
        for _ in range(22):
            chain = f"dupVal ({chain}) rfl"
        before = f"""\
module

def dupVal {{α : Type}} (x : α) (_ : x = x) : α := x

public def shift (n : Nat) : Fin (n + 2) :=
  ⟨n, by omega⟩

public def dag (n : Nat) : Nat :=
  let u0 : Fin (n + 2) := ⟨n, by omega⟩
  ({chain}).val
"""
        after = f"""\
module

def dupVal {{α : Type}} (x : α) (_ : x = x) : α := x

public def shift (n : Nat) : Fin (n + 2) :=
  ⟨n, by
    have h : n < n + 3 := by omega
    omega⟩

public def dag (n : Nat) : Nat :=
  let u0 : Fin (n + 2) := ⟨n, by omega⟩
  ({chain}).val
"""
        res = self.compare_sources(before, after)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertEqual(res.stdout, "")


if __name__ == "__main__":
    unittest.main()
