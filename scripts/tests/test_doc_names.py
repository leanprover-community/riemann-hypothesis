#!/usr/bin/env python3
"""Checks of scripts/doc_names.py on small source trees written to a temporary directory."""
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "doc_names.py"
spec = importlib.util.spec_from_file_location("doc_names", SCRIPT)
doc_names = importlib.util.module_from_spec(spec)
spec.loader.exec_module(doc_names)

NAMES = """\
module Lib.Foo
module Lib.Places.Basic
New.Foo.BarData
New.Foo.bar_le_one
New.Baz.qux
New.Data.errorUnit
New.Floors.PlaceData
New.HasLocalBounds
New.PEL.IsGoodAt
New.Variety.ringChar_prime_and_exists_isCoprime_of_isGoodAt_ker
Nat.succ
"""


class DocNamesTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        (self.root / "src" / "Lib").mkdir(parents=True)
        (self.root / "src" / "New").mkdir()
        self.names = self.root / "doc-names.txt"
        self.names.write_text(NAMES, encoding="utf-8")
        self.checker = doc_names.Checker(*doc_names.load_names(self.names))

    def tearDown(self):
        self.tmp.cleanup()

    def report(self, source, verdicts=False):
        """The reported names, or with `verdicts` every unresolved name and its verdict."""
        path = self.root / "src" / "Lib" / "Foo.lean"
        path.write_text(source, encoding="utf-8")
        found = doc_names.scan_file(path, "src/Lib/Foo.lean", self.checker)
        if verdicts:
            return [(tok, verdict) for _, _, tok, verdict in found]
        return [tok for _, _, tok, verdict in found if verdict == "missing"]

    def run_script(self, nolints=""):
        """Run the script itself on the temporary source tree, with this allowlist."""
        allowlist = self.root / "nolints.txt"
        allowlist.write_text(nolints, encoding="utf-8")
        return subprocess.run(
            [sys.executable, "-I", str(SCRIPT), str(self.names), "--root",
             str(self.root / "src"), "--nolints", str(allowlist)],
            capture_output=True, text=True, encoding="utf-8")

    def test_short_name_in_enclosing_namespace(self):
        self.assertEqual(self.report(
            "namespace New.Foo\n/-- See `BarData`. -/\ntheorem t : True := trivial\n"
            "end New.Foo\n"), [])

    def test_short_name_in_declaration_namespace(self):
        self.assertEqual(self.report(
            "namespace New\n/-- See `BarData`. -/\ntheorem Foo.t : True := trivial\nend New\n"), [])

    def test_short_name_through_open(self):
        self.assertEqual(self.report(
            "open New.Baz\n/-- See `qux` and `bar_le_one`. -/\ntheorem t : True := trivial\n",
            verdicts=True),
            [("bar_le_one", "out of scope")])

    def test_stale_short_and_full_names(self):
        self.assertEqual(self.report(
            "namespace New.Foo\n/-- See `TangentBoundData` and `New.Foo.gone_lemma`. -/\n"
            "theorem t : True := trivial\nend New.Foo\n"),
            ["TangentBoundData", "New.Foo.gone_lemma"])

    def test_names_that_are_not_declarations_are_skipped(self):
        self.assertEqual(self.report(
            "/-- For `x`, `hπ`, `hf_cont`, `fun_prop`, `A_inf`, `Ext¹` and `D.errorUnit`. -/\n"
            "theorem t : True := trivial\n"), [])

    def test_modules_and_local_names_are_skipped(self):
        self.assertEqual(self.report(
            "/-! See `Places` and `Lib.Foo`. -/\n"
            "/-- Uses `J_line_aux`. -/\ntheorem t : True := by\n"
            "  let J_line_aux := 1\n  trivial\n"),
            [])

    def test_comments_and_strings_do_not_open_namespaces(self):
        self.assertEqual(self.report(
            "-- namespace New.Foo\n/-- See `BarData`. -/\ntheorem t : True := trivial\n",
            verdicts=True), [("BarData", "out of scope")])

    def test_name_moved_out_of_a_namespace(self):
        # `HasLocalBounds` exists, but no longer in `Floors`, and the code using it does not excuse
        # the stale qualified name in the docstring.
        self.assertEqual(self.report(
            "namespace New\n/-- Local bounds (`Floors.HasLocalBounds`). -/\n"
            "theorem t (h : HasLocalBounds) : True := trivial\nend New\n"),
            ["Floors.HasLocalBounds"])

    def test_field_notation_on_a_variable(self):
        # A one-letter head is a variable, so `D.errorUnit` and `x.bar_le_one` stay quiet.
        self.assertEqual(self.report(
            "/-- See `D.errorUnit` and `x.bar_le_one`. -/\ntheorem t : True := trivial\n"), [])

    def test_names_exported_in_another_file(self):
        # The `export` command, over two lines, adds the aliases `New.Lift.IsTame` and
        # `New.Lift.GridPath`, which the name list does not have.
        (self.root / "src" / "New" / "Lift.lean").write_text(
            "namespace New.Lift\nsection\nexport TauCeti.Tame (IsTame\n  GridPath)\nend\n"
            "end New.Lift\n", encoding="utf-8")
        (self.root / "src" / "New" / "Use.lean").write_text(
            "/-! See `New.Lift.IsTame`, `New.Lift.GridPath` and `New.Lift.IsWild`. -/\n",
            encoding="utf-8")
        run = self.run_script()
        self.assertEqual(run.returncode, 1)
        self.assertEqual(run.stdout.strip(), "src/New/Use.lean:1: `New.Lift.IsWild` names nothing")

    def test_end_of_a_name(self):
        self.assertEqual(self.report(
            "/-- The same name with `_le_one` or `_of_gone_ring`. -/\n"
            "theorem t : True := trivial\n"), ["_of_gone_ring"])

    def test_fixture_tangent_bound_data(self):
        # The docstring of `New.Variety.finrank_tangent_le_card_index_sub_one` before #14497, which
        # dropped the name `TangentBoundData` that no declaration had any more.
        self.assertEqual(self.report(
            "namespace New.Variety.TangentBound\n"
            "/-- (`PEL.IsGoodAt`, which via `ringChar_prime_and_exists_isCoprime_of_isGoodAt_ker`\n"
            "gives the generator, localizer and residue integer of `TangentBoundData`); `x₀` is\n"
            "rigid. -/\n"
            "lemma _root_.New.Variety.finrank_tangent_le_card_index_sub_one : True := trivial\n"
            "end New.Variety.TangentBound\n"),
            ["TangentBoundData"])

    def test_nolints_file(self):
        (self.root / "src" / "Lib" / "Foo.lean").write_text(
            "/-- See `Gone` and `AlsoGone`. -/\ntheorem t : True := trivial\n", encoding="utf-8")
        run = self.run_script("-- comment\nsrc/Lib/Foo.lean: Gone\n")
        self.assertEqual(run.returncode, 1)
        self.assertEqual(run.stdout.strip(), "src/Lib/Foo.lean:1: `AlsoGone` names nothing")


if __name__ == "__main__":
    unittest.main()
