module

import TauCeti.NumberTheory.ArithmeticFunction.Zeta
import TauCeti.NumberTheory.DirichletCharacter.PolyaVinogradov
import TauCeti.NumberTheory.Divisors
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Lib.Speed
import Lib.Analytic.ZeroSymmetry

/-!
# The Pólya–Vinogradov bound for initial intervals

For a non-principal character mod `q`, every partial sum of its values is at most
`2 √q (1 + log q)` in absolute value.

* `New.polya_vinogradov`: the Pólya–Vinogradov inequality.

## Relation to the literature

Known result: the Pólya–Vinogradov inequality for sums of a non-principal Dirichlet character. It is
proved here for initial intervals only, with the explicit bound `2 √q (1 + log q)`, the reduction to
the inducing primitive character being Tau Ceti's. Source:
Pólya 1918, Vinogradov 1918; Davenport, Multiplicative Number Theory; Montgomery–Vaughan Thm 9.18.
-/

@[expose] public section

open Complex Finset DirichletCharacter Real ZMod ArithmeticFunction Moebius NeZero Nat

namespace New

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The **Pólya–Vinogradov inequality** for initial intervals: for a non-principal Dirichlet
character `χ` mod `q` one has `|∑_{1 ≤ v ≤ X} χ v| ≤ 2 √q (1 + log q)` for all `X`.

This is a special case of [Strömbergsson, *Analytic Number Theory -- Lecture Notes Based on
Davenport's Book* (§17, Theorem 17.1, p. 245)][strombergsson2023]. -/
theorem polya_vinogradov (hχ : χ ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ 2 * √q * (1 + Real.log q) := by
  -- This is Tau Ceti's bound for `χ`, once `Ioc 0 X` is written as `Icc 1 X`.
  have h_Icc : Ioc 0 X = Icc 1 X := by ext; simp; omega
  rw [h_Icc]
  exact χ.norm_sum_Icc_le_of_ne_one hχ X

end New
