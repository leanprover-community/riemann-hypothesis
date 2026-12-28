/-
Parts of this file are adapted from Carlos Toledo's `Textbook.lean`, under the MIT License:

Copyright (c) 2026 Carlos Toledo

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Statements

/-!
# The statements, with ζ and L(χ, s) as textbooks define them

This file is not part of the submission. It imports only `Statements.lean` and Mathlib.

`Statements.lean` uses Mathlib's `riemannZeta` and `DirichletCharacter.LFunction`, which Mathlib
builds from Hurwitz zeta functions. This file describes the two functions as textbooks do, so that
a reader can check the statements without reading that construction:

* `IsZeta f`: `f` is holomorphic on `ℂ ∖ {1}`, and `∑ n⁻ˢ` converges to `f s` when `Re s > 1`.
* `IsLFunction χ f`: `f` is holomorphic on `ℂ`, or on `ℂ ∖ {1}` when `χ` is trivial, and
  `∑ χ(n) n⁻ˢ` converges to `f s` when `Re s > 1`.

Mathlib's functions have these properties. By the identity theorem, any function with them equals
Mathlib's at every `s` where the property asks it to be holomorphic: every `s ≠ 1`, and `s = 1`
too when `χ` is nontrivial. The statements of `Statements.lean` depend only on the values at these
points, so each of them is equivalent to the same statement for every function with these
properties.

The characterisation and its proof follow Carlos Toledo's
[`Textbook.lean`](https://github.com/carlostoledo1891/cert-machine/blob/66d62ea7a133b653c4498a41813c7181719e7b06/instruments/alpoge-grh/spec/Textbook.lean),
offered in [issue #8747](https://github.com/leanprover-community/riemann-hypothesis/issues/8747).
There the L-function is asked to be holomorphic only on `ℂ ∖ {1}`. Here `IsLFunction` asks for
holomorphy at `1` too when `χ` is nontrivial, since `DirichletLNonvanishingRightOfHalf` reads that
point.
-/

set_option autoImplicit false

open Complex DirichletCharacter Set

namespace TextbookBridge

/-- `f` is the Riemann zeta function, except perhaps at `s = 1`. -/
def IsZeta (f : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ f s) ∧
    ∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ ↦ 1 / (n + 1 : ℂ) ^ s) (f s)

/-- `f` is the L-function of the Dirichlet character `χ`, except perhaps at `s = 1` when `χ` is
trivial. -/
def IsLFunction {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, χ ≠ 1 ∨ s ≠ 1 → DifferentiableAt ℂ f s) ∧
    ∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ ↦ χ ((n + 1 : ℕ) : ZMod N) / (n + 1 : ℂ) ^ s) (f s)

/-- The identity theorem: two functions holomorphic on a connected open set `U` that contains `2`,
and equal where `Re s > 1`, are equal on `U`. -/
lemma eqOn_of_eq_of_one_lt_re {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (h2 : 2 ∈ U) (hf : ∀ s ∈ U, DifferentiableAt ℂ f s) (hg : ∀ s ∈ U, DifferentiableAt ℂ g s)
    (hfg : ∀ s : ℂ, 1 < s.re → f s = g s) : EqOn f g U := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (DifferentiableOn.analyticOnNhd (fun s hs ↦ (hf s hs).differentiableWithinAt) hU)
    (DifferentiableOn.analyticOnNhd (fun s hs ↦ (hg s hs).differentiableWithinAt) hU) hc h2 ?_
  have hnhds : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hnhds] with s hs
  exact hfg s hs

lemma isPreconnected_compl_one : IsPreconnected ({1}ᶜ : Set ℂ) :=
  (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected

lemma ne_one_of_re_lt_one {s : ℂ} (hs : s.re < 1) : s ≠ 1 := by
  rintro rfl
  simp at hs

/-- Mathlib's `LSeries` sums from `n = 0`, with `0` as the term at `0`. This is the same sum from
`n = 1`, as `IsZeta` and `IsLFunction` write it. -/
lemma hasSum_of_LSeriesHasSum {f : ℕ → ℂ} {s a : ℂ} (h : LSeriesHasSum f s a) :
    HasSum (fun n : ℕ ↦ f (n + 1) / (n + 1 : ℂ) ^ s) a := by
  have h' := (hasSum_nat_add_iff' 1).mpr h
  rw [Finset.sum_range_one, LSeries.term_zero, sub_zero] at h'
  convert h' using 2 with n
  simp

lemma isZeta_riemannZeta : IsZeta riemannZeta := by
  refine ⟨fun _ hs ↦ differentiableAt_riemannZeta hs, fun s hs ↦ ?_⟩
  simpa using hasSum_of_LSeriesHasSum (LSeriesHasSum_one hs)

theorem IsZeta.eq_riemannZeta {f : ℂ → ℂ} (hf : IsZeta f) {s : ℂ} (hs : s ≠ 1) :
    f s = riemannZeta s :=
  eqOn_of_eq_of_one_lt_re isOpen_compl_singleton isPreconnected_compl_one (by norm_num) hf.1
    isZeta_riemannZeta.1 (fun s hs ↦ (hf.2 s hs).unique (isZeta_riemannZeta.2 s hs)) hs

lemma isLFunction_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    IsLFunction χ (LFunction χ) := by
  refine ⟨fun s hs ↦ differentiableAt_LFunction χ s hs.symm, fun s hs ↦ ?_⟩
  have h := hasSum_of_LSeriesHasSum (LSeriesSummable_of_one_lt_re χ hs).LSeriesHasSum
  rw [← LFunction_eq_LSeries χ hs] at h
  exact h

/-- On `ℂ ∖ {1}` this is the identity theorem. For a nontrivial `χ` both functions are holomorphic
on all of `ℂ`, so they are also equal at `1`. -/
theorem IsLFunction.eq_LFunction {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ}
    (hf : IsLFunction χ f) {s : ℂ} (hs : χ ≠ 1 ∨ s ≠ 1) : f s = LFunction χ s := by
  have hL := isLFunction_LFunction χ
  have hfg (s : ℂ) (hs : 1 < s.re) : f s = LFunction χ s := (hf.2 s hs).unique (hL.2 s hs)
  rcases hs with hχ | hs
  · exact eqOn_of_eq_of_one_lt_re isOpen_univ isPreconnected_univ trivial
      (fun z _ ↦ hf.1 z (.inl hχ)) (fun z _ ↦ hL.1 z (.inl hχ)) hfg trivial
  · exact eqOn_of_eq_of_one_lt_re isOpen_compl_singleton isPreconnected_compl_one (by norm_num)
      (fun z hz ↦ hf.1 z (.inr hz)) (fun z hz ↦ hL.1 z (.inr hz)) hfg hs

/-- `RiemannZetaZerosOnLine`, for every `f` with `IsZeta f`. -/
def TextbookRiemannZetaZerosOnLine : Prop :=
  ∀ f : ℂ → ℂ, IsZeta f →
    ∀ s : ℂ, f s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

/-- `DirichletLNonvanishingRightOfHalf`, for every `f` with `IsLFunction χ f`. -/
def TextbookDirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ), IsLFunction χ f →
    ∀ s : ℂ, 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → f s ≠ 0

/-- `DirichletLZerosOnLine`, for every `f` with `IsLFunction χ f`. -/
def TextbookDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ), IsLFunction χ f →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → f s = 0 → s.re = 1 / 2

/-- `PrimitiveDirichletLZerosOnLine`, for every `f` with `IsLFunction χ f`. -/
def TextbookPrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ f : ℂ → ℂ, IsLFunction χ f → ∀ s : ℂ, 0 < s.re → s.re < 1 → f s = 0 → s.re = 1 / 2

/-- The submission's `RiemannZetaZerosOnLine` holds if and only if its textbook form does. Forward:
a function with `IsZeta` equals `riemannZeta` at every `s ≠ 1`, and the statement asks `s ≠ 1`.
Backward: `riemannZeta` itself has `IsZeta`. -/
theorem riemannZetaZerosOnLine_iff :
    RiemannZetaZerosOnLine ↔ TextbookRiemannZetaZerosOnLine := by
  refine ⟨fun h f hf s hs htriv hs1 ↦ ?_, fun h ↦ h riemannZeta isZeta_riemannZeta⟩
  rw [hf.eq_riemannZeta hs1] at hs
  exact h s hs htriv hs1

/-- The submission's `DirichletLNonvanishingRightOfHalf` holds if and only if its textbook form
does. Forward: a function with `IsLFunction χ` equals `LFunction χ` at every point the statement
reads, since it asks `χ ≠ 1 ∨ s ≠ 1`. Backward: `LFunction χ` itself has `IsLFunction χ`. -/
theorem dirichletLNonvanishingRightOfHalf_iff :
    DirichletLNonvanishingRightOfHalf ↔ TextbookDirichletLNonvanishingRightOfHalf := by
  refine ⟨fun h N _ χ f hf s hre hs ↦ ?_, fun h N _ χ ↦ h N χ _ (isLFunction_LFunction χ)⟩
  rw [hf.eq_LFunction hs]
  exact h N χ s hre hs

/-- The submission's `DirichletLZerosOnLine` holds if and only if its textbook form does. Forward:
the statement reads only `s` with `Re s < 1`, so `s ≠ 1` and a function with `IsLFunction χ` equals
`LFunction χ` there. Backward: `LFunction χ` itself has `IsLFunction χ`. -/
theorem dirichletLZerosOnLine_iff :
    DirichletLZerosOnLine ↔ TextbookDirichletLZerosOnLine := by
  refine ⟨fun h N _ χ f hf s hpos hlt hs ↦ ?_, fun h N _ χ ↦ h N χ _ (isLFunction_LFunction χ)⟩
  rw [hf.eq_LFunction (.inr (ne_one_of_re_lt_one hlt))] at hs
  exact h N χ s hpos hlt hs

/-- The submission's `PrimitiveDirichletLZerosOnLine` holds if and only if its textbook form does.
Forward: the statement reads only `s` with `Re s < 1`, so `s ≠ 1` and a function with
`IsLFunction χ` equals `LFunction χ` there. Backward: `LFunction χ` itself has `IsLFunction χ`. -/
theorem primitiveDirichletLZerosOnLine_iff :
    PrimitiveDirichletLZerosOnLine ↔ TextbookPrimitiveDirichletLZerosOnLine := by
  refine ⟨fun h N _ χ hχ f hf s hpos hlt hs ↦ ?_,
    fun h N _ χ hχ ↦ h N χ hχ _ (isLFunction_LFunction χ)⟩
  rw [hf.eq_LFunction (.inr (ne_one_of_re_lt_one hlt))] at hs
  exact h N χ hχ s hpos hlt hs

end TextbookBridge
