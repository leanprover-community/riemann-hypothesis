module

public import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Analysis.MellinTransform.StripBounds
import TauCeti.MeasureTheory.Measure.Haar.MultHaar
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.GaussianTheta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Separation.CompletelyRegular
public import Lib.Speed
public import TauCeti.NumberTheory.LSeries.GaussianTheta.Basic
import TauCeti.NumberTheory.LSeries.GaussianTheta.Poisson
import TauCeti.NumberTheory.LSeries.ThetaInversion

/-!
# Theta series of Dirichlet characters, Poisson summation, and `L(s, χ)` as a Mellin transform

For a parity `j ∈ {0, 1}`, the weight `w(z) = z ^ j e^(-π z²)` and coefficients `c(n)`, this file
studies the theta series `θ(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)`. The weight, the sum
`∑_{n ≥ 1} c(n) w(n u)`, the series `θ` and the Mellin transform `Γ_j` of `w` are Tau Ceti's
`gaussianMonomial`, `gaussianTheta`, `gaussianThetaSeries` and `gaussianMellin`, which also supply
the trivial bounds on the sum and on `θ`. This file expresses the Mellin transform of `θ` through
the Dirichlet series of `c`. For a Dirichlet character `χ ≠ 1` of parity `j`, Tau Ceti's
formula for the completed L-function gives the Mellin transform of `θ` in `re s > 0`
(`hasMellin_gaussianThetaSeries_char`). Poisson summation bounds the series near `0` and,
if `χ` is primitive, gives the transformation formula of `|θ|` (`norm_gaussianThetaSeries_inv`).

## Relation to the literature

Known result: the transformation formula and the Mellin transform of the theta series of a Dirichlet
character. Sources: Davenport, Multiplicative Number Theory; Montgomery–Vaughan, Multiplicative
Number Theory I, ch. 10. Form here: the transformation is proved in absolute value only, so no root
number appears.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Real ZMod HurwitzZeta Filter ArithmeticFunction Moebius
open TauCeti (gaussianMonomial gaussianTheta gaussianThetaSeries gaussianMellin)

namespace New

variable {j : Fin 2} {c : ℕ → ℂ} {q : ℕ} {t : ℝ} {s : ℂ} {χ : DirichletCharacter ℂ q}

section ExponentialDecayMellin

variable {D : ℝ} {f : ℝ → ℂ} (h_bound : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ D * rexp (-t))
  (h_meas : Measurable f)
include h_bound h_meas

/-- If a measurable function `f` satisfies `‖f(t)‖ ≤ D e^(-t)` for `t > 0`, then at every `s` with
`re s > 0` the Mellin integral of `f` converges absolutely and `mellin f` is differentiable at
`s`. -/
lemma mellinConvergent_and_differentiableAt (hs : 0 < s.re) :
    MellinConvergent f s ∧ DifferentiableAt ℂ (mellin f) s := by
  -- `f` decays exponentially at `∞` and is bounded on `(0, ∞)`.
  have h_bdd (x : ℝ) : ∀ᶠ t in nhdsWithin x (Ioi 0), ‖f t‖ ≤ |D| :=
    eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      grw [h_bound t ht, le_abs_self D, exp_le_one_iff.2 (neg_nonpos.2 ht.le), mul_one]
  have h_top : f =O[atTop] fun t ↦ rexp (-1 * t) :=
    .of_bound D ((eventually_gt_atTop 0).mono fun t ht ↦ by simpa using h_bound t ht)
  have h_zero : f =O[nhdsWithin 0 (Ioi 0)] fun t ↦ t ^ (-0 : ℝ) :=
    .of_bound |D| (by simpa using h_bdd 0)
  have h_loc : LocallyIntegrableOn f (Ioi 0) := fun x _ ↦ (volume.finiteAt_nhdsWithin x _)
    |>.integrableAtFilter h_meas.stronglyMeasurable.stronglyMeasurableAtFilter ⟨|D|, h_bdd x⟩
  exact ⟨mellinConvergent_of_isBigO_rpow_exp one_pos h_loc h_top h_zero hs,
    mellin_differentiableAt_of_isBigO_rpow_exp one_pos h_loc h_top h_zero hs⟩

/-- If a measurable function `f` satisfies `‖f(t)‖ ≤ D e^(-t)` for `t > 0`, then its Mellin
transform is holomorphic in `re s > 0` and bounded on `1/2 ≤ re s ≤ 2`. -/
lemma mellin_differentiableOn_and_bounded :
    DifferentiableOn ℂ (mellin f) {z : ℂ | 0 < z.re} ∧
    ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Icc 2⁻¹ 2 → ‖mellin f z‖ ≤ G := by
  refine ⟨fun z hz ↦
    (mellinConvergent_and_differentiableAt h_bound h_meas hz).2.differentiableWithinAt, ?_⟩
  -- Absolute convergence at both real endpoints bounds the transform throughout the strip.
  apply MellinConvergent.exists_norm_mellin_le_on_strip <;>
    exact (mellinConvergent_and_differentiableAt h_bound h_meas (by norm_num)).1

end ExponentialDecayMellin

/-- For `t ≥ 0` the weight `w(t) = t ^ j e^(-π t²)` satisfies `|w(t)| ≤ 3 e^(-2t)`. -/
lemma norm_gaussianMonomial_le (ht : 0 ≤ t) : ‖gaussianMonomial j t‖ ≤ 3 * rexp (-t) ^ 2 := by
  simpa only [abs_of_nonneg ht] using TauCeti.norm_gaussianMonomial_le j t

/-- For `t > 0` we have `t ^ (s - 1/2 - 1) θ(t) = t ^ (s - 1) ∑_{n ≥ 1} c(n) w(n t)`: the
integrands of the Mellin transforms of `θ` at `s - 1/2` and of the series at `s` agree. -/
lemma cpow_smul_gaussianThetaSeries (s : ℂ) (ht : 0 < t) :
    (t : ℂ) ^ (s - 2⁻¹ - 1) • gaussianThetaSeries j c t =
      (t : ℂ) ^ (s - 1) • gaussianTheta j c t := by
  have h_sqrt : (√t : ℂ) = t ^ (2⁻¹ : ℂ) := by simp [sqrt_eq_rpow, ofReal_cpow ht.le]
  rw [TauCeti.gaussianThetaSeries_def, h_sqrt, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← cpow_add _ _ (ofReal_ne_zero.2 ht.ne')]
  ring_nf

/-- The Mellin transform of `θ(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)` at `s - 1/2` is that of the sum
at `s`. -/
lemma mellin_gaussianThetaSeries_sub_half (s : ℂ) :
    mellin (gaussianThetaSeries j c) (s - 2⁻¹) = mellin (gaussianTheta j c) s :=
  setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ cpow_smul_gaussianThetaSeries s ht

/-- For `re s > 0` the Mellin transform `Γ_j` of `w(z) = z ^ j e^(-π z²)` is
`Γ_j(s) = π ^ (-(s + j) / 2) Γ((s + j) / 2) / 2`. -/
lemma gaussianMellin_eq (hs : 0 < s.re) : gaussianMellin j s = Gammaℝ (s + j.val) / 2 := by
  rw [TauCeti.gaussianMellin_eq ((neg_nonpos.2 (Nat.cast_nonneg _)).trans_lt hs), Gammaℝ_def]
  ring

/-- Integration term by term: if `|c(n)| ≤ 1` and `re s > 1`, the Mellin transform of
`∑_{n ≥ 1} c(n) w(n u)` at `s` is `Γ_j(s) L(s, c)`, where `Γ_j` is the Mellin transform of the
weight `w(z) = z ^ j e^(-π z²)`. -/
lemma mellin_gaussianTheta (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hs : 1 < s.re) :
    mellin (gaussianTheta j c) s = gaussianMellin j s * LSeries c s := by
  -- Bounded coefficients give absolute convergence of the Dirichlet series for `re s > 1`.
  have hsum := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ hc n) hs
  have hpos : 0 < s.re + (j.val : ℝ) := by positivity
  rw [funext (TauCeti.gaussianTheta_eq_gaussianDirichletTheta j c),
    gaussianMellin_eq (one_pos.trans hs), mul_comm]
  exact (TauCeti.hasMellin_gaussianDirichletTheta j.val hsum hpos).2

/-- Riemann's formula `∫_0^∞ θ(u) u ^ (s - 1/2) du / u = Γ_j(s) L(s, c)` for `re s > 1` and
`|c(n)| ≤ 1`, where `θ` is the theta series of `c` and `Γ_j` the Mellin transform of its weight
`w(z) = z ^ j e^(-π z²)`. -/
lemma mellin_gaussianThetaSeries (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hs : 1 < s.re) :
    mellin (gaussianThetaSeries j c) (s - 2⁻¹) = gaussianMellin j s * LSeries c s := by
  rw [mellin_gaussianThetaSeries_sub_half, mellin_gaussianTheta hc hs]

variable [NeZero q]

/-- The Mellin transform `Γ_j` of the weight `w(z) = z ^ j e^(-π z²)` is holomorphic in
`re s > 0` and bounded on `1/2 ≤ re s ≤ 2`. -/
lemma gaussianMellin_differentiableOn_and_bdd :
    DifferentiableOn ℂ (gaussianMellin j) {z : ℂ | 0 < z.re} ∧
    ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Icc 2⁻¹ 2 → ‖gaussianMellin j z‖ ≤ G := by
  have h_bound (t : ℝ) (ht : 0 < t) : ‖(gaussianMonomial j t : ℂ)‖ ≤ 3 * rexp (-t) := by
    grw [norm_real, norm_gaussianMonomial_le ht.le,
      pow_le_of_le_one (exp_nonneg _) (exp_le_one_iff.2 (neg_nonpos.2 ht.le)) two_ne_zero]
  rw [TauCeti.gaussianMellin_def]
  exact mellin_differentiableOn_and_bounded h_bound
    (by simp only [TauCeti.gaussianMonomial_def]; fun_prop)

/-- On a compact subset `K` of the half plane `re s > 0` the Mellin transform `Γ_j` of
`w(z) = z ^ j e^(-π z²)` is bounded away from zero in absolute value. -/
lemma exists_pos_le_norm_gaussianMellin {K : Set ℂ} (hK : IsCompact K)
    (h_re : ∀ s ∈ K, 0 < s.re) : ∃ c > (0 : ℝ), ∀ s ∈ K, c ≤ ‖gaussianMellin j s‖ := by
  -- `Γ_j` is continuous, and has no zero as `Gammaℝ` has none.
  refine hK.exists_forall_le'
    (gaussianMellin_differentiableOn_and_bdd.1.continuousOn.mono h_re).norm fun s hs ↦ ?_
  have h_re_add : 0 < (s + j.val).re := by simpa using (h_re s hs).trans_le (by simp)
  simp [gaussianMellin_eq (h_re s hs), Gammaℝ_ne_zero_of_re_pos h_re_add]

/-- **Symmetry.** For primitive `χ ≠ 1` of conductor `q` with `χ(-1) = (-1) ^ j` and `t : ℝ`,
`|θ_χ(t)| = |θ_χ(1 / (q t))|`, where `θ_χ(u) = u ^ (1/2) ∑_{n ≥ 1} χ(n) (n u) ^ j e^(-π n² u²)` is
`gaussianThetaSeries`. This is the functional equation of the theta series of a primitive
character, in absolute value. Both sides vanish for `t ≤ 0`.

For `t > 0` this is a special case of [Strömbergsson, *Analytic Number Theory -- Lecture Notes
Based on Davenport's Book* (§9.3, proof of Theorem 9.6, (354), p. 158)][strombergsson2023];
[Strömbergsson, *Analytic Number Theory -- Lecture Notes Based on Davenport's Book*
(§9.3, proof of Theorem 9.6, after (360), p. 159)][strombergsson2023]. -/
theorem norm_gaussianThetaSeries_inv (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hχ : χ.IsPrimitive) :
    ‖gaussianThetaSeries j (fun n : ℕ ↦ χ n) (q * t)⁻¹‖ =
      ‖gaussianThetaSeries j (fun n : ℕ ↦ χ n) t‖ := by
  simpa only [one_div] using (hχ.norm_gaussianThetaSeries_inv hχ_ne j hχ_parity t).symm

/-- For `χ ≠ 1` of parity `j ∈ {0, 1}` modulo `q` and `t > 0` the sum `∑_{n ≥ 1} χ(n) w(n t)`, with
`w(z) = z ^ j e^(-π z²)`, has absolute value at most `3 e q e^(-t)`: trivially for `t ≥ 1`, by
Poisson summation for `t ≤ 1`. The character need not be primitive. -/
lemma norm_gaussianTheta_char_le (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (ht : 0 < t) : ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖ ≤ 3 * q * rexp 1 * rexp (-t) := by
  obtain h | h := le_total 1 t
  · calc ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖ ≤ 3 * rexp (-t) / t :=
        TauCeti.norm_gaussianTheta_le (fun n ↦ χ.norm_le_one n) ht
      _ ≤ 3 * q * rexp 1 * rexp (-t) := by
        grw [div_le_self (by positivity) h, ← NeZero.one_le (n := q)]
        bound
  · calc
      ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖ ≤ 3 * q * rexp (-(1 / (q * t))) :=
        χ.norm_gaussianTheta_le_exp_inv hχ_ne j hχ_parity ht
      _ ≤ 3 * q * rexp (1 - t) := by
        gcongr
        exact (neg_nonpos.mpr (by positivity)).trans (sub_nonneg.mpr h)
      _ = 3 * q * rexp 1 * rexp (-t) := by simp only [sub_eq_add_neg, Real.exp_add, mul_assoc]

/-- **Riemann's formula.** For `χ ≠ 1` with `χ(-1) = (-1) ^ j` and `re s > 0` the
identity `∫_0^∞ θ_χ(u) u ^ (s - 1/2) du / u = Γ_j(s) L(s, χ)` holds with absolute convergence
(`HasMellin`), where `θ_χ` is `gaussianThetaSeries` and `Γ_j` the Mellin transform of
`z ^ j e^(-π z²)`.

This generalizes [Strömbergsson, *Analytic Number Theory -- Lecture Notes Based on Davenport's
Book* (§9.3, proof of Theorem 9.6, (352), p. 157)][strombergsson2023]. -/
theorem hasMellin_gaussianThetaSeries_char (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hs : 0 < s.re) :
    HasMellin (gaussianThetaSeries j fun n : ℕ ↦ χ n) (s - 2⁻¹)
      (gaussianMellin j s * χ.LFunction s) := by
  have h_gamma : χ.gammaFactor s = Gammaℝ (s + j.val) := by
    fin_cases j
    · have h_even : χ.Even := by simpa [DirichletCharacter.Even] using hχ_parity
      simpa using h_even.gammaFactor_def s
    · have h_odd : χ.Odd := by simpa [DirichletCharacter.Odd] using hχ_parity
      simpa using h_odd.gammaFactor_def s
  have h_nonzero : χ.gammaFactor s ≠ 0 := by
    rw [h_gamma]
    apply Gammaℝ_ne_zero_of_re_pos
    simpa using hs.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _ : 0 ≤ (j.val : ℝ)))
  have h_value : χ.completedLFunction s / 2 = gaussianMellin j s * χ.LFunction s := by
    rw [gaussianMellin_eq hs, ← h_gamma,
      χ.LFunction_eq_completed_div_gammaFactor s (.inl (by rintro rfl; simp at hs))]
    field_simp
  simpa only [one_div, h_value] using
    χ.hasMellin_gaussianThetaSeries_completedLFunction hχ_ne hχ_parity s

/-- For `χ ≠ 1` of parity `j` and `re s > 0`, the Mellin transform of the unnormalized theta sum
`∑_{n ≥ 1} χ(n) w(n u)` at `s` is `Γ_j(s) L(s, χ)`, where `Γ_j` is the Mellin transform of
`w(z) = z ^ j e^(-π z²)`. -/
lemma mellin_gaussianTheta_char (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hs : 0 < s.re) :
    mellin (gaussianTheta j fun n : ℕ ↦ χ n) s = gaussianMellin j s * χ.LFunction s := by
  rw [← mellin_gaussianThetaSeries_sub_half]
  exact (hasMellin_gaussianThetaSeries_char hχ_ne hχ_parity hs).2

/-- On an upper ray in the positive half-line, integrating against `dt / t` amounts to
dividing the integrand by `t`. -/
private lemma integral_multHaar_Ioi {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) :
    ∫ t in Ioi a, f t ∂TauCeti.multHaar = ∫ t in Ioi a, f t / t := by
  rw [← integral_indicator measurableSet_Ioi, TauCeti.integral_multHaar_eq_setIntegral,
    ← indicator_smul, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.2 (Ioi_subset_Ioi ha)]
  simp_rw [smul_eq_mul, ← div_eq_inv_mul]

open TauCeti (multHaar integral_multHaar_eq_setIntegral integral_multHaar_eq_two_smul_of_sq_div) in
/-- The fold: for primitive `χ ≠ 1` of conductor `q` with `χ(-1) = (-1) ^ j`,
`∫_0^∞ |θ_χ(u)| du / u = 2 ∫_{q ^ (-1/2)}^∞ |θ_χ(u)| du / u`, where
`θ_χ(u) = u ^ (1/2) ∑_{n ≥ 1} χ(n) (n u) ^ j e^(-π n² u²)` is `gaussianThetaSeries`. -/
lemma integral_norm_gaussianThetaSeries_div (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hχ : χ.IsPrimitive) :
    ∫ u : ℝ in Ioi 0, ‖gaussianThetaSeries j (fun n : ℕ ↦ χ n) u‖ / u =
      2 * ∫ u : ℝ in Ioi (√q)⁻¹, ‖gaussianThetaSeries j (fun n : ℕ ↦ χ n) u‖ / u := by
  let r : ℝ := (√q)⁻¹
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hr : 0 < r := by positivity
  let f (u : ℝ) := ‖gaussianThetaSeries j (fun n : ℕ ↦ χ n) u‖
  -- The theta symmetry is the reflection about `r` for the measure `du / u`.
  have hsym : ∀ᵐ u ∂multHaar.restrict (Ioi r), f (r ^ 2 / u) = f u := by
    filter_upwards with u
    simpa [f, r, inv_pow, sq_sqrt hq.le, div_eq_mul_inv, mul_comm] using
      norm_gaussianThetaSeries_inv hχ_ne hχ_parity hχ (t := u)
  simpa only [integral_multHaar_eq_setIntegral, smul_eq_mul, ← div_eq_inv_mul,
    integral_multHaar_Ioi hr.le, two_nsmul, two_mul] using
    integral_multHaar_eq_two_smul_of_sq_div (f := f) hr hsym

end New

end
