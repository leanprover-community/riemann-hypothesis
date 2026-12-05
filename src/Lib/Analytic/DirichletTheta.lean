module

public import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Analysis.MellinTransform.StripBounds
import TauCeti.MeasureTheory.Measure.Haar.MultHaar
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.HalfPlaneIdentity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Separation.CompletelyRegular
public import Lib.Speed
public import TauCeti.NumberTheory.LSeries.GaussianTheta.Basic
import TauCeti.NumberTheory.LSeries.GaussianTheta.Poisson

/-!
# Theta series of Dirichlet characters, Poisson summation, and `L(s, χ)` as a Mellin transform

For a parity `j ∈ {0, 1}`, the weight `w(z) = z ^ j e^(-π z²)` and coefficients `c(n)`, this file
studies the theta series `θ(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)`. The weight, the sum
`∑_{n ≥ 1} c(n) w(n u)`, the series `θ` and the Mellin transform `Γ_j` of `w` are Tau Ceti's
`gaussianMonomial`, `gaussianTheta`, `gaussianThetaSeries` and `gaussianMellin`, which also supply
the trivial bounds on the sum and on `θ`. This file expresses the Mellin transform of `θ` through
the Dirichlet series of `c`. For periodic coefficients of parity `j`, `gaussianTheta_invDFT`
gives the complex Poisson summation formula, including the zero terms. For a Dirichlet character
`χ ≠ 1` of parity `j`, Poisson summation bounds the series near `0` and so gives the formula for
`L(s, χ)` in `re s > 0`
(`hasMellin_gaussianThetaSeries_char`); if `χ` is also primitive, it gives the transformation
formula of `|θ|` (`norm_gaussianThetaSeries_inv`).

## Relation to the literature

Known result: the transformation formula and the Mellin transform of the theta series of a Dirichlet
character. Sources: Davenport, Multiplicative Number Theory; Montgomery–Vaughan, Multiplicative
Number Theory I, ch. 10. The transformation for periodic coefficients uses the inverse discrete
Fourier transform. The symmetry statement for primitive characters takes absolute values.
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

/-- If `|c(n)| ≤ 1` for all `n`, then also `|c(n) μ(n)| ≤ 1`, where `μ` is the Möbius function. -/
lemma norm_mul_moebius_le_one (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (n : ℕ) : ‖c n * μ n‖ ≤ 1 := by
  grw [norm_mul, hc, one_mul, Complex.norm_intCast, ← Int.cast_abs, abs_moebius_le_one,
    Int.cast_one]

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

/-- Let `q` be a positive integer and `Φ : ZMod q → ℂ` have parity `j ∈ {0, 1}`,
so `Φ(-a) = (-1) ^ j Φ(a)`. For real `t > 0`, put `w(z) = z ^ j e^(-π z²)` and write
`𝓕⁻ Φ(n) = q⁻¹ ∑_{a ∈ ZMod q} Φ(a) e^(2πi a n / q)` for the inverse discrete Fourier transform.
Evaluate integer arguments of `Φ` and `𝓕⁻ Φ` modulo `q`. Then Poisson summation gives
`∑_{n ≥ 1} 𝓕⁻ Φ(n) w(n / (q t)) =
  i ^ j t ∑_{n ≥ 1} Φ(n) w(n t) + (i ^ j t Φ(0) - 𝓕⁻ Φ(0)) w(0) / 2`. -/
lemma gaussianTheta_invDFT {Φ : ZMod q → ℂ}
    (h_parity : ∀ x : ZMod q, Φ (-x) = (-1) ^ j.val * Φ x) (ht : 0 < t) :
    gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ Φ n) (q * t)⁻¹ =
      I ^ j.val * t * gaussianTheta j (fun n : ℕ ↦ Φ n) t +
        (I ^ j.val * t * Φ 0 - 𝓕⁻ Φ 0) * gaussianMonomial j 0 / 2 := by
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have h_phase : I ^ j.val * (-I) ^ j.val = 1 := by
    rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  have h_factor : I ^ j.val * (t : ℂ) * ((-I) ^ j.val / (t : ℂ)) = 1 := by
    calc
      _ = (I ^ j.val * (-I) ^ j.val) * ((t : ℂ) / (t : ℂ)) := by ring
      _ = 1 := by rw [h_phase, div_self htC, one_mul]
  -- The library formula has the original sum on the left. Multiply by its inverse phase and scale.
  have h_scaled := congrArg (fun z : ℂ ↦ I ^ j.val * (t : ℂ) * z)
    (ZMod.gaussianTheta_eq_invDFT Φ j h_parity ht)
  simp only [← mul_assoc, h_factor, one_mul, one_div] at h_scaled
  linear_combination -h_scaled

/-- For a Dirichlet character `χ ≠ 1` modulo `q` of parity `j ∈ {0, 1}`, primitive or not, Poisson
summation in the classes modulo `q` gives `t |∑ χ(n) w(n t)| = |∑ 𝓕⁻ χ(n) w(n / (q t))|` for
`t > 0`, where `w(z) = z ^ j e^(-π z²)`, the sums are over `n ≥ 1` (`gaussianTheta`) and
`𝓕⁻ χ(n) = q⁻¹ ∑_a χ(a) e^(2πi a n / q)`. -/
lemma gaussianTheta_poisson_summation (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (ht : 0 < t) :
    t * ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖ =
      ‖gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) (q * t)⁻¹‖ := by
  have h_parity (x : ZMod q) : χ (-x) = (-1) ^ j.val * χ x := by
    rw [← hχ_parity, ← map_mul, neg_one_mul]
  have h_zero_dual : 𝓕⁻ χ 0 = 0 := by simp [invDFT_apply, χ.sum_eq_zero_of_ne_one hχ_ne]
  rw [gaussianTheta_invDFT h_parity ht]
  simp [χ.map_zero' (hχ_ne ∘ χ.level_one'), h_zero_dual, abs_of_pos ht]

/-- **Symmetry.** For primitive `χ ≠ 1` of conductor `q` with `χ(-1) = (-1) ^ j` and `t > 0` we have
`|θ_χ(t)| = |θ_χ(1 / (q t))|`, where `θ_χ(u) = u ^ (1/2) ∑_{n ≥ 1} χ(n) (n u) ^ j e^(-π n² u²)` is
`gaussianThetaSeries`. This is the functional equation of the theta series of a primitive
character, in absolute value. -/
theorem norm_gaussianThetaSeries_inv (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hχ : χ.IsPrimitive) (ht : 0 < t) :
    ‖gaussianThetaSeries j (fun n : ℕ ↦ χ n) (q * t)⁻¹‖ =
      ‖gaussianThetaSeries j (fun n : ℕ ↦ χ n) t‖ := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  -- `q 𝓕⁻ χ` is a Gauss sum, of modulus `√q`, times the conjugate of `χ`, and `w` is real.
  have h_dual (u : ℝ) : √q * ‖gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) u‖ =
      ‖gaussianTheta j (fun n : ℕ ↦ χ n) u‖ := by
    have h_coeff (n : ZMod q) : 𝓕⁻ χ n = (q : ℂ)⁻¹ * gaussSum χ stdAddChar * star (χ n) := by
      rw [invDFT_apply', hχ.fourierTransform_eq_inv_mul_gaussSum, neg_neg, smul_eq_mul,
        χ.star_apply', mul_comm (χ⁻¹ n), mul_assoc]
    have h_theta : gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) u =
        (q : ℂ)⁻¹ * gaussSum χ stdAddChar * star (gaussianTheta j (fun n : ℕ ↦ χ n) u) := by
      simp [TauCeti.gaussianTheta_def, tsum_star, h_coeff, mul_assoc, ← tsum_mul_left]
    simp [h_theta, DirichletCharacter.norm_gaussSum_stdAddChar hχ, field]
  rw [TauCeti.norm_gaussianThetaSeries, TauCeti.norm_gaussianThetaSeries, ← h_dual,
    ← gaussianTheta_poisson_summation hχ_ne hχ_parity ht, sqrt_inv, sqrt_mul hq.le]
  simp [field, sq_sqrt ht.le]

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
  -- For `t ≤ 1` pass to `𝓕⁻ χ`, an average of numbers of modulus at most `1`.
  have h_dft (n : ℕ) : ‖𝓕⁻ χ n‖ ≤ 1 := by
    grw [invDFT_apply, norm_smul,
      norm_sum_le_of_le (n := fun _ ↦ (1 : ℝ)) _ fun a _ ↦ by simp [χ.norm_le_one]]
    simp [NeZero.ne q]
  have h_pos : 0 < (q * t)⁻¹ := inv_pos.2 (mul_pos (Nat.cast_pos.2 (NeZero.pos q)) ht)
  refine le_of_mul_le_mul_left ?_ ht
  calc t * ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖
    _ = ‖gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) (q * t)⁻¹‖ :=
      gaussianTheta_poisson_summation hχ_ne hχ_parity ht
    _ ≤ 3 * rexp (-(q * t)⁻¹) / (q * t)⁻¹ := TauCeti.norm_gaussianTheta_le (fun n ↦ h_dft n) h_pos
    _ ≤ 3 * rexp (1 - t) / (q * t)⁻¹ := by gcongr; linarith
    _ = t * (3 * q * rexp 1 * rexp (-t)) := by simp [sub_eq_add_neg, Real.exp_add, field]

/-- For `χ ≠ 1` of parity `j` and `re s > 0`, the Mellin transform of `∑_{n ≥ 1} χ(n) w(n u)` at `s`
is `Γ_j(s) L(s, χ)`, where `Γ_j` is the Mellin transform of `w(z) = z ^ j e^(-π z²)`. This extends
`mellin_gaussianTheta` by analytic continuation. -/
lemma mellin_gaussianTheta_char (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hs : 0 < s.re) :
    mellin (gaussianTheta j fun n : ℕ ↦ χ n) s = gaussianMellin j s * χ.LFunction s := by
  -- Both sides are holomorphic for `re s > 0` and agree for `re s > 1` by `mellin_gaussianTheta`.
  let f : ℂ → ℂ := mellin (gaussianTheta j fun n : ℕ ↦ χ n)
  let g (z : ℂ) : ℂ := gaussianMellin j z * χ.LFunction z
  have hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.re} :=
    (mellin_differentiableOn_and_bounded
      (fun _ ↦ norm_gaussianTheta_char_le hχ_ne hχ_parity) TauCeti.measurable_gaussianTheta).1
  have hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} :=
    gaussianMellin_differentiableOn_and_bdd.1.mul (by fun_prop)
  have h_agree : EqOn f g {z : ℂ | 1 < z.re} := fun z hz ↦ by
    simp only [f, g, mellin_gaussianTheta (fun n ↦ χ.norm_le_one n) hz, χ.LFunction_eq_LSeries hz]
  exact hf.eqOn_of_eqOn_re_gt hg h_agree hs

/-- **Riemann's formula.** For `χ ≠ 1` with `χ(-1) = (-1) ^ j` and `re s > 0` the
identity `∫_0^∞ θ_χ(u) u ^ (s - 1/2) du / u = Γ_j(s) L(s, χ)` holds with absolute convergence
(`HasMellin`), where `θ_χ` is `gaussianThetaSeries` and `Γ_j` the Mellin transform of
`z ^ j e^(-π z²)`. -/
theorem hasMellin_gaussianThetaSeries_char (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hs : 0 < s.re) :
    HasMellin (gaussianThetaSeries j fun n : ℕ ↦ χ n) (s - 2⁻¹)
      (gaussianMellin j s * χ.LFunction s) := by
  have h_conv : MellinConvergent (gaussianTheta j fun n : ℕ ↦ χ n) s :=
    (mellinConvergent_and_differentiableAt (fun _ ↦ norm_gaussianTheta_char_le hχ_ne hχ_parity)
      TauCeti.measurable_gaussianTheta hs).1
  refine ⟨h_conv.congr_fun (fun _ ht ↦ (cpow_smul_gaussianThetaSeries s ht).symm)
    measurableSet_Ioi, ?_⟩
  rw [mellin_gaussianThetaSeries_sub_half, mellin_gaussianTheta_char hχ_ne hχ_parity hs]

/-- On an upper ray in the positive half-line, integrating against `dt / t` amounts to
dividing the integrand by `t`. -/
private lemma integral_multHaar_Ioi {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) :
    ∫ t in Ioi a, f t ∂TauCeti.multHaar = ∫ t in Ioi a, f t / t := by
  rw [TauCeti.multHaar_def,
    setIntegral_withDensity_eq_setIntegral_toReal_smul measurable_inv.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ha)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : a < t) ↦ ?_
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (ha.trans ht.le)), smul_eq_mul, div_eq_inv_mul]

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
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa [f, r, inv_pow, sq_sqrt hq.le, div_eq_mul_inv, mul_comm] using
      norm_gaussianThetaSeries_inv hχ_ne hχ_parity hχ (hr.trans hu)
  simpa only [integral_multHaar_eq_setIntegral, smul_eq_mul, ← div_eq_inv_mul,
    integral_multHaar_Ioi hr.le, two_nsmul, two_mul] using
    integral_multHaar_eq_two_smul_of_sq_div (f := f) hr hsym

end New

end
