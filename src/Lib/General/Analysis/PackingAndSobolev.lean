module

import TauCeti.Analysis.Sobolev.Trace.Cube

public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Separation.CompletelyRegular
public import Lib.Speed
import Lib.General.Measure.IntegralOperators

/-!
# Packing bounds for separated points and Sobolev trace inequalities
The first results count and sum over points `f i` of a finite-dimensional real normed space `V` at
mutual distance at least `m > 0`. Here `d = finrank ℝ V`. The remaining result bounds the value of
a function at the corner of a cube by `L²` norms of the function and of its partial derivatives.

## Main definitions and results

* `New.encard_le_of_separated`: at most `(1 + 2R/m)^d` such points lie in the ball `‖x‖ ≤ R`,
  where `R ≥ 0`, by comparing volumes.
* `New.tsum_le_of_separated`: if `u i ≥ 1`, `‖f i‖ ≤ R * u i`, `R ≥ 0`, `d < A` and
  `A ≤ c (A - d)`, then `∑ u i ^ (-A) ≤ (1 + 2R/m)^d * c`, by the layer bound
  `New.DiscreteSeries.integral_rpow_neg_le_of_measure_le`.
* `New.tsum_inv_pow_le_of_separated`: if the points satisfy `‖f i‖ ≥ m` and `n ≥ d + 2`, then
  `∑ ‖f i‖⁻¹ ^ n ≤ (5/m)^n`.
* `New.sobolev_trace_cube`: Sobolev trace at the corner of a cube `[0, ε] ^ D` with a parameter
  space, for functions `f i` indexed by the words `i` in a finite alphabet, where the norms of the
  partial derivatives of `f i` are bounded by `Λ ∑ l, ‖f (l :: i)‖`, the sum over the letters `l`.
-/

@[expose] public section

/-! ## Packing bounds and sums over separated points -/

namespace New

section Packing

open Module MeasureTheory Measure Metric

variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : I → V} {m R A c : ℝ} (hm : 0 < m)
include hm

/-- Packing bound: in a finite-dimensional real normed space `V`, if the points `f i`, for `i` in
`S`, have pairwise distances at least `m > 0` and norms at most `R`, then `S` has
at most `(1 + 2R/m) ^ finrank ℝ V` elements. -/
lemma encard_le_of_separated {S : Set I}
    (hf : S.Pairwise fun i j : I ↦ m ≤ ‖f i - f j‖) (hf_le : ∀ i ∈ S, ‖f i‖ ≤ R) :
    S.encard ≤ ENNReal.ofReal ((1 + 2 * R / m) ^ finrank ℝ V) := by
  rcases S.eq_empty_or_nonempty with hS | ⟨i, hi⟩
  · simp [hS]
  have hR : 0 ≤ R := (norm_nonneg (f i)).trans (hf_le i hi)
  -- Volume count: the balls of radius `m / 2` around the points are disjoint and lie in the ball of
  -- radius `R + m / 2 = (1 + 2 * R / m) * (m / 2)` around `0`.
  borelize V
  have h_disj : Pairwise (Function.onFun Disjoint fun i : S ↦ ball (f i) (m / 2)) :=
    hf.subtype.mono fun i j hij ↦ ball_disjoint_ball (by simpa [dist_eq_norm] using hij)
  rw [← ENNReal.mul_le_mul_iff_left (measure_ball_pos addHaar (0 : V) (half_pos hm)).ne'
    measure_ball_ne_top]
  calc
    S.encard * addHaar (ball (0 : V) (m / 2)) = ∑' i : S, addHaar (ball (f i) (m / 2)) := by
      simp [addHaar_ball_center]
    _ ≤ addHaar (⋃ i : S, ball (f i) (m / 2)) :=
      tsum_meas_le_meas_iUnion_of_disjoint _ (by measurability) h_disj
    _ ≤ addHaar (ball (0 : V) ((1 + 2 * R / m) * (m / 2))) := measure_mono <|
      Set.iUnion_subset fun i : S ↦ ball_subset (by simpa [field] using hf_le i i.prop)
    _ = _ := addHaar.addHaar_ball_mul_of_pos 0 (by positivity) (m / 2)

/-- Let points `f i` of a real normed space of finite dimension `d` have mutual distances at least
`m > 0`, with `‖f i‖ ≤ R * u i`, `u i ≥ 1` and `R ≥ 0`. If `A > d` and `A ≤ c (A - d)`, then
`∑ u i ^ (-A)` converges and is at most `(1 + 2R/m) ^ d * c`. -/
lemma tsum_le_of_separated (hR : 0 ≤ R)
    (hf : Pairwise fun i j : I ↦ m ≤ ‖f i - f j‖) {u : I → ℝ} (hu_one : ∀ i : I, 1 ≤ u i)
    (hu : ∀ i : I, ‖f i‖ ≤ R * u i) (hA : finrank ℝ V < A) (hc : A ≤ c * (A - finrank ℝ V)) :
    Summable (fun i : I ↦ u i ^ (-A)) ∧
    ∑' i : I, u i ^ (-A) ≤ (1 + 2 * R / m) ^ finrank ℝ V * c := by
  -- Apply `integral_rpow_neg_le_of_measure_le` to `u ≥ 1` and the counting measure on `I`: if
  -- `ν {u ≤ r} ≤ (K r ^ e) ^ d * v` for all `r ≥ 1`, `e d < A` and `A ≤ c (A - e d)`, then
  -- `∫ u ^ (-A) dν ≤ K ^ d * c * v`. Here `K = 1 + 2 * R / m`, `d = finrank ℝ V`, `e = v = 1`.
  let : MeasurableSpace I := ⊤
  -- The points with `u i ≤ r` lie in the ball of radius `R * r`, so packing bounds their number.
  have h_count (r : ℝ) (hr : r ≥ 1) :
      count {i : I | u i ≤ r} ≤ .ofReal (((1 + 2 * R / m) * r ^ 1) ^ finrank ℝ V) * 1 := by
    have h_ball (i : I) (hi : i ∈ {i : I | u i ≤ r}) : ‖f i‖ ≤ R * r := by grw [hu, hi.out]
    have h_radius : 1 + 2 * (R * r) / m ≤ (1 + 2 * R / m) * r := by grind
    grw [count_apply .of_discrete, mul_one, pow_one,
      encard_le_of_separated hm (hf.set_pairwise _) h_ball, h_radius]
  obtain ⟨h_int, h_le⟩ := DiscreteSeries.integral_rpow_neg_le_of_measure_le measurable_from_top
    hu_one
    (by positivity) ENNReal.one_ne_top h_count (by simpa using hA) (by simpa using hc)
  exact ⟨(integrable_count_iff.1 h_int).of_norm,
    by simpa [count, integral_sum_measure h_int] using h_le⟩

/-- Let points `f i` of a real normed space of finite dimension `d` have norms and mutual
distances at least `m > 0`. For a natural number `n ≥ d + 2`, `∑ ‖f i‖⁻¹ ^ n` converges and is
at most `(5/m) ^ n`. -/
lemma tsum_inv_pow_le_of_separated (hf : Pairwise fun i j : I ↦ m ≤ ‖f i - f j‖)
    (hf_ge : ∀ i : I, m ≤ ‖f i‖) {n : ℕ} (hn : finrank ℝ V + 2 ≤ n) :
    Summable (fun i : I ↦ ‖f i‖⁻¹ ^ n) ∧ ∑' i : I, ‖f i‖⁻¹ ^ n ≤ (5 / m) ^ n := by
  -- Take `u i = ‖f i‖ / m`, `R = m`, `A = n` and `c = 1 + n / 2` in `tsum_le_of_separated`.
  have hc : (n : ℝ) ≤ (1 + n * 2⁻¹) * (n - finrank ℝ V) := by
    nlinarith only [show (finrank ℝ V : ℝ) + 2 ≤ n from mod_cast hn]
  obtain ⟨h_summable, h_le⟩ := tsum_le_of_separated (u := fun i ↦ m⁻¹ * ‖f i‖) hm hm.le hf
    (fun i ↦ (one_le_inv_mul₀ hm).2 (hf_ge i)) (fun i ↦ by simp [field]) (mod_cast by lia) hc
  have h_scale (i : I) : (m⁻¹ * ‖f i‖) ^ (-(n : ℝ)) = m ^ n * ‖f i‖⁻¹ ^ n := by
    simp [mul_pow, mul_comm]
  -- Pull `m ^ n` out of the sum; the factor `1 + 2 * m / m` is `1 + 2`.
  simp only [h_scale, tsum_mul_left, mul_div_cancel_right₀ _ hm.ne'] at h_summable h_le
  refine ⟨(summable_mul_left_iff (pow_ne_zero n hm.ne')).1 h_summable, ?_⟩
  rw [div_pow, le_div_iff₀' (by positivity)]
  -- Bernoulli's inequality gives `1 + n / 2 ≤ (3 / 2) ^ n`, and `3 * (3 / 2) ≤ 5`.
  calc m ^ n * ∑' i : I, ‖f i‖⁻¹ ^ n ≤ (1 + 2) ^ finrank ℝ V * (1 + n * 2⁻¹ : ℝ) := h_le
    _ ≤ (1 + 2) ^ n * (1 + 2⁻¹) ^ n := by
      grw [one_add_mul_le_pow (by norm_num) n, show finrank ℝ V ≤ n by lia]
      norm_num
    _ ≤ 5 ^ n := by grw [← mul_pow, show ((1 + 2) * (1 + 2⁻¹) : ℝ) ≤ 5 by norm_num]

end Packing

/-! ## Sobolev trace inequality at the corner of a cube -/

section SobolevChain

open MeasureTheory Function Set ENNReal Fintype

/-- Sobolev trace at the corner of a cube. Let `D` and `L` be finite types and, for every word
(list) `i` in the alphabet `L`, let `f i x ω` take values in a real inner product space and be
measurable in `x ∈ ℝ ^ D` and a parameter `ω`.
Let `0 < ε ≤ 1`. Assume that for almost all `ω` every partial derivative of `f i` on the cube
`[0, ε] ^ D` exists and has norm at most `Λ ∑ l, ‖f (l :: i)‖` (here `update x d t` is the point
`x` with its coordinate `d` changed to `t`), and that the integral of `‖f i‖²` over the cube and
`ω` is at most `K` for all words `i` of length at most `|D|`. Then, for the empty word `[]`,
`∫ ‖f [] 0 ω‖² dω ≤ (2 (1 + (|L| Λ)²) / ε) ^ |D| * K`. -/
lemma sobolev_trace_cube {Ω E L D : Type*} [MeasurableSpace Ω] {σ : Measure Ω} [SFinite σ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [Fintype L] [Fintype D] [DecidableEq D]
    (f : List L → (D → ℝ) → Ω → E) (h_meas : ∀ i : List L, Measurable ↿(f i))
    {ε Λ : ℝ} {K : ℝ≥0∞} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (h_deriv : ∀ᵐ ω : Ω ∂σ, ∀ (i : List L) (d : D) (x : D → ℝ) (t : ℝ),
      update x d t ∈ Icc 0 (fun _ : D ↦ ε) →
      ∃ f' : E,
        HasDerivAt (fun s : ℝ ↦ f i (update x d s) ω) f' t ∧
        ‖f'‖ ≤ ∑ l : L, Λ * ‖f (l :: i) (update x d t) ω‖)
    (h_cube : ∀ i : List L, i.length ≤ card D →
      ∫⁻ x : D → ℝ in Icc 0 fun _ : D ↦ ε, ∫⁻ ω : Ω, ‖f i x ω‖ₑ ^ 2 ∂σ ≤ K) :
    ∫⁻ ω : Ω, ‖f [] 0 ω‖ₑ ^ 2 ∂σ ≤
      ENNReal.ofReal ((2 / ε * (1 + (card L * Λ) ^ 2)) ^ card D) * K := by
  -- Apply Tau Ceti's cube Sobolev inequality at the origin, then drop the `ε ≤ 1` factor.
  have hzero : (fun j : D ↦ (0 : D → ℝ) j + ε) = fun _ : D ↦ ε := by
    ext; exact zero_add ε
  have h_tau := TauCeti.lintegral_eNorm_sq_le_ofReal_pow_mul_of_mem_Icc
    (x₀ := 0) (x := 0) f (fun i _ ↦ h_meas i) hε
    (hzero ▸ ⟨le_rfl, fun _ ↦ hε.le⟩)
    (h_deriv.mono fun ω hω i _ d z hz ↦ by
      rw [hzero] at hz
      have hmem {t : ℝ} (ht : t ∈ Icc 0 ε) : update z d t ∈ Icc 0 fun _ : D ↦ ε :=
        ⟨le_update_iff.2 ⟨ht.1, fun j _ ↦ hz.1 j⟩, update_le_iff.2 ⟨ht.2, fun j _ ↦ hz.2 j⟩⟩
      rw [Pi.zero_apply, zero_add]
      exact ⟨fun t ht ↦ (hω i d z t (hmem ht)).choose_spec.1.continuousAt.continuousWithinAt,
        fun t ht ↦ hω i d z t (hmem (Ioo_subset_Icc_self ht))⟩)
    (fun i hi ↦ hzero ▸ h_cube i hi)
  have hsq : (ε * card L * Λ) ^ 2 ≤ (card L * Λ) ^ 2 := by
    rw [mul_assoc, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  exact h_tau.trans (by gcongr)

end SobolevChain

end New
