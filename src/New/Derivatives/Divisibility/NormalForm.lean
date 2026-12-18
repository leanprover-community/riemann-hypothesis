module

public import TauCeti.NumberTheory.Padics.Coupling.NormalForm
public import TauCeti.NumberTheory.Padics.Coupling.Derivative

import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Dvd
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Rescale
public import Lib.General.Algebra.IntegralPowerSeries
import Lib.General.Algebra.SeriesCongruences

/-!
# Couplings and the normal form

* `New.coupling`, `New.couplingSum`, `New.HasNormalForm`: the couplings `Γ_e` and the normal form
  `F(ϖ z) = W exp (c_ϖ Ξ)` with `W` integral, `c_ϖ = ϖ ^ (p + 1) / p` and
  `Ξ = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`, for any rule that assigns partners to places.
* `New.HasNormalForm.rescale`: the normal form is kept, with other numbers `λ_{e j}`, under
  `z ↦ α z` with `α` integral.
* `New.HasNormalForm.norm_coeff_subst_le_one`: if `F` has the normal form and `Z` is integral
  without constant term, then `F(ϖ Z)` is integral in degrees at most `B` if the couplings `Γ_e(Z)`
  with `e ∈ S`, `e ≤ log_p B` are divisible by some `π` with `‖c_ϖ π‖ ≤ p ^ (-1 / (p - 1))`.
* `New.HasNormalForm.of_dvd_sub`: it is enough to know the exponent modulo such a `π`.
* `New.dvd_pderiv_couplingSum_sub`: the derivatives of `Ξ` modulo `p`, if `0 ∉ S`. They are not
  needed for the divisibility bound, only for its sharpness.

## Notation

* `valRingCp p` is the valuation ring `𝒪` of `ℂ_[p]`; a series over it is called integral.
* `seriesToCp W` is the series `W` over `𝒪`, seen as a series over `ℂ_[p]`.
* `expSubst g` is the series `exp g`, for `g` without constant term.
* The variables `z_x` are indexed by pairs `x = (τ, i)` in `Φ × c`, for finite types `Φ` and `c`;
  the elements `τ` of `Φ` are called places.
-/

@[expose] public section

open MvPowerSeries WithPiTopology IsLocalRing

namespace New

variable {p : ℕ} [Fact p.Prime] {Φ c : Type} [Fintype Φ] [Fintype c]

/-- The coupling `Γ_e = ∑ z_(τ,i) ^ p ^ e * z_(τ',i)`, summed over all `(τ, i) : Φ × c`, where
`τ' = pr e τ` is the partner of `τ`. -/
noncomputable abbrev coupling (pr : ℕ → Φ → Φ) (e : ℕ) : MvPowerSeries (Φ × c) (valRingCp p) :=
  MvPowerSeries.coupling p pr e

/-- The series `Ξ = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`, where `λ_{e j} = l e j` and `Γ_e` is the
coupling for the partner rule `pr`. -/
noncomputable abbrev couplingSum (S : Set ℕ) (pr : ℕ → Φ → Φ) (l : ℕ → ℕ → valRingCp p) :
    MvPowerSeries (Φ × c) (valRingCp p) :=
  MvPowerSeries.couplingSum p S pr l

/-- `F` has the normal form with the given numbers `ϖ` and `λ_{e j} = l e j`:
`F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral and
`c_ϖ = ϖ ^ (p + 1) / p`. -/
def HasNormalForm (S : Set ℕ) (pr : ℕ → Φ → Φ) (ϖ : ℂ_[p]) (l : ℕ → ℕ → valRingCp p)
    (F : MvPowerSeries (Φ × c) ℂ_[p]) : Prop :=
  ∃ W : MvPowerSeries (Φ × c) (valRingCp p),
    F.rescale (fun _ : Φ × c ↦ ϖ) =
      seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • seriesToCp (couplingSum S pr l))

variable {S : Set ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]} {l : ℕ → ℕ → valRingCp p}
  {F : MvPowerSeries (Φ × c) ℂ_[p]}

/-- A substitution `Z` that is allowed (`HasSubst Z`) commutes with the exponential:
`(exp g)(Z) = exp (g(Z))` if `g(0) = 0`. -/
lemma subst_expSubst {σ τ : Type} {g : MvPowerSeries σ ℂ_[p]} (hg : constantCoeff g = 0)
    {Z : σ → MvPowerSeries τ ℂ_[p]} (hZ : HasSubst Z) :
    (expSubst g).subst Z = expSubst (g.subst Z) :=
  subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hg).const hZ _

/-- The sum `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j` that defines `couplingSum S pr l` converges, as the
orders of its terms tend to infinity. -/
lemma hasSum_couplingSum :
    HasSum (fun x : S × ℕ ↦ l x.1 x.2 • coupling pr x.1 ^ p ^ x.2)
      (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) :=
  MvPowerSeries.hasSum_couplingSum (Fact.out : p.Prime).one_lt

/-- The series `couplingSum S pr l = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j` has no constant term. -/
lemma constantCoeff_couplingSum :
    constantCoeff (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) = 0 :=
  MvPowerSeries.constantCoeff_couplingSum (Fact.out : p.Prime).ne_zero

/-- Including the integral coefficients in `ℂ_[p]` commutes with the coupling sum. -/
private lemma seriesToCp_couplingSum :
    seriesToCp (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) =
      MvPowerSeries.couplingSum p S pr (fun e j ↦ (l e j : ℂ_[p])) := by
  have h_map (e : ℕ) :
      seriesToCp (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)) =
        MvPowerSeries.coupling p pr e := map_coupling _ _ _ _
  have h_cont : Continuous (seriesToCp (σ := Φ × c) (p := p)) :=
    continuous_pi fun d ↦ continuous_subtypeVal.comp (continuous_coeff (valRingCp p) d)
  refine HasSum.unique ?_ (MvPowerSeries.hasSum_couplingSum (Fact.out : p.Prime).one_lt)
  simpa only [Function.comp_def, seriesToCp_smul, map_pow, h_map] using
    (hasSum_couplingSum (S := S) (pr := pr) (l := l)).map seriesToCp h_cont

/-- In Tau Ceti's normal form the integral factor is a series over `ℂ_[p]` with coefficients of
norm at most one. Here it is a series over `valRingCp p`. -/
private lemma hasNormalForm_iff_norm :
    HasNormalForm S pr ϖ l F ↔
      MvPowerSeries.HasNormalForm p S pr ϖ (fun e j ↦ (l e j : ℂ_[p])) F := by
  rw [HasNormalForm, MvPowerSeries.hasNormalForm_iff, ← seriesToCp_couplingSum]
  constructor
  · rintro ⟨W, hW⟩
    exact ⟨seriesToCp W, fun d ↦ (coeff d W).property, hW⟩
  · rintro ⟨W, hW, h_eq⟩
    exact ⟨fun d ↦ ⟨W d, hW d⟩, h_eq⟩

namespace HasNormalForm

/-- To prove that `F` has the normal form `F(ϖ z) = W exp (c_ϖ Ξ₀)`, where `W` is integral,
`c_ϖ = ϖ ^ (p + 1) / p` and `Ξ₀ = couplingSum S pr l`, it is enough to know the exponent modulo a
`π` with `‖c_ϖ π‖ ≤ p ^ (-1 / (p - 1))`: it suffices that `F(ϖ z) = W exp (c_ϖ Ξ)` with `W`, `Ξ`
integral, `Ξ(0) = 0` and `Ξ ≡ Ξ₀` modulo `π`. -/
lemma of_dvd_sub {π : valRingCp p}
    (hπ : ‖ϖ ^ (p + 1) / p * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {W Ξ : MvPowerSeries (Φ × c) (valRingCp p)} (hΞ : constantCoeff Ξ = 0)
    (h_dvd : C π ∣ Ξ - couplingSum S pr l)
    (hF : F.rescale (fun _ : Φ × c ↦ ϖ) =
      seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • seriesToCp Ξ)) :
    HasNormalForm S pr ϖ l F := by
  apply hasNormalForm_iff_norm.mpr
  refine MvPowerSeries.HasNormalForm.of_norm_coeff_sub_le (r := ‖(π : ℂ_[p])‖)
    (W := seriesToCp W) (Ξ' := seriesToCp Ξ) (by simpa only [norm_mul, one_div] using hπ)
    (fun d ↦ (coeff d W).property) (by simp [hΞ]) (fun d ↦ ?_) hF
  rw [← seriesToCp_couplingSum, ← map_sub]
  exact valRingCp.dvd_iff_norm_le.1 ((C_dvd_iff_dvd_coeff _ _).1 h_dvd d)

/-- Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W`
integral. Then, for integral `α`, the series `F(α z)` has the normal form with the same `ϖ` and with
`λ_{e j}` multiplied by `α ^ ((p ^ e + 1) p ^ j)`. -/
lemma rescale (hF : HasNormalForm S pr ϖ l F) (α : valRingCp p) :
    HasNormalForm S pr ϖ (fun e j : ℕ ↦ α ^ ((p ^ e + 1) * p ^ j) * l e j)
      (F.rescale fun _ : Φ × c ↦ (α : ℂ_[p])) := by
  apply hasNormalForm_iff_norm.mpr
  simpa using (hasNormalForm_iff_norm.mp hF).rescale (Fact.out : p.Prime).one_lt
    (α := (α : ℂ_[p])) α.property

end HasNormalForm

/-- Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)`. Let
`‖c_ϖ π‖ ≤ p ^ (-1 / (p - 1))`, and let the series `Z_x` be integral without constant term, with `π`
dividing `Γ_e(Z)` for all `e ∈ S` with `e ≤ log_p B`. Then the coefficients of `F(ϖ Z)` in degrees
at most `B` have norm at most `1`. -/
lemma HasNormalForm.norm_coeff_subst_le_one (hF : HasNormalForm S pr ϖ l F) {π : valRingCp p}
    (hπ : ‖ϖ ^ (p + 1) / p * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ e ∈ S, e ≤ p.log B →
      C π ∣ (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z)
    {m : τ →₀ ℕ} (hm : m.degree ≤ B) :
    ‖coeff m (F.subst fun x : Φ × c ↦ ϖ • seriesToCp (Z x))‖ ≤ 1 := by
  refine (hasNormalForm_iff_norm.mp hF).norm_coeff_subst_le_one
    (fun e j ↦ (l e j).property) (r := ‖(π : ℂ_[p])‖) (norm_nonneg _) π.property
    (by simpa only [norm_mul, one_div] using hπ) (Z := fun x ↦ seriesToCp (Z x))
    (fun x d ↦ (coeff d (Z x)).property) (by simp [hZ]) ?_ hm
  intro e he hle d _
  rw [← map_coupling (valRingCp p).subtype, ← map_subst (hasSubst_of_constantCoeff_zero hZ)]
  exact valRingCp.dvd_iff_norm_le.1 ((C_dvd_iff_dvd_coeff _ _).1 (hΓ e he hle) d)

variable [DecidableEq Φ] [DecidableEq c]

/-- If `y` is the partner of `x` for `e`, then `z_x ^ p ^ e` has coefficient `1` in
`partnerPowerSum (valRingCp p) p pr e y`. -/
lemma coeff_partnerPowerSum_self (e : ℕ) (x : Φ × c) :
    coeff (.single x (p ^ e)) (partnerPowerSum (valRingCp p) p pr e (pr e x.1, x.2)) = 1 := by
  simp [partnerPowerSum_def, coeff_X_pow,
    Finsupp.single_left_inj (pow_ne_zero e (Fact.out : p.Prime).ne_zero)]

/-- The only monomials of the partner power sum are the `z_x ^ p ^ e` with `y` the partner of
`x` for `e`. -/
lemma exists_single_of_coeff_partnerPowerSum_ne_zero {e : ℕ} {y : Φ × c} {d : Φ × c →₀ ℕ}
    (h_ne : coeff d (partnerPowerSum (valRingCp p) p pr e y) ≠ 0) :
    ∃ x : Φ × c, (pr e x.1, x.2) = y ∧ d = .single x (p ^ e) := by
  rw [partnerPowerSum_def, map_sum] at h_ne
  obtain ⟨x, hx, h_coeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_ne
  exact ⟨x, (Finset.mem_filter.1 hx).2, by simpa [coeff_X_pow] using h_coeff⟩

section NonZeroExponents

variable (hS : 0 ∉ S)
include hS

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If `0 ∉ S`, then
modulo `p` only the linear factors in the terms `j = 0` count in the derivatives:
`∂Ξ / ∂z_y ≡ ∑_{e ∈ S} λ_{e 0} * partnerPowerSum (valRingCp p) p pr e y`. -/
lemma dvd_pderiv_couplingSum_sub (y : Φ × c) :
    C (p : valRingCp p) ∣
      pderiv y (couplingSum S pr l) - ∑' e : S, l e 0 • partnerPowerSum (valRingCp p) p pr e y := by
  refine (C_dvd_iff_dvd_coeff _ _).2 fun d ↦ valRingCp.dvd_iff_norm_le.2 ?_
  change ‖coeff d (pderiv y (couplingSum S pr l) -
    ∑' e : S, l e 0 • partnerPowerSum (valRingCp p) p pr e y)‖ ≤ ‖(p : valRingCp p)‖
  have h_norm (e j : ℕ) : ‖l e j‖ ≤ 1 := (l e j).property
  simpa only [couplingSum, coupling, MvPowerSeries.couplingSum_def,
    MvPowerSeries.coupling_def, MvPowerSeries.partnerPowerSum_def] using
    MvPowerSeries.norm_coeff_pderiv_couplingSum_sub_le
      (Fact.out : p.Prime).one_lt hS h_norm y d

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If `0 ∉ S`, then
modulo the maximal ideal of `valRingCp p` the coefficients of `∂Ξ / ∂z_y` are those of
`∑_{e ∈ S} λ_{e 0} * partnerPowerSum (valRingCp p) p pr e y`. -/
lemma residue_coeff_pderiv_couplingSum_eq (y : Φ × c) (d : Φ × c →₀ ℕ) :
    residue (valRingCp p) (coeff d (pderiv y (couplingSum S pr l))) =
      residue (valRingCp p)
        (∑' e : S, l e 0 * coeff d (partnerPowerSum (valRingCp p) p pr e y)) := by
  have h_summable : Summable fun e : S ↦ l e 0 • partnerPowerSum (valRingCp p) p pr e y :=
    MvPowerSeries.summable_smul_partnerPowerSum (pr := pr) (S := S)
      (Fact.out : p.Prime).one_lt (fun e ↦ l e 0) y
  have h_sum : ∑' e : S, l e 0 * coeff d (partnerPowerSum (valRingCp p) p pr e y) =
      coeff d (∑' e : S, l e 0 • partnerPowerSum (valRingCp p) p pr e y) :=
    (hasSum_iff_hasSum_coeff.1 h_summable.hasSum d).tsum_eq
  obtain ⟨a, ha⟩ : (p : valRingCp p) ∣ coeff d (pderiv y (couplingSum S pr l)) -
      ∑' e : S, l e 0 * coeff d (partnerPowerSum (valRingCp p) p pr e y) := by
    simpa only [h_sum, ← map_sub] using
      (C_dvd_iff_dvd_coeff _ _).1 (dvd_pderiv_couplingSum_sub hS y) d
  rw [sub_eq_iff_eq_add'] at ha
  simp only [ha, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero]

omit [DecidableEq Φ] [DecidableEq c] in
/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. Let `0 ∉ S` and
`e ∈ S`, and let `y = (pr e τ, i)` be the partner of `x = (τ, i)` for `e`. Modulo the maximal ideal
of `valRingCp p`, the coefficient of the one monomial `z_x ^ p ^ e` in `∂Ξ / ∂z_y` is `λ_{e 0}`. -/
lemma residue_coeff_pderiv_couplingSum {e : ℕ} (he : e ∈ S) (x : Φ × c) :
    residue (valRingCp p)
        (coeff (.single x (p ^ e)) (pderiv (pr e x.1, x.2) (couplingSum S pr l))) =
      residue (valRingCp p) (l e 0) := by
  classical
  have h_zero (e' : S) (h_ne : e' ≠ ⟨e, he⟩) :
      coeff (.single x (p ^ e)) (partnerPowerSum (valRingCp p) p pr e' (pr e x.1, x.2)) = 0 := by
    by_contra h_ne_zero
    obtain ⟨x', -, h_eq⟩ := exists_single_of_coeff_partnerPowerSum_ne_zero h_ne_zero
    have h_pow : p ^ (e' : ℕ) = p ^ e := by
      rw [← Finsupp.degree_single x (p ^ e), h_eq, Finsupp.degree_single]
    exact h_ne (Subtype.ext (Nat.pow_right_injective (Fact.out : p.Prime).two_le h_pow))
  rw [residue_coeff_pderiv_couplingSum_eq hS, tsum_eq_single ⟨e, he⟩ fun e' h_ne ↦ by
    simp [h_zero e' h_ne], coeff_partnerPowerSum_self, mul_one]

omit [DecidableEq Φ] [DecidableEq c] in
/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If `0 ∉ S`, then
modulo the maximal ideal of `𝒪 = valRingCp p` the series `∂Ξ / ∂z_y` has only monomials
`z_x ^ p ^ e` with `e ∈ S` and `y = (pr e τ, i)` the partner of `x = (τ, i)` for `e`. -/
lemma exists_eq_single_of_residue_coeff_pderiv_ne_zero {y : Φ × c} {d : Φ × c →₀ ℕ}
    (h_ne : residue (valRingCp p) (coeff d (pderiv y (couplingSum S pr l))) ≠ 0) :
    ∃ e ∈ S, ∃ x : Φ × c, (pr e x.1, x.2) = y ∧ d = .single x (p ^ e) := by
  classical
  by_contra h_none
  have h_zero (e : S) : coeff d (partnerPowerSum (valRingCp p) p pr e y) = 0 :=
    by_contra fun he ↦ h_none ⟨e, e.property, exists_single_of_coeff_partnerPowerSum_ne_zero he⟩
  simp [residue_coeff_pderiv_couplingSum_eq hS, h_zero] at h_ne

end NonZeroExponents

end New
