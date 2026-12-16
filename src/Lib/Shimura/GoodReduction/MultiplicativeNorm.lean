module

import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction.Poincare.Mean
import TauCeti.Analysis.Complex.AppellHumbert.Torsion.MultiplicativeNorm
import TauCeti.RingTheory.Valuation.Basic
public import Lib.Shimura.GoodReduction.GaussSums
public import Lib.Shimura.ThetaModuli.PELThetaTori
import Lib.General.NumberTheory.SUnitsAndClassNumber
import Lib.General.Topology
import Lib.PadicComparison.Descent.TestCategory
public import Mathlib.Order.Filter.AtTopBot.ModEq

/-!
# Good reduction of theta tori from shift bounds on kernels of multiplications

The file gives a criterion for the main condition of good reduction of a torus `V / L` with
multiplications `New.ThetaTori.IsHermitianAction`. The condition
(`New.ThetaTori.HasMultiplicativeNorm`) is that the sup norm of sizes of theta functions is
multiplicative at the valuation `v`. The tool is a shift bound: `A.HasShiftBound v w C` (`w` has
the constant `C` in degree `A`) says `φ y ^ 2 ≤ C * ⨆ x, φ x * φ (x + w)` for all sizes `φ` of theta
functions of degree `A` and all torsion points `y`. Constants are obtained on the kernels of
multiplications `c` and descend along `c`, which gives multiplicativity.

## Main definitions and results

* `New.ThetaTori.IsHermitianAction.hasShiftBound_one_of_ker`: under arithmetic conditions on `c`,
  its kernel has the constant `1`.
* `New.ThetaTori.IsHermitianAction.hasShiftBound_of_torsionAction`,
  `New.ThetaTori.IsHermitianAction.eventually_hasShiftBound`: a constant descends along `c`; some
  constant exists.
* `New.ThetaTori.IsHermitianAction.hasMultiplicativeNorm_of_frequently_hasShiftBound`: if such `c`
  have arbitrarily small inverses, `New.ThetaTori.HasMultiplicativeNorm` holds.
* `New.ThetaTori.hasMultiplicativeNorm_of_expanding`: the multiplicative norm from arithmetic
  conditions on `R`, `B` and `p`.
* `New.ThetaTori.ThetaTorus.hasGoodReduction_and_val_card_eq_one`: let `v` be a valuation on `ℂ`
  whose valuation ring receives `𝓞 E` compatibly with `Φ v₀`, over a prime that is good for `D`.
  Then a theta torus has good reduction for `v`, and the order of `D.dualTorsion` is a unit.

Notions from other files:
* `New.ThetaTori.IsHermitianAction.multiplier`: The canonical multiplier x ↦ exp(πi E(βx, x)) of the
  hermitian data, where E is the Riemann form of B.
* `New.ThetaTori.HasGoodReduction`: a polarisation whose dual lattice is mapped into the lattice by
  a `v`-unit, a level `r > 1` that is a `v`-unit, and a multiplicative sup norm of theta functions
  on the torsion points.

## Relation to the literature

Known result: Good reduction of unitary PEL abelian varieties, in analytic form without toric
degeneration. Suppose a torus with polarisation prime to p has non-unit multipliers that expand
arbitrarily, divide a power of p and are prime to their conjugates, and whose conjugates have unit
determinant on the Lie algebra. Then the supremum of a valuation of theta values at torsion points
is multiplicative. Source: K.-W. Lan, Elevators for degenerations of PEL structures, Math. Res.
Lett. 18 (2011); R. Kottwitz, Points on some Shimura varieties over finite fields, J. Amer. Math.
Soc. 5 (1992), §5 (division algebra case); for the CM case B. Conrad, Semistable reduction for
abelian varieties (notes), Prop. 6.3, after Serre and Tate, Ann. of Math. 88 (1968).
-/

@[expose] public section

/-!
## Shift bounds on kernels of multiplications and the multiplicative norm

Conventions: `h.normShift x` is translation of functions by `x` with the factor of automorphy of
`B`, divided by the multiplier `h.multiplier x`; `h.MulKernel c` is `c⁻¹ L / L`. The size
`New.ThetaTori.LatticeForm.sizeAt` of `f` at a torsion point `x` is `v (exp (-B x x / 2) * f x)`.
`New.ThetaTori.LatticeForm.sizes` is the set of sizes of theta functions of a given degree `B`, for
every multiplier `χ` such that `(B, χ)` is of ample type (`New.ThetaTori.IsAmpleType`:
Appell–Humbert data with positive Riemann form, `χ` of finite order on `L`).
-/

namespace New.ThetaTori.IsHermitianAction

open MeasureTheory Complex NNReal Function Finset LinearMap Ideal Filter FiniteDimensional

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R]
  {L : Submodule ℤ V} {B : LatticeForm L} {F : R →+* V →L[ℂ] V} {f : V → ℂ}
  {β c d : R}
  (h : IsHermitianAction L B F β) {v : Valuation ℂ ℝ≥0} [NeZero c] [NeZero d] {A : LatticeForm L}

/-- The action of `a` on the points of `V` of finite order modulo `L`: `x ↦ F a x`, again of finite
order because `F a` preserves `L`. -/
abbrev torsionAction (a : R) (x : torsionPoints L) : torsionPoints L :=
  ⟨F a x, Submodule.mem_torsionPoints_iff.mpr
    ((Submodule.mem_torsionPoints_iff.mp x.property).imp (by grind [IsHermitianAction]))⟩

/-- Every size in `A.sizes v` belongs to `TauCeti.AppellHumbertData.thetaSizes L v A`. -/
private lemma mem_thetaSizes_of_mem_sizes {φ : torsionPoints L → ℝ≥0} (hφ : φ ∈ A.sizes v) :
    φ ∈ TauCeti.AppellHumbertData.thetaSizes L v A := by
  obtain @⟨χ, g, h_ample, hg⟩ := hφ
  obtain ⟨n, hn, hχ⟩ := h_ample.finite_order
  have hD : h_ample.isAppellHumbert.toAppellHumbertData.IsAmpleType :=
    ⟨h_ample.isAppellHumbert.isPositive_toAppellHumbertData h_ample.isPosRiemann,
      isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, funext fun l ↦ Subtype.ext (by
        rw [Pi.pow_apply, Pi.one_apply, Circle.coe_pow, Circle.coe_one]
        exact hχ l l.property)⟩⟩
  refine TauCeti.AppellHumbertData.mem_thetaSizes_iff.mpr
    ⟨_, rfl, hD, g, h_ample.isAppellHumbert.mem_thetaSpace_toAppellHumbertData.mpr hg,
      funext fun x ↦ by
        simp [LatticeForm.sizeAt, thetaShift_apply, TauCeti.AppellHumbertData.thetaSize_apply]⟩

include h

/-! ### Normalised translations, sizes and torsion points -/

/-- The multiplier squares to one on the lattice: `h.multiplier l ^ 2 = 1` for `l ∈ L`. -/
lemma multiplier_sq (l : V) (hl : l ∈ L) : h.multiplier l ^ 2 = 1 :=
  h.isAppellHumbert.exp_riemannForm_pow_eq_one (nsmul_mem (h.map_mem β l hl) 1) (nsmul_mem hl 1)

lemma isAmpleType : IsAmpleType B h.multiplier where
  isAppellHumbert := h.isAppellHumbert
  isPosRiemann := isPosRiemann_of_re_pos h.pos
  finite_order := ⟨2, two_ne_zero, h.multiplier_sq⟩

/-- The size of `f` at the sum of torsion points `x` and `w` is the valuation of the value at `0` of
the normalised translate of `f` by `w` and then by `x`. -/
lemma sizeAt_add (x w : torsionPoints L) :
    B.sizeAt v f (x + w) = v (h.normShift x (h.normShift w f) 0) := by
  -- The normalising factors `h.multiplier x` and `h.multiplier w` have valuation 1 by
  -- `valuation_exp_riemannForm`.
  rw [← h.isAppellHumbert.sizeAt_thetaShift]
  simp [normalizedShift, LatticeForm.sizeAt,
    h.isAppellHumbert.valuation_exp_riemannForm (h.torsionAction β _), canonicalMultiplier]

lemma sizeAt_eq_normShift (x : torsionPoints L) : B.sizeAt v f x = v (h.normShift x f 0) := by
  simpa [normalizedShift, canonicalMultiplier] using h.sizeAt_add x 0

/-- View a hermitian action `h` as a `TauCeti.IsHermitianAction`. -/
private lemma toTauCeti : TauCeti.IsHermitianAction L F B β where
  map_mem a _ hl := h.map_mem a _ hl
  conj_apply u v := (h.conj_symm v u).symm
  re_apply_self_pos hu := h.pos _ hu
  exists_riemannForm_eq_intCast hl hm := h.riemannForm_integral _ hm _ hl
  apply_map := h.adjoint
  star_eq := h.star_eq_one_sub

/-- `h.toTauCeti` has the same dual lattice as `B`. -/
private lemma dualSubmodule_toTauCeti :
    h.toTauCeti.appellHumbertData.riemannForm.dualSubmodule L = B.dualLattice := by
  convert h.isAppellHumbert.toAppellHumbertData_dualSubmodule using 2
  exact LinearMap.ext₂ fun u v ↦ by
    rw [h.toTauCeti.riemannForm_appellHumbertData_apply,
      h.isAppellHumbert.toAppellHumbertData_riemannForm, riemannForm_def]

/-- The Poincaré kernel of `h.toTauCeti` at `(F c x, F (star c) x)` is the complex conjugate of
its value at `(F (star c) x, F c x)`. -/
private lemma poincareKernel_eq_conj_star (c : R) (x : V) :
    h.toTauCeti.poincareKernel (F c x) (F (star c) x) =
      starRingEnd ℂ (h.toTauCeti.poincareKernel (F (star c) x) (F c x)) := by
  -- Conjugate term by term and substitute `l ↦ -l` in the sum over the lattice.
  rw [h.toTauCeti.poincareKernel_eq_tsum, h.toTauCeti.poincareKernel_eq_tsum, conj_tsum,
    ← tsum_comp_neg]
  refine tsum_congr fun l ↦ ?_
  rw [h.toTauCeti.semichar_inv_eq_exp, h.toTauCeti.semichar_inv_eq_exp, ← exp_add, ← exp_add,
    ← exp_conj]
  -- The exponents differ by `B l (F β l) - B (F β l) l` by adjointness and symmetry.
  refine h.toTauCeti.exp_eq_of_mem_lattice l.property (h.toTauCeti.map_mem β l.property) ?_
  simp only [Submodule.coe_neg, map_neg, _root_.neg_apply, map_add, map_sub,
    map_div₀, map_ofNat, h.toTauCeti.conj_apply, h.adjoint, star_star, action_comm]
  ring

variable [IsDomain R] [IsFullRankLattice L] [Module.Finite ℤ R]

/-- A point `a` of `c⁻¹ L` (the vectors that `F c` maps into `L`) has finite order modulo `L`. -/
lemma mem_torsionPoints (a : divLattice L F c) : (a : V) ∈ torsionPoints L := by
  -- the index of `L` in `c⁻¹ L` is the order of the finite group `c⁻¹ L / L`
  apply Submodule.mem_torsionPoints_iff.mpr
  exact ⟨L.toAddSubgroup.relIndex (divLattice L F c), (Nat.card_pos (α := h.MulKernel c)).ne',
    L.toAddSubgroup.nsmul_relIndex_mem a.prop⟩

/-- For `c ≠ 0`, multiplication by `c` maps the points of finite order modulo `L` onto
themselves. -/
lemma torsionAction_surjective (c : R) [NeZero c] : Surjective (h.torsionAction c) := by
  rintro ⟨y, hy⟩
  obtain ⟨n, hn, hny⟩ := Submodule.mem_torsionPoints_iff.mp hy
  -- The preimage is `x = (F c).inverse y`. Since `F c (n • x) = n • y ∈ L`, the point `n • x` is
  -- torsion by `mem_torsionPoints`, and hence so is `x`.
  have hnx : n • (F c).inverse y ∈ divLattice L F c := by simp_all [divLattice]
  obtain ⟨m, hm, _⟩ : ∃ m ≠ (0 : ℕ), m • n • (F c).inverse y ∈ L :=
    Submodule.mem_torsionPoints_iff.mp (h.mem_torsionPoints ⟨n • (F c).inverse y, hnx⟩)
  have hmnx : (m * n) • (F c).inverse y ∈ L := by rwa [mul_smul]
  exact ⟨⟨(F c).inverse y, Submodule.mem_torsionPoints_iff.mpr ⟨m * n, mul_ne_zero hm hn, hmnx⟩⟩,
    Subtype.ext (by simp)⟩

/-! ### The theta identity and the kernel of a multiplication -/

/-- The kernel `a⁻¹ L ⧸ L` of multiplication by `a` on `V ⧸ L`, as a submodule quotient. -/
private abbrev comapQuot (_ : IsHermitianAction L B F β) (a : R) : Type :=
  ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸ L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V))

/-- Multiplication `F a` as a continuous linear automorphism of `V`, for `a ≠ 0`. -/
private noncomputable def actionEquiv (_ : IsHermitianAction L B F β) (a : R) [NeZero a] :
    V ≃L[ℂ] V :=
  (LinearEquiv.ofInjectiveEndo (F a : V →ₗ[ℂ] V) (action_injective a)).toContinuousLinearEquiv

/-- Composing the scalar averaged pull-backs for `(c, star c)` and `(star c, c)` gives
`conj m * μ = 1`, where `μ` and `ν = #(c⁻¹ L / L) * conj m` are the two scalars. -/
private lemma conj_mean_mul_eq_one (hd_dual : ∀ a ∈ B.dualLattice, F (star c) a - a ∈ L)
    (hc : IsCoprime c (star c)) {μ ν m : ℂ}
    (hμ : ∀ t ∈ h.toTauCeti.appellHumbertData.thetaSpace,
      h.toTauCeti.averagedPullback c (h.actionEquiv (star c)) t = μ • t)
    (hν : ∀ t ∈ h.toTauCeti.appellHumbertData.thetaSpace,
      h.toTauCeti.averagedPullback (star c) (h.actionEquiv c) t = ν • t)
    (hν_eq : (Nat.card (h.comapQuot c) : ℂ) * starRingEnd ℂ m = ν) :
    starRingEnd ℂ m * μ = 1 := by
  set h' := h.toTauCeti
  let _ := @Fintype.ofFinite _ (h'.finite_quotient (action_injective c))
  let _ := @Fintype.ofFinite _ (h'.finite_quotient (action_injective (star c)))
  let _ : Fintype (h.comapQuot (star (star c))) := (star_star c).symm ▸ inferInstance
  obtain ⟨t, ht, ht_ne⟩ := h'.isPositive.exists_mem_thetaSpace_ne_zero
  obtain ⟨x, hx⟩ : ∃ x : V, t x ≠ 0 := Function.ne_iff.mp ht_ne
  -- Evaluate `averagedPullback (star c) (averagedPullback c t)` at `x` as a double sum.
  have hdouble : (h'.averagedPullback (star c) (h.actionEquiv c)
      (h'.averagedPullback c (h.actionEquiv (star c)) t)) x = ν * (μ * t x) := by
    rw [hμ t ht]
    exact congrFun (hν _ (Submodule.smul_mem _ μ ht)) x
  have hinner :
      (∑ z : h.comapQuot (star c), h'.appellHumbertData.normalizedTranslate (F β)
          (F (star c) z.out) (t ∘ F c ∘ (h.actionEquiv (star c)).symm)) ∘
          F (star c) ∘ (h.actionEquiv c).symm =
        ∑ z : h.comapQuot (star c),
          h'.appellHumbertData.normalizedTranslate (F β) (F c z.out) t := funext fun y ↦ by
    have hy : F c ((h.actionEquiv (star c)).symm (F (star c) ((h.actionEquiv c).symm y))) = y :=
      ((h.actionEquiv (star c)).symm_apply_apply _).symm ▸ (h.actionEquiv c).apply_symm_apply y
    simp only [Function.comp_apply, Finset.sum_apply,
      h'.normalizedTranslate_map_star_comp_symm (e := h.actionEquiv (star c)) (fun _ ↦ rfl), hy]
  have hcast : ∀ {a : R} (_ : a = c) [Fintype (h.comapQuot a)] (g : V → ℂ),
      (∑ k : h.comapQuot a, g (F a k.out)) = ∑ k : h.comapQuot c, g (F c k.out) := by
    rintro _ rfl _ _; convert rfl
  rw [h'.averagedPullback_apply, h'.averagedPullback_apply, hinner, Finset.sum_apply] at hdouble
  rw [hcast (star_star c) (fun v ↦ h'.appellHumbertData.normalizedTranslate (F β) v _ x)] at hdouble
  simp only [map_sum, Finset.sum_apply] at hdouble
  -- Only `z = 0` survives the sum over `k`, by coprimality of `c` and `star c`.
  rw [Finset.sum_comm, Fintype.sum_eq_single 0 fun z hz ↦
    h'.sum_normalizedTranslate_eq_zero
      (fun l _ ↦ ⟨(h.actionEquiv c).symm l, (h.actionEquiv c).apply_symm_apply l⟩)
      (h.dualSubmodule_toTauCeti.symm ▸ hd_dual) hc ht hz x] at hdouble
  have hz0 : ((0 : h.comapQuot (star c)).out : V) ∈ L :=
    (Submodule.Quotient.mk_eq_zero (L.submoduleOf _)).mp (Submodule.Quotient.mk_out _)
  have hfix {u : V} (hu : u ∈ L) :
      h'.appellHumbertData.normalizedTranslate (F β) u t = t :=
    (h'.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨u, hu⟩
  rw [hfix (h.map_mem c _ hz0), Finset.sum_congr rfl fun (k : h.comapQuot c) _ ↦
      congrFun (hfix (u := F c k.out) k.out.property) x,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← hν_eq]
    at hdouble
  exact mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hx)
    (by linear_combination -hdouble)

/-- The theta identity for `h.toTauCeti.averagedPullback`: when `c` is distinct from and coprime to
`star c` and both act trivially on `B.dualLattice` modulo `L`, the averaged pull-back along `c`
acts on `h.toTauCeti.appellHumbertData.thetaSpace` as a scalar `μ` with
`μ ^ 8 = (F (star c)).det ^ 8`. -/
private lemma exists_averagedPullback_pow_eight
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L)
    (hd_dual : ∀ a ∈ B.dualLattice, F (star c) a - a ∈ L)
    (hc_ne : c ≠ star c) (hc : IsCoprime c (star c)) :
    ∃ μ : ℂ, μ ^ 8 = (F (star c)).det ^ 8 ∧
      ∀ t ∈ h.toTauCeti.appellHumbertData.thetaSpace,
        h.toTauCeti.averagedPullback c (h.actionEquiv (star c)) t = μ • t := by
  have h_sub_ne : NeZero (c - star c) := ⟨sub_ne_zero.mpr hc_ne⟩
  set h' := h.toTauCeti
  have hc_dual' := h.dualSubmodule_toTauCeti.symm ▸ hc_dual
  have hd_dual' := h.dualSubmodule_toTauCeti.symm ▸ hd_dual
  -- By Schur's lemma, both averaged pull-backs act as scalars `μ` and `ν`.
  obtain ⟨μ, hμ⟩ := h'.exists_averagedPullback_eq_smul (e := h.actionEquiv (star c))
    (fun _ ↦ rfl) hc_dual' hd_dual'
  obtain ⟨ν, hν⟩ := h'.exists_averagedPullback_eq_smul (c := star c) (e := h.actionEquiv c)
    (fun _ ↦ by rw [star_star]; rfl) hd_dual' (fun a ha ↦ by rw [star_star]; exact hc_dual' a ha)
  refine ⟨μ, ?_, hμ⟩
  -- Express `μ` and `ν` via the Poincaré-kernel mean over the compact torus `V ⧸ L`.
  borelize V
  have _ : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
  let ν_haar : Measure (V ⧸ L.toAddSubgroup) := Measure.addHaarMeasure ⊤
  have _ : IsProbabilityMeasure ν_haar := ⟨Measure.addHaarMeasure_self⟩
  let Φ (q : V ⧸ L.toAddSubgroup) : ℂ := h'.poincareKernel (F (star c) q.out) (F c q.out)
  have hΦ (x : V) : Φ x = h'.poincareKernel (F (star c) x) (F c x) := by
    have hadd := h'.poincareKernel_map_add c x
      (QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq' (x : V ⧸ L.toAddSubgroup)))
    rwa [add_sub_cancel] at hadd
  set m : ℂ := ∫ q, Φ q ∂ν_haar
  set δ : ℂ := (F (star c)).det
  have hμ_mean := h'.natCard_mul_integral_poincareKernel_map_eq (e := h.actionEquiv (star c))
    (fun _ ↦ rfl) ν_haar hΦ hμ
  have hν_mean := h'.natCard_mul_integral_poincareKernel_map_eq (c := star c) (e := h.actionEquiv c)
    (fun _ ↦ by rw [star_star]; rfl) ν_haar (Φ := fun q ↦ starRingEnd ℂ (Φ q))
    (fun x ↦ by rw [star_star, hΦ, h.poincareKernel_eq_conj_star]) hν
  rw [integral_conj, star_star] at hν_mean
  have μ_eq : μ = δ * starRingEnd ℂ δ * m := by
    have hC := congrArg ((↑) : ℝ → ℂ) (ZLattice.natCard_quotient_comap_eq_normSq_det L
      (f := (F (star c) : V →ₗ[ℂ] V)) (fun l hl ↦ h.map_mem (star c) l hl))
    rw [Complex.ofReal_natCast, ← Complex.mul_conj] at hC
    rw [← hμ_mean, hC]
  have conj_m_mul_μ := h.conj_mean_mul_eq_one hd_dual hc hμ hν hν_mean
  -- `μ = δ * a` with `a = m * conj δ`; `a * conj a = 1` and `a ^ 4` is real, so `a ^ 8 = 1`
  have conj_pow_four_eq := h'.isSelfAdjoint_integral_poincareKernel_mul_conj_det_pow_four c
    (action_injective (c - star c)) ν_haar hΦ
  rw [isSelfAdjoint_iff, RCLike.star_def, map_pow, map_mul, Complex.conj_conj, mul_pow]
    at conj_pow_four_eq
  have a_mul_conj : m * starRingEnd ℂ δ * starRingEnd ℂ (m * starRingEnd ℂ δ) = 1 := by
    rw [← conj_m_mul_μ, μ_eq, map_mul, Complex.conj_conj]
    ring
  calc μ ^ 8
    _ = δ ^ 8 * ((m * starRingEnd ℂ δ) ^ 4 * (starRingEnd ℂ m ^ 4 * δ ^ 4)) := by
      rw [conj_pow_four_eq, μ_eq]
      ring
    _ = δ ^ 8 * (m * starRingEnd ℂ δ * starRingEnd ℂ (m * starRingEnd ℂ δ)) ^ 4 := by
      rw [map_mul, Complex.conj_conj]
      ring
    _ = δ ^ 8 := by rw [a_mul_conj, one_pow, mul_one]

/-- The constant `1` on the kernel of `c`. Let `c ≠ 0` and `d = star c` be distinct and coprime and
act as the identity on the dual lattice of `B` modulo `L`; let `p` be a prime with `v p < 1`, let
`det d` have valuation `1`, and let `B - A` have a positive Riemann form. Then every torsion point
`w` with `c w ∈ L` and `p ^ n w ∈ L` has the constant `1` in degree `A`, meaning
`(sup φ) ^ 2 ≤ ⨆ x, φ x * φ (x + w)` (`x` over torsion points) for the size function `φ`, taken with
`v`, of every twisted theta function of degree `A`. -/
lemma hasShiftBound_one_of_ker {A : LatticeForm L} {w : torsionPoints L} (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L)
    (hc_ne_d : c ≠ d) {p n : ℕ} (hp : p.Prime) (hv : v p < 1) (h_det : v (F d).det = 1)
    (h_pos : IsPosRiemann (B + -A)) (hw : F c w ∈ L) (hc : IsCoprime c d)
    (hpw : p ^ n • (w : V) ∈ L) :
    A.HasShiftBound v w 1 := by
  subst hd
  -- The averaged pull-back scalar satisfies `μ ^ 8 = (det (F (star c))) ^ 8`, so `v μ = 1`.
  obtain ⟨μ, hμ_pow, hμ⟩ := h.exists_averagedPullback_pow_eight hc_dual hd_dual hc_ne_d hc
  have hvμ : v μ = 1 := (pow_eq_one_iff_of_nonneg zero_le (by decide : 8 ≠ 0)).mp <| by
    rw [← map_pow, hμ_pow, map_pow, h_det, one_pow]
  have h_pos' : (B - A).HasPositiveRiemannForm :=
    ContinuousLinearMap.hasPositiveRiemannForm_iff.mpr fun u hu ↦ by
      rw [ContinuousLinearMap.riemannForm_apply, sub_eq_add_neg]
      exact h_pos.riemannForm_pos u hu
  have h_tau := h.toTauCeti.hasShiftBound_one_of_averagedPullback_eq_smul
    (e := h.actionEquiv (star c)) (fun _ ↦ rfl) hμ hvμ hc hp hv h_pos' hw hpw
  exact fun φ hφ ↦ TauCeti.AppellHumbertData.hasShiftBound_iff.mp h_tau φ
    (mem_thetaSizes_of_mem_sizes hφ) (bddAbove_of_mem_sizes hφ)

variable {w : torsionPoints L}

/-! ### The contraction argument -/

omit [IsFullRankLattice L] in
/-- The pull-back `c^* B` of `B` along the action of `c ≠ 0` (the form `B.pullForm (F c)`) is again
a hermitian form for the action of `R`, with the same `β`. -/
private lemma isHermitianAction_pullForm : IsHermitianAction L (B.pullForm (F c)) F β := by
  refine ⟨h.map_mem, fun x y ↦ ?_, fun x hx ↦ ?_, fun a x y ↦ ?_, fun l hl m hm ↦ ?_,
    h.star_eq_one_sub⟩
  · simpa [pullForm_apply_apply] using h.conj_symm (F c x) (F c y)
  · simpa [pullForm_apply_apply] using
      h.pos (F c x) fun h0 ↦ hx (action_injective c (h0.trans (map_zero (F c)).symm))
  · simp only [pullForm_apply_apply]
    rw [action_comm, h.adjoint, action_comm]
  · simpa [riemannForm_def, pullForm_apply_apply] using
      h.riemannForm_integral _ (h.map_mem c l hl) _ (h.map_mem c m hm)

set_option synthInstance.maxHeartbeats 40000 in
/-- Descent along `c ≠ 0`. Say that a torsion point `x` has the constant `C` in degree `A` (a form
on `V`) when `A.HasShiftBound v x C` holds: for the size function `φ` (taken with `v`) of every
twisted theta function of degree `A`, `(sup φ)² ≤ C · sup_y φ(y) φ(y + x)`, with `y` running over
the torsion points. Suppose the torsion points `y` with `c y ∈ L` have the constant `1` in every
degree, and `c^* B - A` has a positive Riemann form, where `c^* B` is the pull-back
`B.pullForm (F c)`; then for a torsion point `w`, if `c w` (that is `h.torsionAction c w`) has the
constant `D` in degree `B`, `w` has the constant `D / v (#(c⁻¹ L / L)) ^ 2` in degree `A`. -/
lemma hasShiftBound_of_torsionAction
    (h_ker : ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1)
    (h_pos : IsPosRiemann (B.pullForm (F c) + -A)) {D : ℝ≥0}
    (h_cw : B.HasShiftBound v (h.torsionAction c w) D) :
    A.HasShiftBound v w (D * (v (Nat.card (h.MulKernel c)))⁻¹ ^ 2) := by
  classical
  -- As `c^* B - A` is positive, it is enough to bound the size `φ` of a theta function `t` of
  -- degree `c^* B`. Split `t ∘ c⁻¹` into eigensums `s ξ` for the characters `ξ` of the kernel of
  -- `c`. These are theta functions of degree `B`, so `h_cw` bounds each of them, and `h_ker`
  -- compares their sizes with `φ`.
  have h_pull : IsHermitianAction L (B.pullForm (F c)) F β := isHermitianAction_pullForm h
  refine .of_isPosRiemann_sub h_pull.isAmpleType h_pos fun t ht x ↦ ?_
  have t_diff : Differentiable ℂ t := (mem_thetaSpace_iff_normalizedShift.mp ht).left
  set φ : torsionPoints L → ℝ≥0 := LatticeForm.sizeAt v (B.pullForm (F c)) t with φ_def
  have hφ : φ ∈ LatticeForm.sizes v (B.pullForm (F c)) :=
    .of_mem_thetaSpace h_pull.isAmpleType ht
  have h_transl (a : V) (t : V → ℂ) :
      h.normShift (F c a) (t ∘ (F c).inverse) = h_pull.normShift a t ∘ (F c).inverse := by
    ext
    simp [normalizedShift, riemannForm, action_comm, canonicalMultiplier, thetaShift_apply]
  have h_fixed : ∀ l ∈ L, h.normShift (F c l) (t ∘ (F c).inverse) = t ∘ (F c).inverse := by
    grind [mem_thetaSpace_iff_normalizedShift.mp ht]
  -- The eigensum `s ξ` for a character `ξ` of the kernel of `c` has degree `B` and the multiplier
  -- `χ l = h.multiplier l * ξ (c⁻¹ l)`, of finite order.
  let s (ξ : AddChar (h.MulKernel c) ℂ) : V → ℂ :=
    ∑ k : h.MulKernel c, ξ (-k) • h.normShift (F c k.out) (t ∘ (F c).inverse)
  have hs_mem (ξ : AddChar (h.MulKernel c) ℂ) : B.sizeAt v (s ξ) ∈ B.sizes v := by
    let χ (l : V) : ℂ :=
      h.multiplier l * if hl : l ∈ L then ξ ⟦⟨(F c).inverse l, by simpa [divLattice]⟩⟧ else 1
    have h_ah : IsAppellHumbert B χ := by
      refine ⟨h.isAppellHumbert.re_symm, fun l hl ↦ ?_, fun l hl m hm ↦ ?_⟩
      · simp [χ, hl, h.isAppellHumbert.norm_eq_one l hl]
      · simp [χ, h.isAppellHumbert.semicharacter, field, hl, hm, ← ξ.map_add_eq_mul, mul_assoc,
          add_mem]
        -- the class of a sum is the sum of the classes, by definition of the quotient
        exact Or.inl (Or.inl rfl)
    have h_order : ∀ l ∈ L, χ l ^ (2 * Nat.card (h.MulKernel c)) = 1 := by
      simp +contextual [χ, mul_pow, pow_mul, h.multiplier_sq, ← ξ.map_nsmul_eq_pow]
    have h_ample : IsAmpleType B χ :=
      ⟨h_ah, h.isAmpleType.isPosRiemann, 2 * Nat.card (h.MulKernel c), by simp, h_order⟩
    refine .of_mem_thetaSpace h_ample ⟨?_, fun l hl z ↦ ?_⟩
    · simp only [normShift, normalizedShift, canonicalMultiplier, LinearMap.smul_apply, s]
      fun_prop
    -- translation by `l ∈ L` multiplies `s ξ` by `ξ (c⁻¹ l)`
    let y : divLattice L F c := ⟨(F c).inverse l, by simpa [divLattice]⟩
    have h_eigen_z : h.normShift (F c y) (s ξ) z = ξ y * s ξ z :=
      congrFun (h.normShift_sum_eq_char_smul c h_fixed ξ y rfl) z
    simpa [y, χ, normalizedShift, ← neg_add_rev, exp_neg, field, mul_right_comm _ (ξ _), hl,
      canonicalMultiplier, thetaShift_apply] using h_eigen_z
  -- The size of `s ξ` at `c y` is at most a maximum of the `φ (y + k)`, `k` in the kernel of `c`;
  -- these translations do not raise the norm of `φ · φ (· + w)`.
  set T : torsionPoints L → torsionPoints L := h.torsionAction c
  have hs_le (ξ : AddChar (h.MulKernel c) ℂ) (y : torsionPoints L) :
      B.sizeAt v (s ξ) (T y) * B.sizeAt v (s ξ) (T y + T w) ≤ ⨆ z, φ z * φ (z + w) := by
    simp only [h.sizeAt_eq_normShift, ← map_mul, s, map_sum, univ.sum_apply, sum_mul_sum]
    refine v.map_sum_le fun i _ ↦ v.map_sum_le fun j _ ↦ ?_
    let a : torsionPoints L := ⟨i.out, h.mem_torsionPoints i.out⟩
    let b : torsionPoints L := ⟨j.out, h.mem_torsionPoints j.out⟩
    have h_one : LatticeForm.HasShiftBound v (B.pullForm (F c) + B.pullForm (F c))
        (y + w + b - (y + a) - w) 1 :=
      h_ker _ _ (by simp [a, b, sub_sub, add_right_comm, sub_mem])
    refine (mul_le_iSup_of_hasShiftBound hφ hφ h_one).trans_eq' ?_
    simp [a, b, ← map_add, T, φ_def, h_transl, h_pull.sizeAt_add,
      v.map_eq_one_of_pow_eq_one (orderOf_pos ξ).ne', ← pow_apply ξ]
  have h_card_pos : 0 < v (Nat.card (h.MulKernel c)) := by simp [v.pos_iff]
  -- Take square roots and move the order of the kernel to the left.
  suffices h_main : φ x * v (Nat.card (h.MulKernel c)) ≤ NNReal.sqrt (D * ⨆ z, φ z * φ (z + w)) by
    rwa [← le_sqrt_iff_sq_le, mul_right_comm, sqrt_mul, sqrt_sq, le_mul_inv_iff₀ h_card_pos]
  -- The eigensums add up to the order of the kernel times `t ∘ c⁻¹`.
  calc φ x * v (Nat.card (h.MulKernel c))
    _ = v (∑ ξ, h.normShift (T x) (s ξ) 0) := by
      simp [s, T, φ_def, sum_comm, ← sum_mul, h_transl, mem_thetaSpace_iff_normalizedShift.mp ht,
        AddChar.sum_apply_eq_ite, field, h_pull.sizeAt_eq_normShift, out_mem_iff_eq_zero]
    _ ≤ NNReal.sqrt (D * ⨆ z, φ z * φ (z + w)) := by
      refine v.map_sum_le fun ξ _ ↦ ?_
      -- Each term is bounded by the hypothesis at `c w`; `c` is onto the torsion points.
      grw [← h.sizeAt_eq_normShift, le_sqrt_iff_sq_le, h_cw _ (hs_mem ξ),
        ← (h.torsionAction_surjective c).iSup_comp, ciSup_le' (hs_le ξ)]

/-- Under the hypothesis of `eventually_hasShiftBound`, on the finite-dimensional space `Θ` of
theta functions of type `(2 B, h.multiplier²)`, the evaluation functional at `0` is a finite linear
combination of the evaluation functionals at torsion points `y` for which
`(B + B).HasShiftBound v (y + y - w) 1`. -/
private lemma exists_finsupp_thetaShift_eval_eq_zero {w : torsionPoints L}
    (h_frequently : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ c : R, c ≠ 0 ∧ (∀ x : V, F c (e x) = x) ∧
      ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1) :
    let Θ : Submodule ℂ (V → ℂ) := (2 • B).thetaSpace (h.multiplier ^ 2)
    let ev (x : V) : Θ →ₗ[ℂ] ℂ := proj 0 ∘ₗ ((2 • B).thetaShift x).domRestrict Θ
    ∃ g : {y : torsionPoints L // (B + B).HasShiftBound v (y + y - w) 1} →₀ ℂ,
      (g.sum fun y a ↦ a • ev y) = ev 0 := by
  intro Θ ev
  have h_findim : FiniteDimensional ℂ Θ :=
    (h.isAppellHumbert.nsmul 2).finite_thetaSpace
      (hp := h.isAmpleType.isPosRiemann.nsmul two_ne_zero)
  let Y : Type := {y : torsionPoints L // (B + B).HasShiftBound v (y + y - w) 1}
  have h_ker : ⨅ y : Y, LinearMap.ker (ev y) ≤ LinearMap.ker (ev 0) := by
    intro f hf
    have hf_zero (y : Y) : (f : V → ℂ) y = 0 := by
      simpa [ev, thetaShift_apply] using (Submodule.mem_iInf _).mp hf y
    have hf_diff : Differentiable ℂ (f : V → ℂ) := f.property.1
    -- The midpoints of `w` and the points of the lattices `c⁻¹ L` lie in `Y`, and these lattices
    -- have arbitrarily small mesh.
    have hf_mid : (f : V → ℂ) ∘ midpoint ℝ (w : V) = 0 := by
      refine eq_zero_of_small_mesh (L := L) (hf_diff.continuous.comp (by fun_prop [midpoint]))
        (h_frequently.mono fun e ⟨c, hc_ne, h_inv, h_one⟩ ↦ ⟨F c, h_inv, fun z hz ↦ ?_⟩)
      have hc_inst : NeZero c := ⟨hc_ne⟩
      have h_sum : (w : V) + z ∈ torsionPoints L := add_mem w.property (h.mem_torsionPoints ⟨z, hz⟩)
      have mid_tors : midpoint ℝ (w : V) z ∈ torsionPoints L := by
        apply Submodule.mem_torsionPoints_iff.mpr
        refine (Submodule.mem_torsionPoints_iff.mp h_sum).imp' (fun n ↦ n * 2) fun n hn ↦ ?_
        simpa [two_smul, mul_smul] using hn
      let m : torsionPoints L := ⟨midpoint ℝ (w : V) z, mid_tors⟩
      exact hf_zero ⟨m, h_one _ _ (by simpa [m] using hz)⟩
    simpa [ev] using congrFun hf_mid (-w)
  exact Finsupp.mem_span_range_iff_exists_finsupp.mp (mem_span_of_iInf_ker_le_ker h_ker)

/-- Let `h` be a hermitian action of `R` on `V/L`: `B` is positive definite hermitian with Riemann
form integral on the full lattice `L`, each `F a` preserves `L` with `F (star a)` adjoint to `F a`,
and `star β = 1 - β`. Here `A.HasShiftBound v y C` means that for the size function φ of every
twisted theta function of degree `A`, (sup φ)² ≤ `C` · sup_x φ(x) φ(x + `y`), with x over the
torsion points. Suppose that arbitrarily close to `0` there are continuous linear maps `e` with
`F c (e x) = x` for some `c ≠ 0` in `R`, such that `A.HasShiftBound v y 1` holds for every form `A`
and every torsion point `y` with `F c y ∈ L`; then for every torsion point `w`,
`B.HasShiftBound v w C` holds for all sufficiently large `C`. -/
lemma eventually_hasShiftBound
    (h_frequently : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ c : R, c ≠ 0 ∧ (∀ x : V, F c (e x) = x) ∧
      ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1) :
    ∀ᶠ C : ℝ≥0 in atTop, B.HasShiftBound v w C := by
  -- The evaluation forms `ev y` on the finite-dimensional space `Θ` of theta functions of type
  -- `(2 B, multiplier²)`, taken at the points `y` such that `2 y - w` has the constant `1` in
  -- degree `2 B`, span `ev 0`; the sizes of the coefficients give the constant.
  let Θ : Submodule ℂ (V → ℂ) := (2 • B).thetaSpace (h.multiplier ^ 2)
  let ev (x : V) : Θ →ₗ[ℂ] ℂ := proj 0 ∘ₗ ((2 • B).thetaShift x).domRestrict Θ
  obtain ⟨g, hg⟩ :
      ∃ g : {y : torsionPoints L // (B + B).HasShiftBound v (y + y - w) 1} →₀ ℂ,
        (g.sum fun y a ↦ a • ev y) = ev 0 :=
    h.exists_finsupp_thetaShift_eval_eq_zero (w := w) h_frequently
  filter_upwards [mem_atTop (g.support.sup (v ∘ g))] with C hC φ hφ x
  obtain @⟨χ, f, h_ample, hf⟩ := hφ
  have hφ : B.sizeAt v f ∈ B.sizes v := .of_mem_thetaSpace h_ample hf
  obtain ⟨_, hf_per⟩ : Differentiable ℂ f ∧
      ∀ l ∈ L, ∀ z : V, f (z + l) = χ l * Complex.exp (B l z + B l l / 2) * f z := hf
  -- `y ↦ f (x - y) f (x + y)` lies in `Θ` whatever the multiplier of `f`, and once normalised its
  -- size at `y` is `φ (x - y) φ (x + y)`, where `φ` is the size of `f`.
  have hP_mem : (fun y : V ↦ (-B x x).exp * f (x - y) * f (x + y)) ∈ Θ := by
    refine ⟨by fun_prop, fun l hl z ↦ ?_⟩
    have hf_back :
        f (x - z) = χ l * Complex.exp (B l (x - z - l) + B l l / 2) * f (x - z - l) := by
      rw [← hf_per l hl (x - z - l), sub_add_cancel]
    simp [← add_assoc, ← sub_sub, hf_back, hf_per, hl, exp_add, exp_sub, two_mul, field,
      h.multiplier_sq l hl]
  let P : Θ := ⟨fun y ↦ (-B x x).exp * f (x - y) * f (x + y), hP_mem⟩
  have hP (y : torsionPoints L) : v (ev y P) = B.sizeAt v f (x - y) * B.sizeAt v f (x + y) := by
    simp [LatticeForm.sizeAt, ev, P, ← map_mul, mul_mul_mul_comm _ (f _), ← exp_add, ← mul_assoc,
      thetaShift_apply]
    ring_nf
  calc B.sizeAt v f x ^ 2 = v (ev 0 P) := by simpa [sq] using (hP 0).symm
    _ = v (∑ y ∈ g.support, g y * ev y P) := by simp [← hg, Finsupp.sum]
    _ ≤ C * ⨆ z, B.sizeAt v f z * B.sizeAt v f (z + w) := by
      refine v.map_sum_le fun y hy ↦ ?_
      rw [map_mul, hP]
      exact mul_le_mul' ((le_sup hy).trans hC)
        (mul_le_iSup_of_hasShiftBound hφ hφ (by simpa using y.property))

/-- The shift-bound constant `(v |ker c|)⁻¹ ^ 2` associated with a nonzero element `c`. -/
private noncomputable abbrev mulKernelShiftConst (v : Valuation ℂ ℝ≥0) (c : R) : ℝ≥0 :=
  (v (Nat.card (h.MulKernel c)))⁻¹ ^ 2

set_option synthInstance.maxHeartbeats 40000 in
/-- A single operator `c ≠ 0` with right inverse `e` satisfying `B - e^*(B + B) > 0` and shift bound
`1` on its kernel yields the degree-independent shift bound `h.mulKernelShiftConst v c` at every
torsion point `w` and every form `A`. -/
private lemma hasShiftBound_of_isPosRiemann_sub_two
    (h_frequently : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ c : R, c ≠ 0 ∧ (∀ x : V, F c (e x) = x) ∧
      ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1)
    {e : V →L[ℂ] V} {c : R} [NeZero c] (hce : ∀ x : V, F c (e x) = x)
    (h_ker : ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1)
    (h_pos : IsPosRiemann (B + -pullForm e (B + B)))
    (w : torsionPoints L) (A : LatticeForm L) :
    A.HasShiftBound v w (h.mulKernelShiftConst v c) := by
  obtain ⟨n, hn, hw⟩ := Submodule.mem_torsionPoints_iff.mp w.property
  -- It is enough to treat a degree `a • B` that exceeds `A`.
  obtain ⟨a, ha, h_exceeds⟩ := (h.isAmpleType.eventually_isPosRiemann_smul_sub A).exists
  have h_mul : IsHermitianAction L (a • B) F β := h.nsmul ha
  suffices h_aB : (a • B).HasShiftBound v w (h.mulKernelShiftConst v c) from
    .of_isPosRiemann_sub h_mul.isAmpleType h_exceeds fun f hf ↦
      h_aB _ (.of_mem_thetaSpace h_mul.isAmpleType hf)
  -- Apply `LatticeForm.HasShiftBound.of_doubling` to the group `W` of `y` with `n • y ∈ L`: if
  -- some constant works on `W` and a constant `D` gives `D * C` in twice the degree, then `C`
  -- works on `W`.
  let W : Submodule ℤ (torsionPoints L) := L.comap (n • (torsionPoints L).subtype)
  refine LatticeForm.HasShiftBound.of_doubling (const W (a • B)) Subtype.val ?_ (fun D hD y ↦ ?_)
    ⟨w, hw⟩
  · -- Some constant works on `W`: each point has one by `eventually_hasShiftBound`, and `W` is
    -- finite modulo `L`.
    let consts (y : torsionPoints L) : Set ℝ≥0 := {D | (a • B).HasShiftBound v y D}
    have h_factors : (fun y : torsionPoints L ↦ consts y).FactorsThrough
        fun x : torsionPoints L ↦ L.mkQ x := by
      intro y y' h_eq
      have shift_eq (φ : torsionPoints L → ℝ≥0) (hφ : φ ∈ (a • B).sizes v)
          (z : torsionPoints L) : φ (z + y) = φ (z + y') :=
        factorsThrough_mkQ_of_mem_sizes hφ (by simpa using h_eq)
      exact Set.ext fun _ ↦ forall₂_congr fun φ hφ ↦ by simp only [shift_eq φ hφ]
    have h_fin : (Set.range fun y : W ↦ consts y).Finite :=
      finite_range_nsmul_torsion hn h_factors
    have h_mem : ⋂ y : W, consts y ∈ atTop :=
      (sInter_mem h_fin).mpr
        (Set.forall_mem_range.mpr fun y ↦ h_mul.eventually_hasShiftBound h_frequently)
    exact Set.nonempty_iInter.mp (nonempty_of_mem h_mem)
  · -- `c` keeps `W`, so a constant on `W` descends along `c` to twice the degree.
    have h_pos' : IsPosRiemann ((a • B).pullForm (F c) + -(a • B + a • B)) := by
      refine ⟨fun z ↦ ?_⟩
      simpa [riemannForm, action_injective c (hce _), map_eq_zero_iff, action_injective] using
        (h_pos.nsmul ha).riemannForm_pos (F c z)
    exact h_mul.hasShiftBound_of_torsionAction h_ker h_pos'
      (hD ⟨h.torsionAction c y, by simpa [W] using h.map_mem c _ y.property⟩)

/-- The contraction. Suppose that arbitrarily close to `0` there are linear maps `e` with (a) `e`
right inverse to the action `F c` of some `c ≠ 0` in `R`, and (b) every torsion point `y` with
`c y ∈ L` has the constant `1` in every degree (`A.HasShiftBound v y 1` for every form `A`: for the
size function `φ` of each twisted theta function of degree `A`, `(sup φ)² ≤ sup_x φ(x) φ(x + y)`
over torsion points `x`). Then `HasMultiplicativeNorm v L` holds: for any two forms and twisted
theta functions `f`, `g` of those degrees, the sup norm (with respect to `v`) of `f g` is the
product of the sup norms of `f` and `g`. -/
lemma hasMultiplicativeNorm_of_frequently_hasShiftBound
    (h_frequently : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ c : R, c ≠ 0 ∧ (∀ x : V, F c (e x) = x) ∧
      ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1) :
    HasMultiplicativeNorm v L := by
  -- Fix `c` so large that `c^* B - 2 B` is positive. It is enough to show that no torsion point
  -- distorts sizes: `A.HasShiftBound v w 1` for all `A` and `w`.
  have h_tendsto : Tendsto (fun e : V →L[ℂ] V ↦ pullForm e (B + B)) (nhds 0) (nhds 0) := by
    refine Continuous.tendsto' ?_ 0 0 (by aesop)
    simp only [continuous_clm_apply, pullForm_apply_apply, add_apply]
    fun_prop
  obtain ⟨e, ⟨c, hc_ne, hce, h_ker⟩, h_pos⟩ : ∃ e : V →L[ℂ] V,
      (∃ c : R, c ≠ 0 ∧ (∀ x : V, F c (e x) = x) ∧
        ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1) ∧
      IsPosRiemann (B + -pullForm e (B + B)) :=
    (h_frequently.and_eventually
      (h_tendsto.eventually h.isAmpleType.isPosRiemann.eventually_add_neg)).exists
  have hc_inst : NeZero c := ⟨hc_ne⟩
  let C : ℝ≥0 := h.mulKernelShiftConst v c
  have h_const (w : torsionPoints L) (A : LatticeForm L) : A.HasShiftBound v w C :=
    h.hasShiftBound_of_isPosRiemann_sub_two h_frequently hce h_ker h_pos w A
  -- A constant valid in all degrees improves to `1`, by `LatticeForm.HasShiftBound.of_doubling` for
  -- the family of all degrees.
  have h_one (w : torsionPoints L) (A : LatticeForm L) : A.HasShiftBound v w 1 := by
    exact .of_doubling (fun A ↦ A) (fun _ ↦ w) ⟨C, h_const w⟩
      (fun D hD A ↦ by simpa using hD (A + A)) A
  -- One inequality is general; the other is `mul_le_iSup_of_hasShiftBound` with `w = 0`.
  intro A A' φ ψ hφ hψ
  refine (ciSup_mul_le_ciSup_mul_ciSup (bddAbove_of_mem_sizes hφ)
    (bddAbove_of_mem_sizes hψ)).antisymm (iSup_mul_iSup_le fun x y ↦ ?_)
  simpa using mul_le_iSup_of_hasShiftBound hφ hψ (h_one (y - x - 0) (A + A'))

set_option synthInstance.maxHeartbeats 40000 in
/-- The multiplicative norm from expanding multiplications. Let `R`, a domain of characteristic zero
and finite over ℤ, act on `V / L` with the hermitian data `h`. Let `p` be a prime with `v p < 1`,
and let `n`, prime to `p`, map the dual lattice of `B` into `L`. Suppose every neighbourhood of `0`
holds a right inverse of `F c` for some `c ∈ R` that is not a unit, is prime to `star c`, divides a
power of `p` and has `v (det (F (star c))) = 1`. Then `V / L` has good reduction at `v` in analytic
form. For any degrees and any sizes φ, ψ of twisted theta functions f, g of those degrees, the sup
norm (on torsion points) of φψ, the size of fg, is the product of the sup norms. -/
lemma _root_.New.ThetaTori.hasMultiplicativeNorm_of_expanding [CharZero R] {n p : ℕ} (hn : ¬p ∣ n)
    (h_dual : ∀ a ∈ B.dualLattice, n • a ∈ L) (hp : p.Prime) (hv : v p < 1)
    (h_expand : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ (c : R) (k : ℕ),
      (∀ x : V, F c (e x) = x) ∧
      ¬IsUnit c ∧ IsCoprime c (star c) ∧ c ∣ p ^ k ∧
      v (F (star c)).det = 1) :
    HasMultiplicativeNorm v L := by
  -- By `IsHermitianAction.hasMultiplicativeNorm_of_frequently_hasShiftBound` it is enough to show
  -- `HasShiftBound` with constant `1`, in any degree `A`, for the points `y` killed by `c`. Take
  -- `i ≡ n mod p` with `i • B - A` positive and apply `hasShiftBound_one_of_ker` to `i • B` and a
  -- power of `c`.
  refine h.hasMultiplicativeNorm_of_frequently_hasShiftBound
    (h_expand.mono fun e ⟨c, k, h_inv, h_nonunit, h_cop, h_dvd, h_det⟩ ↦ ?_)
  have hc_ne : c ≠ 0 := fun hc0 ↦ by simp [IsCoprime, hc0] at h_cop
  have hc_inst : NeZero c := ⟨hc_ne⟩
  refine ⟨c, hc_ne, h_inv, fun A y hy ↦ ?_⟩
  obtain ⟨i, hi, hi0, h_pos⟩ : ∃ i : ℕ, i ≡ n [MOD p] ∧ i ≠ 0 ∧ IsPosRiemann (i • B + -A) :=
    ((Nat.frequently_modEq hp.ne_zero n).and_eventually
      (h.isAmpleType.eventually_isPosRiemann_smul_sub A)).exists
  -- `n i` is prime to `p`, hence to `c`; so `c` is a unit of the finite ring `R / n i`, and
  -- `c ^ (j + 1) ≡ 1 mod n i` for some `j`.
  have hpi : ¬p ∣ n * i := hp.not_dvd_mul hn (mt (hi.dvd_iff dvd_rfl).mp hn)
  have h_cop_pow_p : IsCoprime ((p : R) ^ k) ((n * i : ℕ) : R) :=
    (hp.coprime_iff_not_dvd.mpr hpi).cast.pow_left
  have h_cop_ni : IsCoprime c (n * i) := by
    exact_mod_cast h_cop_pow_p.mono h_dvd dvd_rfl
  have h_finite : Finite (R ⧸ span {(n * i : R)}) := finiteQuotientOfFreeOfNeBot _ (by aesop)
  have h_unit : IsUnit (Ideal.Quotient.mk (span {(n * i : R)}) c) :=
    (h_cop_ni.map _).isUnit_of_dvd (by simp)
  obtain ⟨m, hm_pos, h_pow⟩ := h_unit.isOfFinOrder.exists_pow_eq_one
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr hm_pos
  have h_dvd_pow : (n * i : R) ∣ c ^ (j + 1) - 1 := mk_span_eq_iff_dvd_sub.mp h_pow
  have h_cop_pow : IsCoprime (c ^ (j + 1)) (star (c ^ (j + 1))) := by simpa using h_cop.pow
  -- A non-unit prime to its conjugate differs from it.
  have h_ne_star : c ^ (j + 1) ≠ star (c ^ (j + 1)) := by
    intro h_eq
    exact h_nonunit (by simpa using h_cop_pow.isUnit_of_dvd h_eq.dvd)
  -- `c ^ (j + 1) - 1` and its conjugate are multiples of `n i`, which maps the dual lattice of
  -- `i • B` into `L`.
  have h_tor (a : V) (ha : a ∈ (i • B).dualLattice) : n • i • a ∈ L :=
    h_dual _ (mem_dualLattice_nsmul.mp ha)
  have h_dual_of_dvd {u : R} (hu : (n * i : R) ∣ u - 1) :
      ∀ a ∈ (i • B).dualLattice, F u a - a ∈ L := by
    obtain ⟨t, ht⟩ := hu
    intro a ha
    simpa [eq_add_of_sub_eq ht] using h.map_mem t _ (h_tor a ha)
  have h_dvd_star : (n * i : R) ∣ star (c ^ (j + 1)) - 1 := by
    simpa using map_dvd starRingAut h_dvd_pow
  -- `p ^ k` is a multiple of `c`
  have hy_p : p ^ k • (y : V) ∈ L := by
    obtain ⟨r, hr⟩ := h_dvd
    have h_mem : F ((p ^ k : ℕ) : R) y ∈ L := by grind [action_comm, map_mem]
    simpa only [map_natCast, ContinuousLinearMap.natCast_apply] using h_mem
  have h_det_pow : v (LinearMap.det (F (star (c ^ (j + 1))) : V →ₗ[ℂ] V)) = 1 := by simp [h_det]
  exact (h.nsmul hi0).hasShiftBound_one_of_ker rfl
    (h_dual_of_dvd h_dvd_pow) (h_dual_of_dvd h_dvd_star) h_ne_star hp hv
    h_det_pow h_pos (by grind [map_mem]) h_cop_pow hy_p

end New.ThetaTori.IsHermitianAction

/-! ## Good reduction of a theta torus over a good prime -/

section ArcReduction

open NumberField IsLocalRing Valuation LinearMap Ideal IsPrime valuationSubring
  New.ThetaTori.PeriodMap

/-- Given a prime `w` of `𝓞 E` containing `p`, `D.β - b` (coprime to `star D.β - b`), and an
element `t` with `v (Φ v₀ t) = 1`, together with `v (conj (Φ v₀ D.β) - b) = 1`, for every `r > 0`
there exist a nonzero `a : 𝓞 E` and `k : ℕ` such that `star a` is a non-unit coprime to `a`
dividing `p ^ k`, every complex embedding satisfies `‖σ a‖⁻¹ < r`, and `v (σ a) = 1` at `Φ v₀`,
its conjugate, and every `Φ u` (`u ≠ v₀`). -/
private lemma New.ThetaTori.exists_expanding_generator {E : Type} [Field E] [CMBase E] {D : PEL E}
    {v : Valuation ℂ NNReal} {w : FinPlace E} {p : ℕ} {b : ℤ} {t : 𝓞 E}
    (hp_w : (p : 𝓞 E) ∈ w.asIdeal) (hb_w : D.β - b ∈ w.asIdeal)
    (h_coprime : IsCoprime (D.β - b) (star D.β - b))
    (ht_w : t ∈ w.asIdeal) (hvt : v (Φ v₀ t.val) = 1)
    (hvβ : v (starRingEnd ℂ (Φ v₀ D.β.val) - b) = 1) {r : ℝ} (hr_pos : 0 < r) :
    ∃ (a : 𝓞 E) (k : ℕ), a ≠ 0 ∧ ¬IsUnit (star a) ∧ IsCoprime (star a) a ∧
      star a ∣ (p : 𝓞 E) ^ k ∧ (∀ σ : E →+* ℂ, ‖σ a‖⁻¹ < r) ∧
      v (Φ v₀ a.val) = 1 ∧ v (star (Φ v₀) a.val) = 1 ∧
      ∀ u : InfinitePlace E, u ≠ v₀ → v (Φ u a.val) = 1 := by
  obtain ⟨a, ⟨k, ha⟩, ha_unit, ha_large⟩ :
      ∃ a : 𝓞 E, (∃ k : ℕ, w.asIdeal ^ k = span {a}) ∧ ¬IsUnit a ∧ ∀ σ : E →+* ℂ, ‖σ a‖⁻¹ < r :=
    exists_pow_eq_span_inv_lt w.one_lt_q hr_pos
  have ha_ne : a ≠ 0 := by
    intro ha_zero
    exact pow_ne_zero k w.ne_bot (by simpa [ha_zero] using ha)
  have dvd_pow {y : 𝓞 E} (hy : y ∈ w.asIdeal) : a ∣ y ^ k := by
    simpa [ha, mem_span_singleton] using pow_mem_pow hy k
  -- If `w` contains a unit at `σ`, then `a` divides a unit among `v`-integers, so it is a unit.
  have unit_at (σ : E →+* ℂ) {y : 𝓞 E} (hy : y ∈ w.asIdeal) (hvy : v (σ y) = 1) : v (σ a) = 1 := by
    obtain ⟨c, hc⟩ := dvd_pow hy
    have v_le (z : 𝓞 E) : v (σ z) ≤ 1 :=
      (integers (v.comap σ)).mem_of_integral (RingOfIntegers.isIntegral_coe z).tower_top
    have h_prod : 1 ≤ v (σ a) * v (σ c) := by
      simpa [hvy] using (congrArg (fun z : 𝓞 E ↦ v (σ z)) hc).le
    exact eq_one_of_one_le_mul_left (v_le a) (v_le c) h_prod
  have h_star_nonunit : ¬IsUnit (star a) := by simpa using ha_unit
  have h_star_dvd : star a ∣ (p : 𝓞 E) ^ k := by simpa using map_dvd starRingAut (dvd_pow hp_w)
  -- `a` divides a power of `β - b`, and `star a` a power of its conjugate.
  have h_star : star a ∣ (star D.β - b) ^ k := by simpa using map_dvd starRingAut (dvd_pow hb_w)
  have h_cop : IsCoprime (star a) a := (h_coprime.pow.mono (dvd_pow hb_w) h_star).symm
  refine ⟨a, k, ha_ne, h_star_nonunit, h_cop, h_star_dvd, ha_large, unit_at _ ht_w hvt,
    unit_at _ hb_w (by simpa), fun u hu ↦ unit_at _ hb_w (by simpa [D.emb_beta_eq_of_ne u hu])⟩

set_option synthInstance.maxHeartbeats 40000 in
/-- The average `(x.automorphyForm + i^* x.automorphyForm) / 2` of the form of the theta torus `x`
over multiplication by `i` has the same Riemann form as `x.automorphyForm`. -/
private lemma New.ThetaTori.ThetaTorus.riemannForm_smul_add_pullForm {E : Type} [Field E]
    [CMBase E] {V : Type} [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V) :
    riemannForm ((2⁻¹ : ℂ) • (x.automorphyForm + x.automorphyForm.pullForm (Complex.I • 1))) =
      x.automorphyForm.riemannForm := by
  ext
  simp [riemannForm, re_symm]
  ring

set_option synthInstance.maxHeartbeats 40000 in
/-- The average `(x.automorphyForm + i^* x.automorphyForm) / 2` of the form of the theta torus `x`
over multiplication by `i` is a hermitian form for the action `x.intAction` of `𝓞 E`, with
`β = D.β`. -/
private lemma New.ThetaTori.ThetaTorus.isHermitianAction_smul_add_pullForm {E : Type} [Field E]
    [CMBase E] {V : Type} [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V) :
    IsHermitianAction x.periodLattice ((2⁻¹ : ℂ) •
      (x.automorphyForm + x.automorphyForm.pullForm (Complex.I • 1)))
      x.intAction D.β where
  map_mem := x.intAction_mem_periodLattice
  conj_symm y z := by
    simpa [Complex.ext_iff, re_symm, add_comm] using x.re_symm (Complex.I • y) (Complex.I • z)
  pos y hy := by simpa [riemannForm, field] using x.isPosRiemann.riemannForm_pos y hy
  adjoint := by simp [← adjoint]
  riemannForm_integral := by
    rw [x.riemannForm_smul_add_pullForm]
    exact x.isAppellHumbert_periodLattice.le_dualLattice
  star_eq_one_sub := D.star_beta

/-- Let `ρ` map `𝓞 E` into the valuation ring of `v`, agreeing with `Φ v₀`, and let the prime of
`𝓞 E` below the maximal ideal of the valuation ring be good for `D`. Then the theta torus `x` has
good reduction for `v` (`New.ThetaTori.HasGoodReduction` for `x.automorphyForm`, `x.multiplier` and
`D.paddedNorm`), and the order of `D.dualTorsion` has valuation `1`. -/
lemma New.ThetaTori.ThetaTorus.hasGoodReduction_and_val_card_eq_one {E : Type} [Field E] [CMBase E]
    {V : Type} [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V) {v : Valuation ℂ NNReal}
    {ρ : 𝓞 E →+* v.valuationSubring} (hρ : ∀ c : 𝓞 E, ρ c = Φ v₀ c.val)
    (hw : D.IsGoodAt (Ideal.comap ρ (maximalIdeal v.valuationSubring))) :
    HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm ∧ v (Nat.card D.dualTorsion) =
      1 := by
  -- Apply `hasMultiplicativeNorm_of_expanding` with `c = star a`, where `a` generates a high power
  -- of the second prime `w` that contains `p` and `β - b`, and is large at all complex embeddings.
  obtain ⟨⟨hr, hT⟩, p, b, hp, hp_mem, hb_mem, h_coprime, -, h_second⟩ := hw
  obtain ⟨w, hw_ne, hp_w, hb_w⟩ := h_second
  have v_eq_one {y : 𝓞 E} (hy : y ∉ comap ρ (maximalIdeal v.valuationSubring)) :
      v (Φ v₀ y.val) = 1 := by
    rw [← hρ]
    exact (integers v).one_of_isUnit (of_not_not hy)
  have hvT : v (Nat.card D.dualTorsion) = 1 := by simpa using v_eq_one hT
  have hvr : v D.paddedNorm = 1 := by simpa using v_eq_one hr
  have hvp : v p < 1 := by simpa [v.mem_maximalIdeal_iff] using hp_mem
  have hvβ : v (starRingEnd ℂ (Φ v₀ D.β.val) - b) = 1 := by
    simpa using v_eq_one (notMem_of_isCoprime_of_mem h_coprime hb_mem)
  -- As `w` is maximal and differs from the prime of `ρ`, some `t ∈ w` is a unit at `Φ v₀`.
  obtain ⟨t, ht_w, ht_not⟩ : ∃ t ∈ w.asIdeal, t ∉ comap ρ (maximalIdeal v.valuationSubring) :=
    Set.not_subset.mp fun h_le ↦ hw_ne (w.isMaximal.eq_of_le ne_top' h_le)
  -- The dual lattice lies over `D.dualTorsion`, so multiplying by `Nat.card D.dualTorsion` carries
  -- it into `x.periodLattice`.
  have h_tor : ∀ a ∈ x.automorphyForm.dualLattice, Nat.card D.dualTorsion • a ∈ x.periodLattice :=
    fun a ha ↦
    x.card_nsmul_mem_periodLattice (x.dualLattice_periodLattice.le ha)
  suffices h_norm : HasMultiplicativeNorm v x.periodLattice from
    ⟨{ x.hasGoodReduction_one with
       dual_torsion := ⟨Nat.card D.dualTorsion, hvT, h_tor⟩
       val_eq_one := hvr
       hasMultiplicativeNorm := h_norm }, hvT⟩
  -- Averaging `x.automorphyForm` over multiplication by `i` gives a hermitian form with the same
  -- Riemann form.
  let H : LatticeForm x.periodLattice := (2⁻¹ : ℂ) •
    (x.automorphyForm + x.automorphyForm.pullForm (Complex.I • 1))
  have hp_ndvd : ¬p ∣ Nat.card D.dualTorsion := fun h_dvd ↦ hT (mem_of_dvd _ h_dvd.natCast hp_mem)
  have h_dual_H : ∀ a ∈ H.dualLattice, Nat.card D.dualTorsion • a ∈ x.periodLattice := fun a ha ↦
    h_tor a (by
      simpa only [RealComplexForm.dualLattice, H, x.riemannForm_smul_add_pullForm] using ha)
  have h_herm : IsHermitianAction x.periodLattice H x.intAction D.β :=
    x.isHermitianAction_smul_add_pullForm
  refine hasMultiplicativeNorm_of_expanding h_herm hp_ndvd h_dual_H hp hvp ?_
  -- The inverse of `x.intAction c` is `complexMul` of a small vector, and `complexMul` is
  -- continuous at `0`.
  have h_cont : Continuous x.isPeriodMap.complexMul := by
    simp only [continuous_clm_apply, Variety.IsPeriodMap.complexMul_apply_apply]
    fun_prop
  refine (h_cont.tendsto' 0 _ (map_zero _)).frequently
    (Metric.nhds_basis_ball.frequently_iff.mpr fun r hr_pos ↦ ?_)
  obtain ⟨a, k, ha_ne, h_star_nonunit, h_cop, h_star_dvd, ha_large,
      (h_v₀ : v (Φ v₀ a.val) = 1), (h_conj : v (star (Φ v₀) a.val) = 1),
      (h_other : ∀ u : InfinitePlace E, u ≠ v₀ → v (Φ u a.val) = 1)⟩ :=
    New.ThetaTori.exists_expanding_generator hp_w hb_w h_coprime ht_w (v_eq_one ht_not) hvβ hr_pos
  refine ⟨fun u ↦ (Φ u (star a))⁻¹, by simp [pi_norm_lt_iff, hr_pos, ha_large], star a, k, ?_,
    h_star_nonunit, by simpa using h_cop, h_star_dvd, ?_⟩
  · simp [intAction, ← x.realEquiv.eq_symm_apply, funext_iff, ha_ne]
  · -- In the standard form of the action the determinant is a product of powers of `Φ v₀ a` (a unit
    -- by `t`), its conjugate and `Φ u a`, `u ≠ v₀` (units by `β - b`, using `D.emb_beta_eq_of_ne`).
    obtain ⟨ε, hε⟩ := x.exists_std_equiv
    simpa [← det_conj _ ε, det_prodMap, piMap, det_pi, hε, h_v₀,
      Subtype.forall'.mp h_other] using Or.inl h_conj

end ArcReduction
