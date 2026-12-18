module

import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Ideles.ThetaSum
import TauCeti.Topology.Algebra.ContinuousMulEquiv
public import Lib.Adelic.Adeles.IdeleModulus

/-!
# Idelic theta sums over principal ideles as Riemann sums

This file provides the lattice-sum estimate behind the continuation of Hecke `L`-functions to
`s = 1`. Ideles are pairs of a unit of the Minkowski space `mixedSpace K` and a finite idele. The
file defines the principal ideles, the module of an idele, an adelic tent and its theta sum over
the principal ideles. It identifies this product model with `NumberField.IdeleGroup (𝓞 K) K` and
deduces from Tau Ceti that `thetaSum d (r / 3) b` depends, up to an error, only on the module of
`b`.

## Main definitions and results

* `New.ZetaIntegral.principalIdeles`: the image of `Kˣ` in the idele group;
  `New.ZetaIntegral.ideleModule` is the module of an idele.
* `New.ZetaIntegral.adelicTent r d`: a tent of height and radius `r` at `1` times the indicator of
  `d * (x - 1) ∈ Ô`.
* `New.ZetaIntegral.thetaSum d r b`: the sum of the tent over the coset of `b` modulo the
  principal ideles. `New.ZetaIntegral.exists_abs_sub_thetaSum_le`: `thetaSum d (r / 3) b`
  depends only on the module `l` of `b`, up to an error: for each `l > 0` some `i` has
  `|i - thetaSum d (r / 3) b| ≤ C * l ^ δ * |thetaSum d r b|` for all `b` of module `l`.

Notions from other files:
* `New.finIdeleAbs`: The module |x| of a finite idele x: the adelic absolute value of the idele with
  finite part x and component 1 at infinity.
* `New.Ô`: The subring Ô of finite adeles of K that are integral at every finite place.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne` for sources.
-/

@[expose] public section

noncomputable section

section IdelicThetaSum

open NumberField mixedEmbedding Algebra ContinuousLinearMap Units Continuous

namespace New.ZetaIntegral

/-! ### The principal ideles, the module and the test function -/

/-- The subgroup of principal ideles: the image of K^× in the idele group. -/
def principalIdeles (K : Type*) [Field K] [NumberField K] : Subgroup ((mixedSpace K)ˣ × (𝔸f K)ˣ) :=
  ((Units.map (mixedEmbedding K).toMonoidHom).prod principalIdele).range

variable {K : Type*} [Field K] [NumberField K]
  (r : ℝ) (d : (𝔸f K)ˣ) (a : (mixedSpace K)ˣ × (𝔸f K)ˣ)

/-- The module of an idele, a homomorphism to ℝ: the absolute value of the norm to ℝ of its
infinite part times the module `New.finIdeleAbs` of its finite part. -/
def ideleModule : (mixedSpace K)ˣ × (𝔸f K)ˣ →* ℝ :=
  (normHom.toMonoidHom.comp ((Algebra.norm ℝ).comp (coeHom (mixedSpace K)))).coprod
    (finIdeleAbs (E := K))

open scoped Classical in
/-- The function on adeles x = (x_∞, x_f) equal to the tent max(r − dist(x_∞, 1), 0) if x_f lies
in 1 + d⁻¹Ô, and 0 otherwise. -/
@[simp]
def adelicTent (x : mixedSpace K × 𝔸f K) : ℝ :=
  if d.val * (x.snd - 1) ∈ Ô K then max (r - dist x.fst 1) 0 else 0

deriving instance PolishSpace for mixedSpace K

/-! ### Continuity, product formula and supports -/

/-- The idele norm module `ideleModule a` is strictly positive for any idele `a`. -/
@[simp]
lemma ideleModule_pos : 0 < ideleModule a := mul_pos (a.fst.map (norm ℝ)).norm_pos ideleAbs_pos

/-- The module of an idele is continuous. -/
@[fun_prop]
lemma continuous_ideleModule : Continuous (ideleModule (K := K)) := by
  classical
  have h_inf : Continuous fun x : (mixedSpace K)ˣ ↦ |norm ℝ x.val| :=
    (continuous_det.comp ((mul ℝ (mixedSpace K)).continuous.comp continuous_val)).abs
  have h_fin : Continuous (finIdeleAbs (E := K)) :=
    continuous_ideleAbs.comp (units_map _ (prodMk_right _))
  exact h_inf.fst'.mul h_fin.snd'

/-- The product formula: a principal idele has module one. -/
@[simp]
lemma ideleModule_principal_eq_one : ∀ γ : principalIdeles K, ideleModule γ.val = 1 := by
  -- The infinite part of the module of `x` is `|norm ℚ x|` (`abs_algebraNorm`, `norm_eq_norm`)
  -- and the finite part is `|norm ℚ x|⁻¹` (`finIdeleAbs_principalIdele`).
  simp [principalIdeles, ideleModule, abs_algebraNorm, norm_eq_norm, finIdeleAbs_principalIdele,
    -TauCeti.Algebra.norm_prod, field]

open scoped Classical in
/-- The adelic tent is nonzero exactly on the open ball of radius `r` at infinity
and the coset `1 + d⁻¹ Ô` at the finite places. -/
lemma adelicTent_ne_zero_iff {x : mixedSpace K × 𝔸f K} :
    adelicTent r d x ≠ 0 ↔ dist x.fst 1 < r ∧ d.val * (x.snd - 1) ∈ Ô K := by
  by_cases h : d.val * (x.snd - 1) ∈ Ô K <;> simp [adelicTent, h]

/-- The theta sum of radius `ρ` at an idele `b`: the sum of the tent `adelicTent ρ d` over the coset
of `b` modulo the principal ideles. -/
def thetaSum (ρ : ℝ) (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) : ℝ :=
  ∑' γ : principalIdeles K, adelicTent ρ d ((γ.val * b).map val val)

/-! ### Comparison with `NumberField.IdeleGroup` and Riemann-sum estimate -/

variable (K) in
/-- Topological group isomorphism identifying `IdeleGroup (𝓞 K) K` with `(mixedSpace K)ˣ × (𝔸f K)ˣ`
by reading the infinite component in the Minkowski mixed space. -/
private def ideleEquiv : IdeleGroup (𝓞 K) K ≃ₜ* (mixedSpace K)ˣ × (𝔸f K)ˣ :=
  (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) (𝔸f K)).trans <|
    (Units.mapContinuousMulEquiv (InfiniteAdeleRing.continuousMulEquivMixedSpace K)).prodCongr
      (ContinuousMulEquiv.refl (𝔸f K)ˣ)

private lemma ideleEquiv_fst_val (x : IdeleGroup (𝓞 K) K) :
    ((ideleEquiv K x).fst : mixedSpace K) =
      InfiniteAdeleRing.ringEquiv_mixedSpace K (x : AdeleRing (𝓞 K) K).1 := by
  rw [ideleEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.prodCongr_apply]
  exact InfiniteAdeleRing.continuousMulEquivMixedSpace_apply K (x : AdeleRing (𝓞 K) K).1

private lemma ideleEquiv_snd_val (x : IdeleGroup (𝓞 K) K) :
    ((ideleEquiv K x).snd : 𝔸f K) = (x : AdeleRing (𝓞 K) K).2 := by
  simp only [ideleEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.prodCongr_apply,
    ContinuousMulEquiv.refl_apply]
  rfl

/-- `ideleEquiv K` sends the diagonal image of `Kˣ` in `IdeleGroup (𝓞 K) K` to the generator of
`principalIdeles K`. -/
private lemma ideleEquiv_unitEmbedding (u : Kˣ) :
    ideleEquiv K (IdeleGroup.unitEmbedding (𝓞 K) K u) =
      ((Units.map (mixedEmbedding K).toMonoidHom).prod principalIdele) u := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · rw [ideleEquiv_fst_val, IdeleGroup.val_unitEmbedding_apply, AdeleRing.algebraMap_fst_def,
      ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    rfl
  · rw [ideleEquiv_snd_val]
    rfl

/-- Under `ideleEquiv K`, `ideleModule` agrees with Tau Ceti's `ideleNorm`. -/
private lemma ideleModule_ideleEquiv (x : IdeleGroup (𝓞 K) K) :
    ideleModule (ideleEquiv K x) = ((TauCeti.GlobalNumberFields.ideleNorm x : NNReal) : ℝ) := by
  -- Both equal `mixedEmbedding.norm` on the infinite part times the product of finite norms.
  rw [TauCeti.GlobalNumberFields.coe_ideleNorm_eq_mixedEmbedding_norm_mul]
  change |Algebra.norm ℝ ((ideleEquiv K x).fst : mixedSpace K)| *
      finIdeleAbs (ideleEquiv K x).snd = _
  rw [ideleEquiv_fst_val, abs_algebraNorm, finIdeleAbs_apply]
  congr 1
  exact finprod_congr fun v ↦ by
    rw [ideleEquiv_snd_val, IsDedekindDomain.HeightOneSpectrum.coe_ideleFiniteCoord]

open scoped Classical in
/-- Under `ideleEquiv K`, `adelicTent` agrees with Tau Ceti's `adelicTent`. -/
private lemma adelicTent_ideleEquiv (ρ : ℝ) (x : IdeleGroup (𝓞 K) K) :
    adelicTent ρ d ((ideleEquiv K x).map val val) =
      TauCeti.GlobalNumberFields.adelicTent d ρ x := by
  by_cases h : d.val * ((x : AdeleRing (𝓞 K) K).2 - 1) ∈ Ô K
  · simp only [adelicTent, Prod.map_fst, Prod.map_snd, ideleEquiv_fst_val, ideleEquiv_snd_val,
      h, ↓reduceIte]
    exact (TauCeti.GlobalNumberFields.adelicTent_of_mem h).symm
  · simp only [adelicTent, Prod.map_snd, ideleEquiv_snd_val, h, ↓reduceIte]
    exact (TauCeti.GlobalNumberFields.adelicTent_of_notMem h).symm

/-- Reindex `Kˣ` onto `principalIdeles K` via `ideleEquiv K` and `IdeleGroup.unitEmbedding`. -/
private def unitsEquivPrincipalIdeles : Kˣ ≃ principalIdeles K :=
  (Equiv.ofInjective (fun u : Kˣ ↦ ideleEquiv K (IdeleGroup.unitEmbedding (𝓞 K) K u))
    ((ideleEquiv K).injective.comp (IdeleGroup.unitEmbedding_injective (𝓞 K) K))).trans <|
    Equiv.subtypeEquivRight fun b ↦ by
      simp only [Set.mem_range, ideleEquiv_unitEmbedding]
      rfl

/-- Under `ideleEquiv K`, `thetaSum` agrees with Tau Ceti's `thetaSum`. -/
private lemma thetaSum_ideleEquiv (ρ : ℝ) (x : IdeleGroup (𝓞 K) K) :
    thetaSum d ρ (ideleEquiv K x) = TauCeti.GlobalNumberFields.thetaSum d ρ x := by
  rw [thetaSum, TauCeti.GlobalNumberFields.thetaSum_def, ← unitsEquivPrincipalIdeles.tsum_eq]
  refine tsum_congr fun u ↦ ?_
  change adelicTent ρ d
    ((ideleEquiv K (IdeleGroup.unitEmbedding (𝓞 K) K u) * ideleEquiv K x).map val val) = _
  rw [← map_mul, adelicTent_ideleEquiv]

/-- The principal ideles are discrete in `(mixedSpace K)ˣ × (𝔸f K)ˣ`, pulled back from
`IdeleGroup.discreteTopology_principalSubgroup` along `(ideleEquiv K).symm`. -/
private lemma discreteTopology_principalIdeles : DiscreteTopology (principalIdeles K) := by
  have h_mem {b : (mixedSpace K)ˣ × (𝔸f K)ˣ} (hb : b ∈ principalIdeles K) :
      (ideleEquiv K).symm b ∈ IdeleGroup.principalSubgroup (𝓞 K) K := by
    obtain ⟨u, rfl⟩ := hb
    exact ⟨u, (ideleEquiv K).eq_symm_apply.mpr (ideleEquiv_unitEmbedding u)⟩
  exact .of_continuous_injective (f := Subtype.map (ideleEquiv K).symm fun _ ↦ h_mem)
    ((ideleEquiv K).symm.continuous.subtype_map _)
    (Subtype.map_injective _ (ideleEquiv K).symm.injective)

/-- The principal ideles are discrete. Let `0 < r < 1` and let `thetaSum d ρ b` be the sum of the
adelic tent of radius `ρ` over the coset of `b` modulo the principal ideles. There are `δ > 0` and
`C` such that for every `l > 0` some number `i` is within `C * l ^ δ * |thetaSum d r b|` of
`thetaSum d (r / 3) b`, for all ideles `b` of module `l`. The bound on `r` makes the tents of radius
`r` and `r / 3` vanish at `0`, so the theta sums may be taken over all of `K`. -/
lemma exists_abs_sub_thetaSum_le (_hr_pos : 0 < r) (hr : r < 1) :
    DiscreteTopology (principalIdeles K) ∧
    ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ l > (0 : ℝ), ∃ i : ℝ, ∀ b : (mixedSpace K)ˣ × (𝔸f K)ˣ,
      ideleModule b = l → |i - thetaSum d (r / 3) b| ≤ C * l ^ δ * |thetaSum d r b| := by
  -- Transport Tau Ceti's Riemann-sum estimate along `ideleEquiv K`.
  obtain ⟨δ, hδ, C, _, h_approx⟩ :=
    TauCeti.GlobalNumberFields.exists_abs_sub_thetaSum_le_mul_rpow d hr.le
  refine ⟨discreteTopology_principalIdeles, δ, hδ, C, fun l hl ↦ ?_⟩
  obtain ⟨i, hi⟩ := h_approx ⟨l, hl.le⟩
  refine ⟨i, fun b hb ↦ ?_⟩
  set x : IdeleGroup (𝓞 K) K := (ideleEquiv K).symm b
  have hxb : ideleEquiv K x = b := (ideleEquiv K).apply_symm_apply b
  have hnorm : (TauCeti.GlobalNumberFields.ideleNorm x : NNReal) = ⟨l, hl.le⟩ := by
    apply NNReal.coe_injective
    rw [← ideleModule_ideleEquiv, hxb, hb]
    rfl
  rw [← hxb, thetaSum_ideleEquiv, thetaSum_ideleEquiv,
    abs_of_nonneg (TauCeti.GlobalNumberFields.thetaSum_nonneg d r x)]
  exact hi x hnorm

end New.ZetaIntegral

end IdelicThetaSum

end
