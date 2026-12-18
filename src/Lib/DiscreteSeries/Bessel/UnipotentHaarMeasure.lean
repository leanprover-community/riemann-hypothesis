module

import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Tube
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.FreeEntries
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.LevelDilation
import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.CategoryTheory.Countable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import Lib.DiscreteSeries.Bessel.Basic
import Lib.Adelic.Adeles.AdditiveCharacter
import Lib.DiscreteSeries.Bruhat.FloorMeasures
import Lib.DiscreteSeries.FlenstedJensen.RightDerivatives
import Lib.DiscreteSeries.Haar.TotalMass

/-!
# Haar measures on the Bessel unipotent groups 𝖴⁰ ⊆ 𝖴 and σ-finiteness on G₁

Let `𝔰` be a shape and let 𝖴⁰ ⊆ 𝖴 be the Bessel unipotent subgroups (`New.Shape.Form.besselU0`,
`New.Shape.Form.besselU`) of the unitary group `𝔰.G₁`, which is `(𝔰.middleGram 1).G` (so 𝖴⁰ is
`(𝔰.middleGram 1).besselU0`). The elements of 𝖴 are block upper unitriangular for the levels of the
basis indices, and 𝖴⁰ also fixes the frame e_0, …, e_{ϱ-1}, z. The measures `New.Shape.besselHaar₀`
on 𝖴⁰ and `New.Shape.besselHaar` on 𝖴 are images of Lebesgue measure under explicit
parametrisations.

## Main definitions and results

* `New.RealPlace.injective_freeEntries_besselU0`, `New.RealPlace.injective_freeEntries_besselU`: the
  free entries (`New.RealPlace.freeEntries`: the entries at the free positions in the rows e_a, plus
  the imaginary parts at (e_a, e*_a)) are injective on 𝖴⁰ and on 𝖴.
* `New.RealPlace.measurePreserving_freeEntries_besselHaar₀`,
  `New.RealPlace.measurePreserving_freeEntries_besselHaar`: the free entries carry these measures to
  Lebesgue measure.
* `New.RealPlace.isUnimodularHaar_besselHaar₀`: `New.Shape.besselHaar₀` is a two-sided Haar measure
  (`New.RealPlace.IsUnimodularHaar`). An instance gives the same for `New.Shape.besselHaar`.
* `New.RealPlace.eichlerVectors`, `New.RealPlace.eichlerScalars`: the matrices ω and μ that describe
  an element of 𝖴⁰ as an Eichler map with matrix entries (`New.RealPlace.eichlerMatrix`).
* `New.RealPlace.homogeneousBall`: the balls ‖ω‖ ≤ ρ, ‖μ‖ ≤ ρ² in 𝖴⁰.
* `New.RealPlace.exists_tube`: there is a compact set whose slices along 𝖴⁰ have controlled measure
  (`New.RealPlace.IsTube`).

Notions from other files:
* `New.Shape.G₁`: The unitary group of the complex hermitian form made of ϱ hyperbolic planes, the
  standard positive form on κ, and one vector z with h(z, z) = −1.
* `New.Shape.BesselIndex`: The index set of the basis e_a; x_i (i in κ), z; e*_a, where a runs over
  `Fin ϱ`. The level is a at e_a, ϱ on the middle block and 2ϱ − a at e*_a (a counted from 0).

## Relation to the literature

No Bessel model is constructed here. This file gives coordinates and Lebesgue–Haar measure on the
unipotent radical and on its subgroup fixing the frame, balls and tubes for the latter, and the
σ-finiteness of Haar measures on the ambient unitary group. Source for the setting: H. Xue, Bessel
models for real unitary groups: the tempered case, Duke Math. J. 172 (2023) 995-1031; R.
Beuzart-Plessis, Astérisque 418 (2020).
-/

@[expose] public section

/-!
## Unimodular Haar measures on 𝖴 and 𝖴⁰, dilations and tubes

Right translations act on the free entries by volume preserving maps
(`New.RealPlace.exists_measurePreserving_freeEntries`), which gives right invariance. Conjugations
by the Bessel subgroup keep Haar measure (`New.RealPlace.measurePreserving_conj_bessel`) because
level dilations conjugate each element of `besselS` into one fixed compact ball.
`New.RealPlace.IsUnimodularHaar.of_freeEntries` combines the two for a subgroup of 𝖴 cut out by
prescribing entries.
-/

section UnipotentMeasure

namespace New.RealPlace

open Matrix MeasureTheory Measure ENNReal BesselIndex Norms.L2Operator Subgroup Fintype Complex
  Function Finset Floors.FloorGroups Fin

variable {𝔰 : Shape}

/-- 𝖴⁰ is cut out by entries: an element u of G₁ lies in 𝖴⁰ if and only if its entries agree with
those of the identity matrix at every position (i, j) on or below the level diagonal
(level j ≤ level i) and at every position in a column of the frame e_0, …, e_{ϱ-1}, z. -/
lemma mem_besselU0_iff_apply {u : 𝔰.G₁} :
    u ∈ besselU0 ↔ ∀ i j : 𝔰.BesselIndex, level j ≤ level i ∨ j ∈ Set.range 𝔰.besselFrame →
      u.val.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i j := by
  -- The two cases of the disjunction are the two conditions in the definition of 𝖴⁰.
  simp_rw [or_imp, forall_and]
  rfl

/-- The embedding `New.RealPlace.embedH` of U(κ) in G₁ is continuous. -/
@[fun_prop]
lemma continuous_embedH : Continuous (embedH (𝔰 := 𝔰)) := by
  simp only [continuous_U_iff_matrix, coe_embedH, actOnCols]
  fun_prop

/-- The measure ν on the subgroup S of G₁ is a σ-finite left Haar measure that is also right
invariant, invariant under inversion, and satisfies `New.HasCutoff` for the action of S on G₁: some
measurable weight on G₁ has integral one over each orbit. -/
class IsUnimodularHaar {S : Subgroup 𝔰.G₁} (ν : Measure S) : Prop extends ν.IsHaarMeasure,
  ν.IsMulRightInvariant, ν.IsInvInvariant, SigmaFinite ν, HasCutoff ν 𝔰.G₁

/-! ### Bridge to Tau Ceti subgroups and conjugation invariance -/

/-- The basis level `level` agrees with `TauCeti.splitLevel`. -/
private lemma level_eq_splitLevel (i : 𝔰.BesselIndex) : level i = TauCeti.splitLevel i := by
  rcases i with a | i | a <;> simp [level]

/-- The split Gram matrix of `𝔰.middleGram 1` agrees with `TauCeti.splitGram`. -/
private lemma splitGram_eq_tauCeti :
    (𝔰.middleGram (1 : ℂ)).splitGram =
      TauCeti.splitGram 𝔰.ϱ (TauCeti.middleGram (κ := 𝔰.κ) (1 : ℂ)) := by
  rw [TauCeti.splitGram_eq_fromBlocks]
  ext (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) <;>
    simp [Shape.Form.splitGram, Floors.hyperbolicGram, Shape.middleGram]

/-- Identification of `𝔰.G₁` with Tau Ceti's unitary group of the split form. -/
private noncomputable def toTauCetiG₁ :
    𝔰.G₁ ≃ₜ* unitaryGroupOf (TauCeti.splitGram 𝔰.ϱ (TauCeti.middleGram (κ := 𝔰.κ) (1 : ℂ))) where
  toFun g := ⟨g.1, mem_unitaryGroupOf_iff.2 (splitGram_eq_tauCeti ▸ mem_unitaryGroupOf_iff.1 g.2)⟩
  invFun g := ⟨g.1, mem_unitaryGroupOf_iff.2
    (splitGram_eq_tauCeti.symm ▸ mem_unitaryGroupOf_iff.1 g.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

/-- Membership in `besselU` matches `TauCeti.besselU` under `toTauCetiG₁`. -/
private lemma mem_besselU_iff_tauCeti {g : 𝔰.G₁} :
    g ∈ besselU ↔
      toTauCetiG₁ g ∈ TauCeti.besselU 𝔰.ϱ (TauCeti.middleGram (κ := 𝔰.κ) (1 : ℂ)) := by
  simp only [mem_besselU, TauCeti.mem_besselU_iff_forall_le, ← level_eq_splitLevel]
  rfl

/-- Membership in `besselU0` matches `TauCeti.besselU0` under `toTauCetiG₁`. -/
private lemma mem_besselU0_iff_tauCeti {g : 𝔰.G₁} :
    g ∈ besselU0 ↔
      toTauCetiG₁ g ∈ TauCeti.besselU0 𝔰.ϱ (TauCeti.middleGram (κ := 𝔰.κ) (1 : ℂ)) := by
  have hfr : Set.range 𝔰.besselFrame = Set.range TauCeti.besselFrame :=
    congrArg Set.range (funext fun b ↦ by induction b using Fin.lastCases <;> simp)
  rw [mem_besselU0_iff_apply, TauCeti.mem_besselU0, ← mem_besselU_iff_tauCeti, mem_besselU,
    TauCeti.mem_frameFixingSubgroup, ← hfr]
  simp only [or_imp, forall_and]
  rfl

/-- Identification of `besselU0` with `TauCeti.besselU0`. -/
private noncomputable def toTauCetiBesselU0 :
    (𝔰.middleGram (1 : ℂ)).besselU0 ≃ₜ*
      TauCeti.besselU0 𝔰.ϱ (TauCeti.middleGram (κ := 𝔰.κ) (1 : ℂ)) where
  toFun u := ⟨toTauCetiG₁ u.1, mem_besselU0_iff_tauCeti.1 u.2⟩
  invFun u := ⟨toTauCetiG₁.symm u.1, mem_besselU0_iff_tauCeti.2 u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (toTauCetiG₁.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (toTauCetiG₁.symm.continuous.comp continuous_subtypeVal).subtype_mk _

section
variable {S : Subgroup 𝔰.G₁} {P : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop}
  (hS : ∀ {u : 𝔰.G₁}, u ∈ S ↔ ∀ i j : 𝔰.BesselIndex, P i j →
    u.val.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i j)
include hS
/-- Let `S` be a subgroup of G₁ cut out by asking that the entries at the positions `P` be those of
`1`, and let the Bessel subgroup `New.Shape.Form.besselS` normalise `S`; each of its elements is an
element of 𝖴 times an element `toBesselH w`. Conjugation by an element `s` of the Bessel subgroup
preserves every Haar measure of `S`. -/
lemma measurePreserving_conj_bessel
    {μ : Measure S} {s : (𝔰.middleGram (1 : ℂ)).G} [IsHaarMeasure μ]
    (h_norm : besselS ≤ normalizer S) (hs : s ∈ besselS) :
    MeasurePreserving (fun u : S ↦ ⟨s * u.val * s⁻¹, (h_norm hs u).mp u.property⟩) μ μ := by
  have : IsClosed (S : Set 𝔰.G₁) := isClosed_of_entries_eq_one hS
  have : TopologicalSpace.PseudoMetrizableSpace 𝔰.G₁ := .subtype _
  have : TopologicalSpace.PseudoMetrizableSpace S := .subtype _
  -- Every `t = u * embedH w ∈ besselS` is conjugated by the level dilation for `‖u‖` into
  -- `{‖g‖ ≤ 1 + 𝔰.r}`: `d` normalises `S`, commutes with `embedH w`, and contracts `u`.
  have h_conj (t : 𝔰.G₁) (ht : t ∈ besselS) :
      ∃ d ∈ normalizer (S : Set 𝔰.G₁), d⁻¹ * t * d ∈ {g : 𝔰.G₁ | ‖g.val.val‖ ≤ 1 + 𝔰.r} := by
    obtain ⟨u, hu, w, rfl⟩ := exists_besselU_mul_toBesselH ht
    obtain ⟨d₀, hd_entry, hd_norm⟩ := TauCeti.exists_levelDilation (ϱ := 𝔰.ϱ)
      (TauCeti.middleGram (κ := 𝔰.κ) (1 : ℂ)) (U.one_le_norm u)
    let d : 𝔰.G₁ := toTauCetiG₁.symm d₀
    have hd_apply (v : 𝔰.G₁) i j : (d⁻¹ * v * d).val.val i j =
        (‖u.val.val‖ : ℂ) ^ ((TauCeti.splitLevel i : ℤ) - TauCeti.splitLevel j) * v.val.val i j :=
      hd_entry v.val.val i j
    have hd : d ∈ normalizer (S : Set 𝔰.G₁) := mem_normalizer_iff''.2 fun v ↦ by
      simp_rw [hS, hd_apply, Matrix.one_apply]
      congr! 3
      split <;> simp [*, zpow_ne_zero, (zero_lt_one.trans_le (U.one_le_norm u)).ne']
    have hd_comm : d⁻¹ * embedH w * d = embedH w :=
      Subtype.ext (Units.ext (Matrix.ext fun i j ↦ (hd_apply _ i j).trans <| by
        rcases i with a | (k | ⟨⟩) | a <;> rcases j with b | (l | ⟨⟩) | b <;>
          simp +contextual [val_toBesselH_apply_coe, Matrix.one_apply, mul_ite]))
    refine ⟨d, hd, ?_⟩
    have hmul : d⁻¹ * (u * embedH w) * d = (d⁻¹ * u * d) * embedH w := by
      nth_rw 2 [← hd_comm]; group
    rw [Set.mem_ofPred_eq, hmul, ← U.norm_inv, _root_.mul_inv_rev, ← map_inv, norm_embedH_mul,
      U.norm_inv]
    have hdu : ‖(d⁻¹ * u * d).val.val‖ ≤ 1 + 𝔰.r * ‖u.val.val‖ / ‖u.val.val‖ :=
      hd_norm (toTauCetiG₁ u) (mem_besselU_iff_tauCeti.1 hu)
    exact hdu.trans (by grw [mul_div_assoc, div_self_le_one, mul_one])
  exact (Measure.measurePreserving_normalizerConj_of_forall_exists_conj_mem μ h_norm
    (isCompact_U_norm_le (1 + 𝔰.r)) h_conj hs).congr (by fun_prop)
    (.of_forall fun u ↦ Subtype.ext (Subgroup.coe_normalizerConj_apply S _ u))

/-! ### Lebesgue measure in the free entries is a two-sided Haar measure -/

open scoped Classical in
/-- Let `S` be cut out by prescribing the entries at the positions `P` to be those of `1`, and let
`p` be the free positions: the pairs `(a, i)` outside `P` in a row e_a with level i < 2ϱ − a. Right
multiplication by `g` in 𝖴 acts on the coordinates `New.RealPlace.freeEntries p` of the elements of
`S` (the entries at the positions in `p` and the imaginary parts of the entries at (e_a, e*_a))
through a volume preserving map `T`. -/
theorem exists_measurePreserving_freeEntries
    {p : Fin 𝔰.ϱ × 𝔰.BesselIndex → Prop}
    (hp : ∀ (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex), p (a, i) ↔ ¬P (.inl a) i ∧ level i < 2 * 𝔰.ϱ - a)
    {g : 𝔰.G₁} (hg : g ∈ besselU) :
    ∃ T : (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ) → (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ),
      MeasurePreserving T ∧ ∀ u ∈ S, freeEntries p (u * g) = T (freeEntries p u) := by
  -- `gCol a j ⬝ᵥ v` reads `v` as row `a` of a matrix and pairs it with column `j` of `g - 1`. The
  -- linear part `linPart` of `T` adds these to the coordinates. On the complex coordinates it is
  -- the matrix `linMatrix`, unitriangular for the levels; on the real ones it is a shear.
  let gCol (a : Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) (x : Subtype p) : ℂ :=
    if x.val.1 = a then (g.val.val - 1) x.val.2 j else 0
  let linMatrix : Matrix (Subtype p) (Subtype p) ℂ :=
    1 + of fun (x : Subtype p) ↦ gCol x.val.1 x.val.2
  have h_det : linMatrix.det = 1 :=
    det_eq_one_of_unitriangular (lev := fun x ↦ -(level x.val.2 : ℤ)) fun x y hxy ↦ by
      simp [linMatrix, gCol, mem_besselU.1 hg y.val.2 x.val.2 (by lia)]
  let linPart (q : (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ)) : (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ) :=
    (linMatrix *ᵥ q.1, q.2 + fun a ↦ (gCol a (eStar a) ⬝ᵥ q.1).im)
  have h_linPart : MeasurePreserving linPart :=
    .skew_product (f := linMatrix.mulVec)
      ⟨by fun_prop, by simp [TauCeti.map_mulVec_addHaar_eq_smul, h_det]⟩
      (g := fun v w ↦ w + fun a ↦ (gCol a (eStar a) ⬝ᵥ v).im) (by fun_prop)
      (.of_forall fun v ↦ map_add_right_eq_self _ _)
  -- This instance is not found by search.
  have : (volume (α := (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ))).IsAddHaarMeasure :=
    prod.instIsAddHaarMeasure ..
  refine ⟨fun q ↦ linPart (q - freeEntries p 1) + freeEntries p g,
    (h_linPart.comp (measurePreserving_sub_right _ _)).add_right _ _, fun u hu ↦ ?_⟩
  have h_row (a : Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) (hj : level j ≤ 2 * 𝔰.ϱ - a) :
      gCol a j ⬝ᵥ (freeEntries p (u - 1)).1 = ((u.val.val - 1) * (g.val.val - 1)) (.inl a) j := by
    -- A nonzero summand `i` of the matrix product lies at a position `(a, i)` in `p`.
    have h_free (i : 𝔰.BesselIndex) (hui : (u.val.val - 1) (.inl a) i ≠ 0)
        (hgi : (g.val.val - 1) i j ≠ 0) : p (a, i) := by
      have h_level : level i < level j :=
        lt_of_not_ge fun h_ge ↦ hgi (sub_eq_zero.2 (mem_besselU.1 hg i j h_ge))
      exact (hp a i).2 ⟨fun hP ↦ hui (sub_eq_zero.2 (hS.1 hu _ i hP)), h_level.trans_le hj⟩
    have h_fst {x : Subtype p} (hx : gCol a j x * (freeEntries p (u - 1)).1 x ≠ 0) :
        x.val.1 = a := of_not_not fun hne ↦ hx (by simp [gCol, hne])
    refine sum_bij_ne_zero (fun x _ _ ↦ x.val.2) (by simp) (fun x _ hx y _ hy hxy ↦ ?_)
      (fun i _ hi ↦ ?_) fun x _ hx ↦ by simp [gCol, h_fst hx, mul_comm, Matrix.one_apply]
    · exact Subtype.ext (Prod.ext ((h_fst hx).trans (h_fst hy).symm) hxy)
    · obtain ⟨hui, hgi⟩ := mul_ne_zero_iff.1 hi
      exact ⟨⟨(a, i), h_free i hui hgi⟩, mem_univ _, by simpa [gCol, mul_comm] using hi, rfl⟩
  have key : linPart (freeEntries p (u - 1)) =
      freeEntries p (u - 1) + freeEntries p ((u - 1) * (g - 1)) := by
    ext x
    · -- a complex coordinate, at a position in `p`
      have hx_level : level x.val.2 ≤ 2 * 𝔰.ϱ - x.val.1 := ((hp ..).1 x.property).2.le
      simp [linPart, linMatrix, add_mulVec, ← h_row _ _ hx_level, -map_sub]
      -- An entry of `M *ᵥ v` is by definition the dot product of a row of `M` with `v`.
      rfl
    · -- a real coordinate, at a position `(a, e*_a)`
      simp [linPart, ← h_row x (eStar x) le_rfl, -map_sub]
  simp only [← map_sub, key, ← map_add]
  congr 1
  noncomm_ring

open scoped Classical in
/-- Let S ≤ 𝖴 be a subgroup of G₁ that is normalised by the Bessel subgroup and is cut out by
prescribing the entries at the positions P to be those of the identity matrix. Give each basis index
a level: i for e_i, ϱ on the middle block, and 2ϱ − i for e*_i. Let p consist of the positions (a,
i) of row e_a that are not in P and have level i < 2ϱ − a. If the coordinates
`New.RealPlace.freeEntries p` are injective on S and carry ν to Lebesgue measure, then ν is a
σ-finite left Haar measure on S that is also right invariant and inversion invariant, and some
measurable weight on G₁ has integral one over each S-orbit (`New.RealPlace.IsUnimodularHaar`). -/
theorem IsUnimodularHaar.of_freeEntries
    {p : Fin 𝔰.ϱ × 𝔰.BesselIndex → Prop}
    (hp : ∀ (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex), p (a, i) ↔ ¬P (.inl a) i ∧ level i < 2 * 𝔰.ϱ - a)
    (h_norm : besselS ≤ normalizer S.carrier) (h_le : S ≤ besselU) {ν : Measure S}
    (h_inj : Injective fun u : S ↦ freeEntries p u)
    (hν : MeasurePreserving (fun u : S ↦ freeEntries p u) ν) :
    IsUnimodularHaar ν := by
  have h_closed : IsClosed (S : Set 𝔰.G₁) := isClosed_of_entries_eq_one hS
  have := h_closed.polishSpace
  -- Conjugation by `g⁻¹` keeps the left Haar measure, so it is right invariant too.
  have h_haar_right : (haar : Measure S).IsMulRightInvariant := ⟨fun ⟨g, hg⟩ ↦ by
    have h_conj := measurePreserving_conj_bessel (μ := (haar : Measure S)) hS h_norm
      (mem_partialUnitriangularGroup_of_mem_besselU (h_le (inv_mem hg)))
    -- `x * g` is `g` times the conjugate `g⁻¹ * x * g`.
    convert (h_conj.mul_left _ (⟨g, hg⟩ : S)).map_eq using 2
    exact funext fun x ↦ Subtype.ext (by simp [mul_assoc])⟩
  -- Right translation acts on the coordinates by a volume preserving map.
  have h_right : ν.IsMulRightInvariant := ⟨fun g ↦ by
    obtain ⟨T, hT, hT_act⟩ := exists_measurePreserving_freeEntries hS hp (h_le g.property)
    -- (instance search for this times out)
    have : MeasurableSpace.CountablyGenerated ((Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ)) := inferInstance
    have : MeasurableSpace.SeparatesPoints ((Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ)) := inferInstance
    have : MeasurableSpace.CountablySeparated ((Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ)) :=
      MeasurableSpace.countablySeparated_of_separatesPoints
    refine (hν.measurable.measurableEmbedding h_inj).map_injective ?_
    simpa [map_map hν.measurable, measurable_mul_const, hν.map_eq, comp_def, hT_act] using
      (hT.comp hν).map_eq⟩
  have := hν.sigmaFinite
  obtain ⟨c, rfl⟩ : ∃ c : ℝ≥0∞, ν = c • haar := exists_eq_smul_haar haar h_right
  -- A Gaussian in the coordinates has integral `1`, so `c` is neither `0` nor `∞`.
  have hc : c ≠ 0 ∧ c ≠ ∞ := by
    have h_int := (hν.lintegral_comp (by fun_prop)).trans
      (lintegral_gaussian_eq_one (V := (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ)))
    rw [lintegral_smul_measure, smul_eq_mul] at h_int
    exact isUnit_iff.1 (.of_mul_eq_one _ h_int)
  have := IsHaarMeasure.smul (G := S) haar hc.1 hc.2
  exact { hasCutoff_of_proper with }
end

/-- `New.RealPlace.unipotentOf`, the parametrisation of 𝖴⁰, is continuous. -/
@[fun_prop]
lemma continuous_unipotentOf : Continuous (unipotentOf (𝔰 := 𝔰)) := by
  simp only [continuous_U_iff_matrix, unipotentOf, U.val_of_coe]
  fun_prop

/-- `New.RealPlace.liftUnitriangular`, the lift to G₁ (into 𝖴) of the unitriangular (ϱ + 1)×(ϱ + 1)
matrices: its block on the frame e_0, …, e_{ϱ-1}, z has the entries `x : UpperEntries 𝔰.n` above
the diagonal. It is continuous. -/
@[fun_prop]
theorem continuous_liftUnitriangular : Continuous (liftUnitriangular (𝔰 := 𝔰)) := by
  simp only [continuous_U_iff_matrix, liftUnitriangular, U.val_of_coe]
  fun_prop

/-- The free positions of 𝖴 in row e_a are the columns of level strictly between a and 2ϱ − a. -/
lemma isFreeEntry_iff_level (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex) :
    IsFreeEntry (a, i) ↔ ¬level i ≤ level (.inl a : 𝔰.BesselIndex) ∧ level i < 2 * 𝔰.ϱ - a := by
  -- By cases on the column: e_b, x_k, z or e*_b, the condition is an inequality of levels.
  obtain b | (k | _) | b := i <;> simp [IsFreeEntry, level] <;> lia

/-- The free positions of 𝖴⁰ in row e_a are the columns outside the frame e_0, …, e_{ϱ-1}, z of
level strictly between a and 2ϱ − a. -/
lemma isFreeEntry₀_iff_level (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex) :
    IsFreeEntry₀ (a, i) ↔
      ¬(level i ≤ level (Sum.inl a : 𝔰.BesselIndex) ∨ i ∈ Set.range 𝔰.besselFrame) ∧
        level i < 2 * 𝔰.ϱ - a := by
  -- By cases on the column: e_b, x_k, z or e*_b, the condition is an inequality of levels.
  obtain b | (k | _) | b := i <;> simp [level, exists_fin_succ'] <;> lia

open scoped Classical in
/-- A sum over the free positions of 𝖴⁰. Let `w` be a function of the positions (row e_a, column i)
and `y` a square array such that `w` at (e_a, e*_b) is `y b a + y a b` for `a < b`. The sum of `w`
over the free positions and of `y` over the diagonal is the sum of `w` over the columns x_i (i in κ)
and of all entries of `y`. -/
lemma sum_isFreeEntry₀_add_sum_diag (w : Fin 𝔰.ϱ × 𝔰.BesselIndex → ℝ) (y : Fin 𝔰.ϱ → Fin 𝔰.ϱ → ℝ)
    (h_pair : ∀ a b : Fin 𝔰.ϱ, a < b → w (a, eStar b) = y b a + y a b) :
    ∑ x : Subtype IsFreeEntry₀, w x.val + ∑ a : Fin 𝔰.ϱ, y a a =
      ∑ a : Fin 𝔰.ϱ, ∑ i : 𝔰.κ, w (a, 𝔰.indexX₀ i) + ∑ a : Fin 𝔰.ϱ, ∑ b : Fin 𝔰.ϱ, y b a := by
  have h_split : ∑ x : Subtype IsFreeEntry₀, w x.val =
      ∑ a, ∑ i, w (a, 𝔰.indexX₀ i) + ∑ a, ∑ b ∈ Ioi a, (y b a + y a b) := by
    simp +contextual only [← subtype_univ, sum_subtype_eq_sum_filter, IsFreeEntry₀, gt_iff_lt,
      sum_filter, sum_prod_type, sum_sum_type, reduceCtorEq, exists_false, and_false, or_self,
      ↓reduceIte, sum_const_zero, Sum.inr.injEq, Sum.inl.injEq, or_false, exists_eq', univ_unique,
      PUnit.default_eq_unit, add_zero, exists_eq_right', false_or, h_pair, ite_add_zero,
      sum_add_distrib, zero_add, ← filter_lt_eq_Ioi]
  -- The pairs `a < b` give the entries of `y` off the diagonal.
  rw [h_split, sum_sum_Ioi_add_eq_sum_sum_off_diag, add_assoc]
  simp only [compl_eq_univ_sdiff, subset_univ, sum_sdiff_eq_sub, sum_singleton, sum_sub_distrib,
    sub_add_cancel]

open scoped Classical in
/-- For q = (a, b) in `𝔰.UnipotentParams`, with a a complex ϱ×κ matrix and b a real ϱ×ϱ matrix, take
the matrix X(aWᴴ + (sk b)Dᴴ) from the linear part of `New.RealPlace.unipotentOf`. Here X, W, D have
columns e_i, x_i, e*_i, and sk is `New.skewOfReal`, the skew-hermitian matrix with real coordinates
b. Its coordinates `New.RealPlace.freeEntries` at the free entries of 𝖴⁰ (`IsFreeEntry₀`: row e_a
with column x_i or e*_b for a < b, plus the imaginary parts at (e_a, e*_a)) are given by a volume
preserving ℝ-linear isomorphism `E` from `𝔰.UnipotentParams` onto
`(Subtype IsFreeEntry₀ → ℂ) × (Fin 𝔰.ϱ → ℝ)`. -/
lemma exists_measurePreserving_linearEquiv_freeEntries :
    ∃ E : 𝔰.UnipotentParams ≃ₗ[ℝ] (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ),
      MeasurePreserving E ∧
      ∀ q : 𝔰.UnipotentParams, E q = freeEntries IsFreeEntry₀
        (𝔰.isotropicCols * (q.1 * 𝔰.definiteColsᴴ + skewOfReal q.2 * 𝔰.dualColsᴴ)) := by
  -- The map keeps the sum of squares of the coordinates, and the dimensions agree.
  let rows : 𝔰.UnipotentParams →ₗ[ℝ] Matrix (Fin 𝔰.ϱ) 𝔰.BesselIndex ℂ :=
    (mulRightLinearMap _ ℝ 𝔰.definiteColsᴴ).coprod (mulRightLinearMap _ ℝ 𝔰.dualColsᴴ ∘ₗ skewOfReal)
  let E₀ : 𝔰.UnipotentParams →ₗ[ℝ] (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ) :=
    (freeEntries IsFreeEntry₀).toLinearMap ∘ₗ mulLeftLinearMap _ ℝ 𝔰.isotropicCols ∘ₗ rows
  have h_definite (q : 𝔰.UnipotentParams) (a : Fin 𝔰.ϱ) (i : 𝔰.κ) :
      rows q a (𝔰.indexX₀ i) = q.1 a i := by
        simp [rows, Matrix.mul_apply, inclMatrix, Matrix.one_apply]
  have h_dual (q : 𝔰.UnipotentParams) (a b : Fin 𝔰.ϱ) :
      rows q a (eStar b) = skewOfReal q.2 a b := by
    simp [rows, Matrix.mul_apply, inclMatrix, Matrix.one_apply]
  have hE₀ (q : 𝔰.UnipotentParams) : E₀ q = (fun x ↦ rows q x.val.1 x.val.2, fun a ↦ q.2 a a) := by
    simp [E₀, Matrix.mul_apply, h_dual, skewOfReal, inclMatrix, Prod.ext_iff, funext_iff,
      Matrix.one_apply]
  have h_isometry (q : 𝔰.UnipotentParams) : ∑ x, ‖(E₀ q).1 x‖ ^ 2 + ∑ a, (E₀ q).2 a ^ 2 =
      ∑ a, ∑ i, ‖q.1 a i‖ ^ 2 + ∑ a, ∑ b, q.2 a b ^ 2 := by
    -- `skewOfReal` turns the real entries `(a, b)`, `(b, a)` into one complex entry with the same
    -- sum of squares.
    have h_pair (a b : Fin 𝔰.ϱ) (hab : a < b) :
        ‖rows q a (eStar b)‖ ^ 2 = q.2 a b ^ 2 + q.2 b a ^ 2 := by
      suffices ((q.2 a b - q.2 b a) ^ 2 + (q.2 a b + q.2 b a) ^ 2) / 2 =
          q.2 a b ^ 2 + q.2 b a ^ 2 by
        simpa [h_dual, skewOfReal, hab.ne, div_pow, RCLike.norm_sq_eq_def, ← sq]
      ring
    simpa only [hE₀, h_definite] using sum_isFreeEntry₀_add_sum_diag
      (fun x ↦ ‖rows q x.1 x.2‖ ^ 2) (fun a b ↦ q.2 b a ^ 2) h_pair
  have h_inj : Injective E₀ := (injective_iff_map_eq_zero E₀).2 fun q hq ↦ by
    have h_zero : ∑ a, ∑ i, ‖q.1 a i‖ ^ 2 + ∑ a, ∑ b, q.2 a b ^ 2 = 0 := by simp [← h_isometry, hq]
    rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at h_zero
    simpa [Finset.sum_eq_zero_iff_of_nonneg, Finset.sum_nonneg, sq_nonneg, ← Matrix.ext_iff,
      Prod.ext_iff] using h_zero
  -- Each complex coordinate counts twice in the dimension.
  have h_dim : Module.finrank ℝ 𝔰.UnipotentParams =
      Module.finrank ℝ ((Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ)) := by
    rify
    simpa [Module.finrank_matrix, mul_assoc, Module.finrank_pi_fintype] using
      (sum_isFreeEntry₀_add_sum_diag (𝔰 := 𝔰) (fun _ ↦ 2) (fun _ _ ↦ 1)
        fun _ _ _ ↦ one_add_one_eq_two.symm).symm
  exact ⟨E₀.linearEquivOfInjective h_inj h_dim, HasGaussianIntegral.measurePreserving _ h_isometry,
    fun q ↦ rfl⟩

open scoped Classical in
/-- The parametrisation `New.RealPlace.unipotentOf` sends q = (a, b), with a a complex ϱ×κ matrix
and b a real ϱ×ϱ matrix, to an element of the frame-fixing unipotent group 𝖴⁰. Read it in the free
entries of 𝖴⁰ (`New.RealPlace.freeEntries` at `New.RealPlace.IsFreeEntry₀`): the complex entries in
row e_a and column x_i (i ∈ κ) or e*_b with a < b, together with the imaginary parts at (e_a, e*_a).
In these coordinates it is a shear (a, b) ↦ (a, b + c(a)) with c continuous, followed by a volume
preserving linear isomorphism E. -/
lemma exists_freeEntries_unipotentOf_eq_shear :
    ∃ (E : 𝔰.UnipotentParams ≃ₗ[ℝ] (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ))
      (c : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ → Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ),
      MeasurePreserving E ∧ Continuous c ∧
      ∀ q : 𝔰.UnipotentParams,
        freeEntries IsFreeEntry₀ (unipotentOf q : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) =
          E (q.1, q.2 + c q.1) := by
  -- `E (a, b)` consists of the free entries of the linear part `X(aWᴴ + (sk b)Dᴴ)`.
  obtain ⟨E, hE, hE_apply⟩ := exists_measurePreserving_linearEquiv_freeEntries (𝔰 := 𝔰)
  -- The quadratic term of `unipotentOf (a, b)` only shifts `b`, by the amount `(shift a).2`.
  let shift (a : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ) : 𝔰.UnipotentParams :=
    E.symm.toLinearMap (freeEntries IsFreeEntry₀ (unipotentOf (a, 0)).val.val)
  refine ⟨E, fun a ↦ (shift a).2, hE,
    (E.symm.toLinearMap.continuous_of_finiteDimensional.comp (by fun_prop)).snd, fun q ↦ ?_⟩
  have h_shift : E (shift q.1) = freeEntries IsFreeEntry₀ (unipotentOf (q.1, 0)).val.val :=
    E.apply_symm_apply _
  -- The entries in the columns x_i show that `shift` keeps the first parameter.
  have h_fst : (shift q.1).1 = q.1 := by
    ext a i
    have h_entry : (E (shift q.1)).1 ⟨(a, 𝔰.indexX₀ i), by simp⟩ =
        (unipotentOf (q.1, 0)).val.val (.inl a) (𝔰.indexX₀ i) :=
      congrFun (congrArg Prod.fst h_shift) _
    simpa [hE_apply, unipotentOf, Matrix.mul_apply, inclMatrix, Matrix.one_apply] using h_entry
  -- The free entries of `unipotentOf q` are affine in `q.2`, with linear part `b ↦ E (0, b)`.
  have h_affine : freeEntries IsFreeEntry₀ (unipotentOf q).val.val =
      freeEntries IsFreeEntry₀ (unipotentOf (q.1, 0)).val.val + E (0, q.2) := by
    have h_matrix : (unipotentOf q).val.val = (unipotentOf (q.1, 0)).val.val +
        𝔰.isotropicCols * (skewOfReal q.2 * 𝔰.dualColsᴴ) := by
      simp [unipotentOf, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, sub_eq_neg_add,
        add_assoc]
    rw [h_matrix, map_add, hE_apply, Matrix.zero_mul, zero_add]
  rw [h_affine, ← h_shift, ← map_add]
  exact congrArg E (Prod.ext (by simp [h_fst]) (add_comm _ _))

/-- The free-entry coordinates (`New.RealPlace.freeEntries` at `New.RealPlace.IsFreeEntry₀`: the
entries in row e_a and column x_i or e*_b with b > a, together with the imaginary parts at
(e_a, e*_a)) are injective on the unipotent group 𝖴⁰ (`New.Shape.Form.besselU0`) of G₁. -/
theorem injective_freeEntries_besselU0 :
    Injective fun u : (𝔰.middleGram (1 : ℂ)).besselU0 ↦
      freeEntries IsFreeEntry₀ (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) := by
  obtain ⟨E, c, -, -, h_coord⟩ := exists_freeEntries_unipotentOf_eq_shear (𝔰 := 𝔰)
  rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
  -- Every element of 𝖴⁰ is some `unipotentOf q`, and `E` and the shear are injective.
  obtain ⟨p, rfl⟩ := mem_besselU0_iff_unipotentOf.1 hu
  obtain ⟨q, rfl⟩ := mem_besselU0_iff_unipotentOf.1 hv
  have h_image : E (p.1, p.2 + c p.1) = E (q.1, q.2 + c q.1) := by simpa only [h_coord] using huv
  obtain ⟨h_fst, h_snd⟩ := Prod.mk.inj (E.injective h_image)
  obtain rfl : p = q := Prod.ext h_fst (by simpa [h_fst] using h_snd)
  rfl

open scoped Classical in
/-- The free-entry coordinates (`New.RealPlace.freeEntries` at `New.RealPlace.IsFreeEntry₀`: the
entries in row e_a and column x_i or e*_b with b > a, together with the imaginary parts at (e_a,
e*_a)) carry `New.Shape.besselHaar₀`, the image of Lebesgue measure under
`New.RealPlace.unipotentOf`, to Lebesgue measure. -/
theorem measurePreserving_freeEntries_besselHaar₀ :
    MeasurePreserving (fun u : (𝔰.middleGram (1 : ℂ)).besselU0 ↦
      freeEntries IsFreeEntry₀ (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) 𝔰.besselHaar₀ := by
  obtain ⟨E, c, hE, hc_cont, h_coord⟩ := exists_freeEntries_unipotentOf_eq_shear (𝔰 := 𝔰)
  -- The shear translates each fibre of the first projection, so it preserves volume.
  have h_shear : MeasurePreserving fun q : 𝔰.UnipotentParams ↦ (q.1, q.2 + c q.1) :=
    .skew_product (.id _) (g := fun a b ↦ b + c a) (Continuous.measurable (by fun_prop))
      (.of_forall fun a ↦ map_add_right_eq_self _ _)
  have h_param : MeasurePreserving fun q : 𝔰.UnipotentParams ↦
      freeEntries IsFreeEntry₀ (unipotentOf q).val.val :=
    (hE.comp h_shear).congr (by fun_prop) (.of_forall fun q ↦ (h_coord q).symm)
  exact .map_of_comp h_param (by fun_prop) (by fun_prop)

/-- `New.Shape.besselHaar₀` is a two-sided Haar measure on 𝖴⁰ with a cutoff for the action on G₁,
in the sense of `New.RealPlace.IsUnimodularHaar`. -/
instance isUnimodularHaar_besselHaar₀ : IsUnimodularHaar 𝔰.besselHaar₀ :=
  .of_freeEntries mem_besselU0_iff_apply isFreeEntry₀_iff_level besselS_le_normalizer_besselU0
    inf_le_left injective_freeEntries_besselU0 measurePreserving_freeEntries_besselHaar₀

/-- Call e_a, for a < ϱ, the first ϱ basis vectors of the Bessel basis e, x_i, z, e*
(`New.Shape.BesselIndex`). The coordinates `New.RealPlace.freeEntries` at
`New.RealPlace.IsFreeEntry` are injective on the Bessel unipotent group 𝖴 (`New.Shape.Form.besselU`)
of G₁. These are the complex entries in row e_a and column e_b or e*_b with b > a, or any column
x_i, z of the middle block, together with the imaginary parts at (e_a, e*_a). -/
theorem injective_freeEntries_besselU :
    Injective fun u : (𝔰.middleGram (1 : ℂ)).besselU ↦
      freeEntries IsFreeEntry (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) := by
  intro u v huv
  have h_pos (x : Fin 𝔰.ϱ × 𝔰.BesselIndex) (hx : TauCeti.IsBesselUFreePos x) : IsFreeEntry x :=
    (isFreeEntry_iff_level x.1 x.2).2 <| by
      obtain ⟨h₁, h₂⟩ := TauCeti.isBesselUFreePos_iff.1 hx
      rw [level_eq_splitLevel, level_eq_splitLevel, TauCeti.splitLevel_inl]
      exact ⟨not_le.2 h₁, h₂⟩
  have heq : Matrix.besselUFreeEntries u.val.val.val = Matrix.besselUFreeEntries v.val.val.val :=
    Prod.ext (funext fun x ↦ by
      rw [Matrix.besselUFreeEntries_fst_apply, Matrix.besselUFreeEntries_fst_apply]
      exact congrFun (congrArg Prod.fst huv) ⟨x.1, h_pos x.1 x.2⟩)
    (funext fun a ↦ by
      rw [Matrix.besselUFreeEntries_snd_apply, Matrix.besselUFreeEntries_snd_apply]
      exact congrFun (congrArg Prod.snd huv) a)
  have h := TauCeti.injective_besselUFreeEntries (ϱ := 𝔰.ϱ) (κ := 𝔰.κ) (N := (1 : ℂ)) one_ne_zero
    (a₁ := ⟨toTauCetiG₁ u.1, mem_besselU_iff_tauCeti.1 u.2⟩)
    (a₂ := ⟨toTauCetiG₁ v.1, mem_besselU_iff_tauCeti.1 v.2⟩) heq
  exact Subtype.ext (toTauCetiG₁.injective (congrArg Subtype.val h))

open scoped Classical in
/-- The free entries of 𝖴 are those of 𝖴⁰ together with the entries above the diagonal
(`UpperEntries 𝔰.n`, with n = ϱ + 1) of the block on the frame e_0, …, e_{ϱ-1}, z. Regrouping
the coordinates accordingly preserves volume. -/
lemma exists_measurableEquiv_freeEntries_eq_prod :
    ∃ regroup : (Subtype (IsFreeEntry (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ) ≃ᵐ
        UpperEntries 𝔰.n × (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ),
      MeasurePreserving regroup ∧
      ∀ M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ, regroup (freeEntries IsFreeEntry M) =
        (fun y : {y : Fin 𝔰.n × Fin 𝔰.n // y.1 < y.2} ↦
          M (𝔰.besselFrame y.val.1) (𝔰.besselFrame y.val.2), freeEntries IsFreeEntry₀ M) := by
  -- As `y.1 < y.2`, row `y.1` of the frame is some e_a and not the last vector z.
  let frame (y : {y : Fin 𝔰.n × Fin 𝔰.n // y.1 < y.2}) : Fin 𝔰.ϱ × 𝔰.BesselIndex :=
    (y.val.1.castPred (Fin.ne_last_of_lt y.property), 𝔰.besselFrame y.val.2)
  have h_free : ∀ x : {y : Fin 𝔰.n × Fin 𝔰.n // y.1 < y.2} ⊕ Subtype IsFreeEntry₀,
      IsFreeEntry (Sum.elim frame Subtype.val x) := by
    -- The columns of the frame to the right of row a have level between a + 1 and ϱ.
    rintro (⟨⟨i, j⟩, hij⟩ | ⟨⟨a, i⟩, hi⟩)
    · simp only [Sum.elim_inl, frame]
      revert hij
      refine j.lastCases (fun _ ↦ ?_) (fun b hij ↦ ?_)
      · rw [besselFrame_top]; trivial
      · rw [besselFrame_castSucc]
        simpa only [IsFreeEntry, Fin.lt_def, Fin.coe_castPred, Fin.val_castSucc] using hij
    · simp only [Sum.elim_inr]
      obtain ⟨k, rfl⟩ | ⟨b, hb, rfl⟩ := hi <;> [trivial; exact hb]
  have h_bij : Bijective (Subtype.coind (Sum.elim frame Subtype.val) h_free) := by
    refine ⟨?_, ?_⟩
    · -- The columns of the frame are not free positions of 𝖴⁰.
      rintro (⟨⟨i₁, j₁⟩, h₁⟩ | ⟨⟨a₁, i₁⟩, hx₁⟩) (⟨⟨i₂, j₂⟩, h₂⟩ | ⟨⟨a₂, i₂⟩, hx₂⟩) h
      · simp only [Subtype.coind, Subtype.mk.injEq, Sum.elim_inl, Prod.mk.injEq, frame] at h
        have hi : i₁ = i₂ := by
          have h' := congrArg Fin.castSucc h.1
          rwa [Fin.castSucc_castPred, Fin.castSucc_castPred] at h'
        have hj : j₁ = j₂ := besselFrame_injective h.2
        subst hi; subst hj; rfl
      · simp only [Subtype.coind, Subtype.mk.injEq, Sum.elim_inl, Sum.elim_inr,
          Prod.mk.injEq, frame] at h
        exfalso
        refine j₁.lastCases (fun h' ↦ ?_) (fun b h' ↦ ?_) h.2
        · rw [besselFrame_top] at h'
          obtain ⟨k, hk⟩ | ⟨b, -, hk⟩ := hx₂ <;> simp [← h', Shape.indexX₀] at hk
        · rw [besselFrame_castSucc] at h'
          obtain ⟨k, hk⟩ | ⟨b', -, hk⟩ := hx₂ <;> simp [← h', Shape.indexX₀] at hk
      · simp only [Subtype.coind, Subtype.mk.injEq, Sum.elim_inr, Sum.elim_inl,
          Prod.mk.injEq, frame] at h
        exfalso
        refine j₂.lastCases (fun h' ↦ ?_) (fun b h' ↦ ?_) h.2.symm
        · rw [besselFrame_top] at h'
          obtain ⟨k, hk⟩ | ⟨b, -, hk⟩ := hx₁ <;> simp [← h', Shape.indexX₀] at hk
        · rw [besselFrame_castSucc] at h'
          obtain ⟨k, hk⟩ | ⟨b', -, hk⟩ := hx₁ <;> simp [← h', Shape.indexX₀] at hk
      · simp only [Subtype.coind, Subtype.mk.injEq, Sum.elim_inr] at h
        exact congrArg Sum.inr (Subtype.ext h)
    · -- A free position of 𝖴 has its column in the frame or is free for 𝖴⁰.
      rintro ⟨⟨a, i⟩, hi⟩
      obtain b | (k | ⟨_⟩) | b := i
      · exact ⟨.inl ⟨⟨a.castSucc, b.castSucc⟩, by simpa only [IsFreeEntry, Fin.lt_def,
            Fin.val_castSucc] using hi⟩,
          Subtype.ext (Prod.ext (by simp only [Subtype.coind, Sum.elim_inl, frame,
            Fin.castPred_castSucc]) (besselFrame_castSucc b))⟩
      · exact ⟨.inr ⟨(a, 𝔰.indexX₀ k), Or.inl ⟨k, rfl⟩⟩, rfl⟩
      · exact ⟨.inl ⟨⟨a.castSucc, 𝔰.top⟩, Fin.castSucc_lt_last a⟩,
          Subtype.ext (Prod.ext (by simp only [Subtype.coind, Sum.elim_inl, frame,
            Fin.castPred_castSucc]) besselFrame_top)⟩
      · exact ⟨.inr ⟨(a, eStar b), Or.inr ⟨b, hi, rfl⟩⟩, rfl⟩
  let idx := Equiv.ofBijective _ h_bij
  let splitEntries : (Subtype (IsFreeEntry (𝔰 := 𝔰)) → ℂ) ≃ᵐ
      UpperEntries 𝔰.n × (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) idx).symm.trans (.sumPiEquivProdPi _)
  have h_split : MeasurePreserving splitEntries :=
    (volume_measurePreserving_sumPiEquivProdPi _).comp
      (volume_measurePreserving_piCongrLeft _ idx).symm
  refine ⟨(splitEntries.prodCongr (.refl _)).trans .prodAssoc,
    volume_preserving_prodAssoc.comp (h_split.prod (.id _)), fun M ↦ ?_⟩
  refine Prod.ext (funext fun y ↦ ?_) rfl
  change M (.inl (frame y).1) (frame y).2 = M (𝔰.besselFrame y.val.1) (𝔰.besselFrame y.val.2)
  rw [← besselFrame_castSucc, castSucc_castPred]

open scoped Classical in
/-- Let 𝖴 be the Bessel unipotent group of G₁ (`New.Shape.Form.besselU` for
`New.Shape.middleGram 1`). Its elements are the isometries of the hermitian form made of ϱ
hyperbolic planes (basis e_a, e*_a), the standard positive form on κ and a vector z with
h(z, z) = −1, that are block upper unitriangular in the basis e_0, …, e_{ϱ-1}, x_i, z,
e*_{ϱ-1}, …, e*_0. The free-entry coordinates (`New.RealPlace.freeEntries` at
`New.RealPlace.IsFreeEntry`) carry `New.Shape.besselHaar` on 𝖴 to Lebesgue measure. These
coordinates are the complex entries in row e_a and column e_b or e*_b with b > a, or any middle
column x_i or z, together with the imaginary parts of the entries at (e_a, e*_a). -/
theorem measurePreserving_freeEntries_besselHaar :
    MeasurePreserving (fun u : (𝔰.middleGram (1 : ℂ)).besselU ↦
      freeEntries IsFreeEntry (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) 𝔰.besselHaar := by
  -- `besselHaar` is the image of a product measure under `(x, u) ↦ u * liftUnitriangular x`.
  -- `regroup` sends the free entries of a matrix to its frame entries above the diagonal and its
  -- free entries for 𝖴⁰, and preserves volume.
  obtain ⟨regroup, h_regroup, h_apply⟩ := exists_measurableEquiv_freeEntries_eq_prod (𝔰 := 𝔰)
  let coord (x : UpperEntries 𝔰.n) (u : (𝔰.middleGram 1).besselU0) :=
    freeEntries IsFreeEntry₀ (u.val * liftUnitriangular x).val.val
  have h_fibre (x : UpperEntries 𝔰.n) : 𝔰.besselHaar₀.map (coord x) = volume := by
    -- In the coordinates of 𝖴⁰, right translation by `liftUnitriangular x` is a volume preserving
    -- `T`.
    obtain ⟨T, hT, hT_act⟩ := exists_measurePreserving_freeEntries mem_besselU0_iff_apply
      isFreeEntry₀_iff_level (liftUnitriangular_mem_besselU x)
    exact ((hT.comp measurePreserving_freeEntries_besselHaar₀).congr (by fun_prop)
      (.of_forall fun u ↦ (hT_act u u.property).symm)).map_eq
  have h_skew : MeasurePreserving (fun q ↦ (q.1, coord q.1 q.2)) (volume.prod 𝔰.besselHaar₀) :=
    .skew_product (.id _) (by fun_prop) (.of_forall h_fibre)
  let entries (q : UpperEntries 𝔰.n × (𝔰.middleGram 1).besselU0) :=
    freeEntries IsFreeEntry (q.2.val * liftUnitriangular q.1).val.val
  have h_eq (q) : (q.1, coord q.1 q.2) = regroup (entries q) := by
    rw [h_apply]
    refine Prod.ext (funext fun y ↦ ?_) rfl
    -- The frame block of `u * liftUnitriangular x` is that of `liftUnitriangular x`, whose entries
    -- above the diagonal are `x`.
    change q.1 y = frameMatrix (q.2.val * liftUnitriangular q.1) y.val.1 y.val.2
    rw [frameMatrix_mul (liftUnitriangular_mem_besselU q.1)]
    simp [mem_besselU0_iff.1, unitriangularMatrix, y.property]
  have h_entries : MeasurePreserving entries (volume.prod 𝔰.besselHaar₀) :=
    h_regroup.comp_left_iff.1 (h_skew.congr (by fun_prop) (.of_forall h_eq))
  exact .map_of_comp h_entries (by fun_prop) (by fun_prop)

/-- `New.Shape.besselHaar` is a two-sided Haar measure on 𝖴 with a cutoff for the action on G₁, in
the sense of `New.RealPlace.IsUnimodularHaar`. -/
instance : IsUnimodularHaar 𝔰.besselHaar :=
  .of_freeEntries mem_besselU isFreeEntry_iff_level besselS_le_normalizer_besselU le_rfl
    injective_freeEntries_besselU measurePreserving_freeEntries_besselHaar

/-!
### Balls in 𝖴⁰ and tubes along 𝖴⁰

Write e, x, e* for the rows of basis vectors (e_a), (x_i), (e*_a); there are ϱ = n − 1 vectors e_a
and k = |κ| vectors x_i. An element of 𝖴⁰ acts like an Eichler map with matrix entries: it is given
by a k×ϱ matrix ω and a ϱ×ϱ matrix μ with μ + μᴴ = ωᴴ ω. The inverse of (ω, μ) is (−ω, μᴴ), so the
balls are symmetric.
-/

/-- The matrix of the Eichler map of a pair (ω, μ). It sends e* to e* − x ω − e μ and x to
x + e ωᴴ, and it fixes the frame e_0, …, e_{ϱ-1}, z. -/
def eichlerMatrix (ω : Matrix 𝔰.κ (Fin 𝔰.ϱ) ℂ) (μ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
  1 + 𝔰.isotropicCols * ωᴴ * 𝔰.definiteColsᴴ - 𝔰.definiteCols * ω * 𝔰.dualColsᴴ -
    𝔰.isotropicCols * μ * 𝔰.dualColsᴴ

/-- Minus the block of u in the rows x_i and the columns e*_a. For u in 𝖴⁰ this is the matrix ω in
u e* = e* − x ω − e μ; its columns are vectors of the span X₀ of the x_i. -/
def eichlerVectors (u : 𝔰.G₁) : Matrix 𝔰.κ (Fin 𝔰.ϱ) ℂ :=
  -(𝔰.definiteColsᴴ * u.val.val * 𝔰.dualCols)

/-- Minus the block of u in the rows e_a and the columns e*_b. For u in 𝖴⁰ this is the matrix μ in
u e* = e* − x ω − e μ. -/
def eichlerScalars (u : 𝔰.G₁) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ :=
  -(𝔰.isotropicColsᴴ * u.val.val * 𝔰.dualCols)

/-- The Eichler vector parameter assignment map is continuous. -/
@[fun_prop]
lemma continuous_eichlerVectors : Continuous (eichlerVectors (𝔰 := 𝔰)) := by
  fun_prop [eichlerVectors]

/-- The Eichler scalar parameter assignment map is continuous. -/
@[fun_prop]
lemma continuous_eichlerScalars : Continuous (eichlerScalars (𝔰 := 𝔰)) := by
  fun_prop [eichlerScalars]

/-- An element of 𝖴⁰ is the Eichler map of its pair (ω, μ). -/
lemma coe_eq_eichlerMatrix_of_mem_besselU0 {u : 𝔰.G₁} (hu : u ∈ besselU0) :
    u.val.val = eichlerMatrix (eichlerVectors u) (eichlerScalars u) := by
  refine (TauCeti.besselEichler_besselOmega_besselMu (ϱ := 𝔰.ϱ) (κ := 𝔰.κ) (N := (1 : ℂ))
    isRegular_one.left (mem_besselU0_iff_tauCeti.1 hu)).symm.trans ?_
  ext (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) <;>
    simp [eichlerMatrix, eichlerVectors, eichlerScalars, Matrix.besselEichler_def, inclMatrix,
      Matrix.mul_apply, Matrix.one_apply, toTauCetiG₁]

/-- The ball of radius ρ in 𝖴⁰, in which ω has degree one and μ degree two: ‖ω‖ ≤ ρ and ‖μ‖ ≤ ρ²,
in the operator norm. -/
def homogeneousBall (ρ : ℝ) : Set (𝔰.middleGram (1 : ℂ)).besselU0 :=
  {u : besselU0 (T := 𝔰.middleGram (1 : ℂ)) |
    ‖eichlerVectors (u : 𝔰.G₁)‖ ≤ ρ ∧ ‖eichlerScalars (u : 𝔰.G₁)‖ ≤ ρ ^ 2}

/-- The homogeneous ball of radius `ρ` is closed in the topology. -/
lemma isClosed_homogeneousBall (ρ : ℝ) : IsClosed (homogeneousBall (𝔰 := 𝔰) ρ) := by
  apply IsClosed.and <;> exact isClosed_le (by fun_prop) continuous_const

/-- On the ball of radius ρ the operator norm is at most (1 + ρ)². -/
lemma norm_le_of_mem_homogeneousBall {ρ : ℝ} {u : (𝔰.middleGram (1 : ℂ)).besselU0}
    (hu : u ∈ homogeneousBall ρ) : ‖(u : 𝔰.G₁).val.val‖ ≤ (1 + ρ) ^ 2 := by
  obtain ⟨hu_ω, hu_μ⟩ := hu
  -- In the Eichler form of `u` the four terms have norms at most `1`, `‖ω‖`, `‖ω‖` and `‖μ‖`.
  have h_block {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      {e : m → 𝔰.BesselIndex} {e' : n → 𝔰.BesselIndex} (he : Injective e) (he' : Injective e')
      (A : Matrix m n ℂ) : ‖inclMatrix ℂ e * A * (inclMatrix ℂ e')ᴴ‖ ≤ ‖A‖ := by
    grw [l2_opNorm_mul, l2_opNorm_mul, l2_opNorm_conjTranspose, norm_inclMatrix_le_one he,
      norm_inclMatrix_le_one he', one_mul, mul_one]
  have h_definite : Injective 𝔰.indexX₀ := by simp [Injective]
  have h_dual : Injective (eStar : Fin 𝔰.ϱ → 𝔰.BesselIndex) := by simp [Injective]
  calc ‖u.val.val.val‖
      ≤ 1 + ‖(eichlerVectors u.val)ᴴ‖ + ‖eichlerVectors u.val‖ + ‖eichlerScalars u.val‖ := by
        grw [coe_eq_eichlerMatrix_of_mem_besselU0 u.property, eichlerMatrix, norm_sub_le,
          norm_sub_le, norm_add_le, norm_one, h_block Sum.inl_injective h_definite,
          h_block h_definite h_dual, h_block Sum.inl_injective h_dual]
    _ ≤ 1 + ρ + ρ + ρ ^ 2 := by grw [l2_opNorm_conjTranspose, hu_ω, hu_μ]
    _ = (1 + ρ) ^ 2 := by ring

lemma isCompact_homogeneousBall (ρ : ℝ) : IsCompact (homogeneousBall (𝔰 := 𝔰) ρ) :=
  .of_isClosed_subset ((isCompact_U_norm_le ((1 + ρ) ^ 2)).preimage_val
    (isClosed_of_entries_eq_one mem_besselU0_iff_apply)) (isClosed_homogeneousBall ρ)
    fun _ ↦ norm_le_of_mem_homogeneousBall

/-- `B` is a tube of size `T` along 𝖴⁰ with base `Ω`: a compact set in G₁ of norm at most `T ^ 10`
that contains the `Ω`-translates of the elements of norm at most `T` and meets every orbit of 𝖴⁰ in
measure at most three times that of `Ω`. The measure is `New.Shape.besselHaar₀`, and norms are
operator norms of matrices. -/
structure IsTube (T : ℝ) (B : Set 𝔰.G₁) (Ω : Set (𝔰.middleGram (1 : ℂ)).besselU0) : Prop where
  /-- The tube is compact. -/
  isCompact : IsCompact B
  /-- The base is measurable. -/
  measurableSet : MeasurableSet Ω
  /-- The base has nonzero measure. -/
  measure_ne_zero : 𝔰.besselHaar₀ Ω ≠ 0
  /-- The base has finite measure. -/
  measure_ne_top : 𝔰.besselHaar₀ Ω ≠ ∞
  /-- The elements of the tube have norm at most `T ^ 10`. -/
  norm_le : ∀ y ∈ B, ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ T ^ 10
  /-- The tube contains `u * y` for `u` in the base and `y` of norm at most `T`. -/
  mul_mem : ∀ u ∈ Ω, ∀ y : 𝔰.G₁,
    ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ T → (u : 𝔰.G₁) * y ∈ B
  /-- For each `y`, the `u` in 𝖴⁰ with `u * y` in the tube have measure at most three times that
  of the base. -/
  measure_slice_le : ∀ y : 𝔰.G₁,
    𝔰.besselHaar₀ {u : (𝔰.middleGram (1 : ℂ)).besselU0 | (u : 𝔰.G₁) * y ∈ B} ≤
      3 * 𝔰.besselHaar₀ Ω

/-- Let `B` be a tube of size `T` along 𝖴⁰ with base `Ω` (`New.RealPlace.IsTube`). For every y in
G₁, the `New.Shape.besselHaar₀`-measure of {u ∈ 𝖴⁰ : u·y ∈ B}, written as the integral of the
indicator of `B`, is at most 3 times the measure of `Ω`. -/
lemma IsTube.lintegral_indicator_le {T : ℝ} {B : Set 𝔰.G₁}
    {Ω : Set (𝔰.middleGram (1 : ℂ)).besselU0} (h_tube : IsTube T B Ω) (y : 𝔰.G₁) :
    ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU0, B.indicator 1 ((u : 𝔰.G₁) * y) ∂𝔰.besselHaar₀ ≤
      3 * 𝔰.besselHaar₀ Ω :=
  (lintegral_indicator_one_le _).trans (h_tube.measure_slice_le y)

/-- Tubes exist. If `T ≥ 8 r`, where r is the number of basis indices of `𝔰.G₁`, then there are a
set `B` in the unitary group G₁ and a set `Ω` in 𝖴⁰ (the elements of the Bessel unipotent group
fixing each frame vector) with the following properties. `B` is compact, its elements have operator
norm at most `T ^ 10`, and it contains the `Ω`-translates of the elements of norm at most `T`. It
also meets every 𝖴⁰-orbit in `New.Shape.besselHaar₀`-measure at most three times that of `Ω`. -/
theorem exists_tube {T : ℝ} (hT : 8 * 𝔰.r ≤ T) :
    ∃ (B : Set 𝔰.G₁) (Ω : Set (𝔰.middleGram (1 : ℂ)).besselU0), IsTube T B Ω := by
  obtain ⟨B, Ω, h⟩ := TauCeti.exists_isBesselTube (ϱ := 𝔰.ϱ) (κ := 𝔰.κ) (T := T) (by linarith)
  have : LocallyCompactSpace (TauCeti.besselU0 𝔰.ϱ (TauCeti.middleGram (κ := 𝔰.κ) (1 : ℂ))) :=
    (Matrix.isClosed_besselU0 _).isClosedEmbedding_subtypeVal.locallyCompactSpace
  -- By Haar uniqueness on `𝖴⁰`, `besselHaar₀` is a positive multiple of `TauCeti.besselU0Volume`.
  let μ₁ := 𝔰.besselHaar₀.map toTauCetiBesselU0
  let μ₂ := TauCeti.besselU0Volume 𝔰.ϱ 𝔰.κ 1
  have : μ₁.IsHaarMeasure := toTauCetiBesselU0.isHaarMeasure_map 𝔰.besselHaar₀
  have hc (s) : 𝔰.besselHaar₀ (toTauCetiBesselU0 ⁻¹' s) = haarScalarFactor μ₁ μ₂ * μ₂ s :=
    ((toTauCetiBesselU0.toHomeomorph.measurableEmbedding.map_apply 𝔰.besselHaar₀ s).symm.trans
      (congrArg (· s) (isMulLeftInvariant_eq_smul μ₁ μ₂))).trans
      (by rw [smul_apply, ENNReal.smul_def, smul_eq_mul])
  refine ⟨toTauCetiG₁ ⁻¹' B, toTauCetiBesselU0 ⁻¹' Ω,
    { isCompact := toTauCetiG₁.toHomeomorph.isCompact_preimage.2 h.isCompact
      measurableSet := h.measurableSet.preimage toTauCetiBesselU0.continuous.measurable
      measure_ne_zero := by
        rw [hc]
        exact mul_ne_zero (coe_ne_zero.2 (haarScalarFactor_pos_of_isHaarMeasure μ₁ μ₂).ne')
          h.measure_pos.ne'
      measure_ne_top := by rw [hc]; exact mul_ne_top coe_ne_top h.measure_lt_top.ne
      norm_le := fun y hy ↦ h.norm_le (toTauCetiG₁ y) hy
      mul_mem := fun u hu y hy ↦ h.mul_mem (toTauCetiBesselU0 u) hu (toTauCetiG₁ y) hy
      measure_slice_le := fun y ↦ by
        change 𝔰.besselHaar₀ (toTauCetiBesselU0 ⁻¹' {u : _ |
          (u : unitaryGroupOf _) * toTauCetiG₁ y ∈ B}) ≤ _
        rw [hc, hc, mul_left_comm]
        exact mul_le_mul_right (h.measure_slice_le (toTauCetiG₁ y)) _ }⟩

end New.RealPlace

end UnipotentMeasure

/-! ## σ-finiteness of Haar measures on G₁ -/

section RealMeasures

open MeasureTheory

/-- A Haar measure on `New.Shape.G₁` is σ-finite. -/
instance New.sigmaFinite_G₁ {𝔰 : Shape} {μ : Measure 𝔰.G₁} [μ.IsHaarMeasure] : SigmaFinite μ :=
  inferInstance

end RealMeasures
