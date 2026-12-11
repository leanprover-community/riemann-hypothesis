module

import TauCeti.GroupTheory.Index.Pi
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.Matrix
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.Topology.Instances.Matrix
public import Lib.General.LinearAlgebra.IntegralLattices

/-!
# Pushforward of Haar measures, the modulus of GL_n and the generalised index

This file compares Haar measures under pushforward and computes the factors by which maps scale
them. Mathlib's `distribHaarChar A g` is the factor by which `g` scales Haar measure on the additive
group `A`. For a unit `a`, `New.genIndex a` is the inverse of this factor for multiplication by `a`.
For a pair `R ⊆ A` with `New.IsAdelic R`, the indices of column lattices are expressed through
`genIndex` of determinants.

## Main definitions and results

* `New.measure_smul_map_restrict_eq_smul_inv`: the pushforward under a homomorphism of a
  bi-invariant measure restricted to a set `O`, compared with a left invariant measure on the
  target. The condition on `O` is `New.HasStableLifts`.
* `New.inv_distribHaarChar_eq_relIndex_div`: the inverse of the scaling factor is a ratio of
  relative indices of compact open subgroups.
* `New.genIndex`: the generalised index of `a : R`, for a unit the inverse of the factor by which
  `a` scales Haar measure on `R`, and `0` otherwise. Let `O` be a compact open subring and `a ∈ O`
  a unit of `R`. Then it is the cardinality of `O / a O` (`New.genIndex_eq_card`).
* `New.inv_distribHaarChar_GL_eq_genIndex_det`: `g : GL n R` scales Haar measure on `n → R` as
  `det g` does on `R`, if `R` has a compact open subring with the property `New.IsValuationPair`.
* `New.submoduleIndex_colLattice_div`: the ratio of the two indices between the column lattice of
  an invertible matrix and the standard lattice is `genIndex` of the determinant.
* `New.submoduleIndex_colLattice_intVectors`: if the matrix has entries in `R`, the index of its
  column lattice in the standard lattice is `genIndex` of the determinant.

Notions from other files:
* `New.IsValuationPair O`: any two elements `a`, `b` of the ambient ring are `O`-multiples of
  `(1 - e) a + e b` for some idempotent `e` of the subring `O`.
* `New.IsAdelic R`: the subring `R` of `A` is open, compact, stable under `star` and satisfies
  `New.IsValuationPair`, with further properties that are not used here.
-/

@[expose] public section

/-!
## Units along non-unital ring maps

`New.unitsMapNonUnital` maps units along a ring map that need not preserve 1.
-/

section NonUnitalUnits

/-- For a ring homomorphism `f : K → R` that need not preserve `1`, the homomorphism of unit groups
`x ↦ 1 + f (x - 1)`. -/
@[simps! apply_val]
def New.unitsMapNonUnital {K R : Type*} [Ring K] [Ring R] (f : K →ₙ+* R) : Kˣ →* Rˣ :=
  Units.map
    { toFun (x : K) := 1 + f (x - 1)
      map_one' := by simp
      -- with `a = x - 1` and `b = y - 1`: `(1 + f a) (1 + f b) = 1 + f (a + b + a b)`
      map_mul' := by noncomm_ring [← map_mul, ← map_add, implies_true] }

end NonUnitalUnits

/-! ## Haar pushforwards and the modulus of a matrix -/

section HaarModulus

open MeasureTheory Measure Set Pointwise ENNReal Function AddSubgroup

namespace New

section Invariant

variable {Z G : Type _} [Group Z] [MeasurableSpace Z] [MeasurableMul Z]

/-- Let `ζ` be a right invariant measure on a group `Z`. If `E` is empty or some right translate of
`E` lies in `K`, then `ζ E ≤ ζ K`. -/
@[to_additive]
lemma measure_le_of_div_mem {ζ : Measure Z} [IsMulRightInvariant ζ] {E K : Set Z}
    (h_transl : ∀ y ∈ E, ∃ g : Z, ∀ z ∈ E, z / g ∈ K) : ζ E ≤ ζ K := by
  obtain rfl | ⟨y, hy⟩ := E.eq_empty_or_nonempty
  · simp
  obtain ⟨g, hg⟩ := h_transl y hy
  calc ζ E ≤ ζ ((fun z : Z ↦ z / g) ⁻¹' K) := measure_mono hg
    _ ≤ ζ K := (measurePreserving_div_right ζ g).measure_preimage_le K

variable [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

/-- Every `h : G` has a preimage `g` under `π` whose left and right translations preserve the
set `O`. -/
@[to_additive HasAddStableLifts /-- Every `h : G` has a preimage `g` under `π` whose left and right
translations preserve the set `O`. -/]
def HasStableLifts (π : Z →* G) (O : Set Z) : Prop :=
  ∀ h : G, ∃ g : Z, π g = h ∧ (∀ x : Z, g * x ∈ O ↔ x ∈ O) ∧ ∀ x : Z, x * g ∈ O ↔ x ∈ O

variable (μ : Measure Z) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

/-- Let `μ` be a bi-invariant measure on `Z`, `π : Z →* G` measurable, and `O` a measurable set
preserved by the translations by suitable lifts of the elements of `G` (`New.HasStableLifts`). Then
the pushforward of `μ.restrict O` gives every two-sided translate of a measurable set `S` the
measure `μ (π ⁻¹' S ∩ O)`. -/
@[to_additive]
lemma map_restrict_apply_preimage_mul_mul {π : Z →* G} (hπ : Measurable π) {O : Set Z}
    (hO : MeasurableSet O) (h_lift : HasStableLifts π O) (a b : G) {S : Set G}
    (hS : MeasurableSet S) :
    (μ.restrict O).map π ((fun x : G ↦ a * x * b) ⁻¹' S) = μ (π ⁻¹' S ∩ O) := by
  -- Translate by lifts `g` of `a` and `g'` of `b`, which preserve `O` and `μ`.
  obtain ⟨g, rfl, hg_left, -⟩ := h_lift a
  obtain ⟨g', rfl, -, hg'_right⟩ := h_lift b
  have h_set : π ⁻¹' ((fun x : G ↦ π g * x * π g') ⁻¹' S) ∩ O =
      (fun z : Z ↦ g * z) ⁻¹' ((fun z : Z ↦ z * g') ⁻¹' (π ⁻¹' S ∩ O)) := by
    ext z
    simp [hg_left, hg'_right]
  rw [map_apply hπ (by measurability), restrict_apply' hO, h_set, measure_preimage_mul,
    measure_preimage_mul_right]

/-- Let `μ` be a bi-invariant measure on `Z`, `π : Z →* G` measurable, and `O` a measurable set
with `New.HasStableLifts π O`. Then the pushforward of `μ.restrict O` is left invariant. -/
@[to_additive]
lemma isMulLeftInvariant_map_restrict {π : Z →* G} (hπ : Measurable π) {O : Set Z}
    (hO : MeasurableSet O) (h_lift : HasStableLifts π O) :
    ((μ.restrict O).map π).IsMulLeftInvariant := by
  refine (forall_measure_preimage_mul_iff _).1 fun a S hS ↦ ?_
  rw [map_apply hπ hS, restrict_apply' hO]
  simpa using map_restrict_apply_preimage_mul_mul μ hπ hO h_lift a 1 hS

variable [MeasurableInv G] [SFinite μ] (η : Measure G) [SFinite η] [η.IsMulLeftInvariant]

/-- Let `μ` be an s-finite bi-invariant measure on `Z`, `η` an s-finite left invariant measure on
`G`, `π : Z →* G` measurable, `O` a measurable set with `New.HasStableLifts π O`, and `K`
measurable in `G`. Then `η K` times the pushforward of `μ.restrict O` equals `μ (π ⁻¹' K ∩ O)`
times `η.inv`, the image of `η` under inversion. -/
@[to_additive measure_smul_map_restrict_eq_smul_neg]
lemma measure_smul_map_restrict_eq_smul_inv {π : Z →* G} (hπ : Measurable π) {O : Set Z}
    (hO : MeasurableSet O) (h_lift : HasStableLifts π O) {K : Set G} (hK : MeasurableSet K) :
    η K • (μ.restrict O).map π = μ (π ⁻¹' K ∩ O) • η.inv := by
  -- The pushforward `ν` is left invariant and gives all right translates of `K` the same measure.
  set ν : Measure G := (μ.restrict O).map π
  have h_left : ν.IsMulLeftInvariant := isMulLeftInvariant_map_restrict μ hπ hO h_lift
  have h_right (x : G) : ν ((fun z : G ↦ z * x) ⁻¹' K) = μ (π ⁻¹' K ∩ O) := by
    simpa using map_restrict_apply_preimage_mul_mul μ hπ hO h_lift 1 x hK
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have h_int : η K * ∫⁻ y, f y ∂ν = ∫⁻ x, ν ((fun z : G ↦ z * x) ⁻¹' K) * f x⁻¹ ∂η :=
    measure_mul_lintegral_eq η ν hK f hf
  simpa (disch := fun_prop) [Measure.inv, lintegral_map, h_right] using h_int

/-- Let `μ` be an s-finite bi-invariant measure on `Z`, `η` an s-finite left invariant measure on
`G`, `π : Z →* G` measurable, `O` a measurable set with `New.HasStableLifts π O`, and `K`
measurable in `G`. Then `μ (π ⁻¹' K ∩ O)` times `η.inv`, the image of `η` under inversion, is left
invariant. -/
lemma isMulLeftInvariant_measure_smul_inv {π : Z →* G} (hπ : Measurable π) {O : Set Z}
    (hO : MeasurableSet O) (h_lift : HasStableLifts π O) {K : Set G} (hK : MeasurableSet K) :
    (μ (π ⁻¹' K ∩ O) • η.inv).IsMulLeftInvariant := by
  rw [← measure_smul_map_restrict_eq_smul_inv μ η hπ hO h_lift hK]
  have := isMulLeftInvariant_map_restrict μ hπ hO h_lift
  infer_instance

end Invariant

section ScalingFactor

variable {A B G : Type _} [Group G] [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [AddGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [DistribMulAction G A] [ContinuousConstSMul G A] [PolishSpace A]

omit [PolishSpace A] in
/-- Let `G` act by continuous additive automorphisms on a locally compact abelian group `A`,
and let `L` be a compact open subgroup. Then the inverse of `distribHaarChar A g`, the factor by
which `g` scales Haar measure, is `[L : gL ∩ L] / [gL : gL ∩ L]`. -/
lemma inv_distribHaarChar_eq_relIndex_div (L : AddSubgroup A) (hL_open : IsOpen (L : Set A))
    (hL_compact : IsCompact (L : Set A)) (g : G) :
    (distribHaarChar A g : ℝ)⁻¹ = ((g • L).relIndex L : ℝ) / (L.relIndex (g • L) : ℝ) := by
  borelize A
  let μ : Measure A := addHaar
  -- The open subgroups and their intersection are measurable without a separation assumption.
  have h_index {H K : AddSubgroup A} (hK : IsCompact (K : Set A))
      (hK_open : IsOpen (K : Set A)) (hH : IsOpen (H : Set A)) :
      H.relIndex K * (μ ((H : Set A) ∩ K)).toReal = (μ (K : Set A)).toReal := by
    have : (H ⊓ K).IsFiniteRelIndex K :=
      ⟨(inf_relIndex_right H K).symm ▸ hK.relIndex_ne_zero_add hH⟩
    rw [← inf_relIndex_right H K]
    have h_mul := AddSubgroup.relIndex_mul_measure_of_le (H := H ⊓ K) (K := K) inf_le_right
      hK_open.measurableSet (hH.measurableSet.inter hK_open.measurableSet) μ
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, AddSubgroup.coe_inf] using
      congrArg ENNReal.toReal h_mul
  have h_smul_open := hL_open.smul g
  have h_L : (g • L).relIndex L * (μ ((g • L : AddSubgroup A) ∩ L)).toReal =
      (μ (L : Set A)).toReal := h_index hL_compact hL_open h_smul_open
  have h_scale := congrArg ENNReal.toReal (distribHaarChar_mul μ g (L : Set A))
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h_scale
  have h_gL : L.relIndex (g • L) * (μ ((g • L : AddSubgroup A) ∩ L)).toReal =
      distribHaarChar A g * (μ (L : Set A)).toReal := by
    rw [h_scale]
    simpa only [inter_comm, AddSubgroup.coe_pointwise_smul] using
      h_index (K := g • L) (hL_compact.smul g) h_smul_open hL_open
  have h_pos : 0 < (μ (L : Set A)).toReal :=
    toReal_pos (hL_open.measure_ne_zero μ ⟨0, L.zero_mem⟩) hL_compact.measure_ne_top
  -- Divide `h_L` by `h_gL`: the measures cancel.
  rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul (h_L.trans_ne h_pos.ne')), h_L, h_gL, mul_comm,
    div_mul_cancel_left₀ h_pos.ne']

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace A] [BorelSpace A]

/-- Let `e : B → A` be an isomorphism of topological groups, with `A` Polish, locally compact and
abelian, and let `e ∘ φ = ψ ∘ e` with `ψ` measurable. If `ψ` pushes a Haar measure `ν` on `A` to
`c • ν`, then `φ` pushes every Haar measure `μ` on `B` to `c • μ`. -/
lemma map_addHaar_eq_smul_of_semiconj (μ : Measure B) [μ.IsAddHaarMeasure] {ν : Measure A}
    [ν.IsAddHaarMeasure] (e : B ≃ₜ+ A) {ψ : A → A} {φ : B → B}
    (h_semiconj : ∀ x : B, e (φ x) = ψ (e x)) (hψ : Measurable ψ) {c : ℝ≥0∞}
    (hν : ν.map ψ = c • ν) : μ.map φ = c • μ := by
  -- By uniqueness of Haar measure `μ.map e` is a multiple of `ν`; transport along `e.symm`.
  have h_unique : μ.map e = (μ.map e).addHaarScalarFactor ν • ν := isAddLeftInvariant_eq_smul _ _
  have h_map : (μ.map e).map ψ = c • μ.map e := by
    rw [h_unique, smul_comm c, ← hν]
    simp (disch := fun_prop) only [Measure.map_smul]
  have hφ : φ = e.symm ∘ ψ ∘ e := funext fun x ↦ by simp [← h_semiconj]
  calc μ.map φ = ((μ.map e).map ψ).map e.symm := by
        rw [hφ, Measure.map_map hψ (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    _ = c • (μ.map e).map e.symm := by simp (disch := fun_prop) only [h_map, Measure.map_smul]
    _ = c • μ := by simp (disch := fun_prop) [Measure.map_map, comp_def]

/-- `MeasureTheory.Measure.map_smul_eq_inv_distribHaarChar_smul` with the scalar written as
`ENNReal.ofReal` of a real number: `a : G` pushes a Haar measure `ν` on `A` forward to `ν`
divided by `distribHaarChar A a`, the factor by which `a` scales Haar measure. -/
lemma map_smul_eq_inv_distribHaarChar_smul {ν : Measure A} [ν.IsAddHaarMeasure] (a : G) :
    ν.map (fun x : A ↦ a • x) = ENNReal.ofReal (distribHaarChar A a : ℝ)⁻¹ • ν := by
  rw [MeasureTheory.Measure.map_smul_eq_inv_distribHaarChar_smul, ← NNReal.coe_inv,
    ofReal_coe_nnreal, ENNReal.smul_def]

end ScalingFactor

variable {n R : Type _} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [LocallyCompactSpace R]

/-- Each invertible matrix acts continuously on vectors. -/
instance : ContinuousConstSMul (GL n R) (n → R) := inferInstance

/-- The generalised index of `a : R`, as a real number. For a unit `a` it is the inverse of the
factor by which multiplication by `a` scales Haar measure on `R`; for a non-unit it is `0`. -/
noncomputable def genIndex : MulChar R ℝ :=
  MulChar.ofUnitHom (NNReal.toRealHom.toMonoidHom.comp (distribHaarChar R)).toHomUnits⁻¹

/-- The generalised index `genIndex a` of a unit `a` is the inverse Haar scaling factor. -/
lemma genIndex_eq_inv_distribHaarChar (a : Rˣ) :
    genIndex (a : R) = (distribHaarChar R a : ℝ)⁻¹ := by simp [genIndex]

/-- The generalised index `genIndex (a : R)` of a unit `a : Rˣ` is positive. -/
lemma genIndex_pos (a : Rˣ) : 0 < genIndex (a : R) := by simp [genIndex, distribHaarChar_pos]

/-- Let `L` be a compact open additive subgroup of `R` and `u` a unit. The generalised index
`genIndex u` is the quotient of indices `[L : uL ∩ L] / [uL : uL ∩ L]`. -/
lemma genIndex_eq_relIndex_div (L : AddSubgroup R) (hL_open : IsOpen (L : Set R))
    (hL_compact : IsCompact (L : Set R)) (u : Rˣ) :
    genIndex (u : R) = ((u • L).relIndex L : ℝ) / (L.relIndex (u • L) : ℝ) := by
  exact (genIndex_eq_inv_distribHaarChar u).trans
    (inv_distribHaarChar_eq_relIndex_div L hL_open hL_compact u)

/-! ### The generalised index for a compact open subring -/

variable {O : Subring R}

/-- Let `O` be a compact open subring of `R`. For `a ∈ O` that is a unit of `R`, the generalised
index `genIndex a` (the inverse of the factor by which `a` scales Haar measure on `R`) equals the
cardinality of the quotient ring of `O` by `a O`. -/
lemma genIndex_eq_card (hO_open : IsOpen (O : Set R)) (hO_compact : IsCompact (O : Set R))
    {a : R} (ha : a ∈ O) (h_unit : IsUnit a) :
    genIndex a = Nat.card (O ⧸ Ideal.span {(⟨a, ha⟩ : O)}) := by
  -- By `genIndex_eq_relIndex_div` the left side is `[O : a O ∩ O] / [a O : a O ∩ O]`.
  -- Since `a O ⊆ O`, the denominator is `1` and the numerator is the index of the ideal `(a)`.
  obtain ⟨u, rfl⟩ : ∃ u : Rˣ, u = a := h_unit
  let L : AddSubgroup R := O.toAddSubgroup
  have h_le : u • L ≤ L := by
    rintro _ ⟨r, hr, rfl⟩
    exact O.mul_mem ha hr
  have h_span : (Ideal.span {(⟨u, ha⟩ : O)}).toAddSubgroup = (u • L).addSubgroupOf L := by
    ext ⟨x, hx⟩
    suffices (∃ r ∈ O, r * u = x) ↔ ∃ r ∈ O, u * r = x by
      simpa [L, Ideal.mem_span_singleton', mem_addSubgroupOf, mem_smul_pointwise_iff_exists,
        Subtype.ext_iff, Units.smul_def]
    simp only [mul_comm]
  rw [genIndex_eq_relIndex_div L hO_open hO_compact u, relIndex_eq_one.2 h_le, Nat.cast_one,
    div_one, relIndex, ← h_span]
  exact congrArg _ (index_eq_card _)

/-- A group element preserves Haar measure when it and its inverse act through a compact submonoid.
The submonoid orbit of a compact neighbourhood of zero is a compact invariant neighbourhood. -/
private lemma distribHaarChar_eq_one_of_compact_submonoid
    {G M A : Type*} [Group G] [Monoid M] [TopologicalSpace M] [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [LocallyCompactSpace A] [MulAction M A] [ContinuousSMul M A]
    [DistribMulAction G A] [ContinuousConstSMul G A]
    (f : G → M) (h_action : ∀ (a : G) (x : A), a • x = f a • x)
    (S : Submonoid M) (hS : IsCompact (S : Set M))
    {u : G} (hu : f u ∈ S) (hu_inv : f u⁻¹ ∈ S) :
    distribHaarChar A u = 1 := by
  borelize A
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (0 : A)
  let L : Set A := (S : Set M) • K
  have hL : IsCompact L := hS.smul_set hK
  have hKL : K ⊆ L := fun x hx ↦ ⟨1, S.one_mem, x, hx, one_smul M x⟩
  have h_pos := (addHaar (G := A)).measure_pos_of_mem_nhds (Filter.mem_of_superset hKn hKL)
  have h_sub {a : G} (ha : f a ∈ S) : a • L ⊆ L := by
    rintro _ ⟨x, ⟨m, hm, y, hy, rfl⟩, rfl⟩
    refine ⟨f a * m, S.mul_mem ha hm, y, hy, ?_⟩
    change (f a * m) • y = a • (m • y)
    rw [mul_smul, h_action]
  have h_stab : u • L = L := by
    refine subset_antisymm (h_sub hu) fun x hx ↦ ?_
    exact ⟨u⁻¹ • x, h_sub hu_inv ⟨x, hx, rfl⟩, smul_inv_smul u x⟩
  refine distribHaarChar_eq_of_measure_smul_eq_mul h_pos.ne' hL.measure_ne_top ?_
  rw [h_stab]
  change addHaar L = 1 * addHaar L
  rw [one_mul]

/-- Let `O` be a compact subring of `R`. If `V` and its inverse have entries in `O`, then the
generalised index `genIndex (det V)` is `1`. -/
lemma genIndex_det_eq_one (hO_compact : IsCompact (O : Set R))
    {V : GL n R} (hV : V ∈ intGL n O) : genIndex V.val.det = 1 := by
  obtain ⟨U, rfl⟩ := hV
  let u := Units.map O.subtype.toMonoidHom U.det
  have h_det : (Matrix.GeneralLinearGroup.map O.subtype U).val.det = (u : R) :=
    (O.subtype.map_det U.val).symm
  have h_scale : distribHaarChar R u = 1 :=
    distribHaarChar_eq_one_of_compact_submonoid (fun a : Rˣ ↦ a.val)
      (fun _ _ ↦ rfl) O.toSubmonoid hO_compact (u := u)
      U.det.val.property U.det⁻¹.val.property
  rw [h_det, genIndex_eq_inv_distribHaarChar u, h_scale]
  norm_num

/-- Let `O` be a compact subring of `R`. A matrix `k` that has, like its inverse, entries in
`O` preserves Haar measure on `n → R`. -/
lemma distribHaarChar_eq_one_of_mem_intGL (hO_compact : IsCompact (O : Set R))
    {k : GL n R} (hk : k ∈ intGL n O) :
    distribHaarChar (n → R) k = 1 := by
  let φ : Matrix n n O →* Matrix n n R := O.subtype.mapMatrix.toMonoidHom
  let S : Submonoid (Matrix n n R) := MonoidHom.mrange φ
  let : CompactSpace O := isCompact_iff_compactSpace.mp hO_compact
  have hS : IsCompact (S : Set (Matrix n n R)) := isCompact_range (by
    change Continuous fun M : Matrix n n O ↦ M.map (fun x : O ↦ (x : R))
    fun_prop)
  let : ContinuousSMul (Matrix n n R) (n → R) := ⟨by
    change Continuous fun q : Matrix n n R × (n → R) ↦ q.1.mulVec q.2
    exact continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦ by
      change Continuous fun q : Matrix n n R × (n → R) ↦ q.1 i j * q.2 j
      fun_prop⟩
  obtain ⟨U, rfl⟩ := hk
  exact distribHaarChar_eq_one_of_compact_submonoid (fun a : GL n R ↦ a.val)
    (fun _ _ ↦ rfl) S hS
    ⟨U.val, rfl⟩ ⟨U⁻¹.val, rfl⟩

section

variable [PolishSpace R]

/-- The diagonal matrix `diagGL d` with unit entries `d i` scales Haar measure on `n → R` by the
product of the factors by which the `d i` scale Haar measure on `R`. -/
lemma distribHaarChar_diagGL (d : n → Rˣ) :
    distribHaarChar (n → R) (diagGL d) = ∏ i : n, distribHaarChar R (d i) := by
  have hd : diagGL d = TauCeti.diagGL d :=
    Units.ext ((coe_diagGL d).trans (TauCeti.diagGL_coe d).symm)
  simpa only [hd] using MeasureTheory.distribHaarChar_diagGL d

end

/-- The relative index of two finite products is the product of their coordinate indices. -/
private lemma relIndex_pi_univ {ι D : Type*} [Fintype ι] [AddGroup D]
    (H K : ι → AddSubgroup D) :
    (AddSubgroup.pi univ H).relIndex (AddSubgroup.pi univ K) =
      ∏ i, (H i).relIndex (K i) := by
  let f : (∀ i, K i) →+ (AddSubgroup.pi univ K) :=
    { toFun := fun v ↦ ⟨fun i ↦ v i, fun i _ ↦ (v i).property⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hf : Surjective f := fun v ↦
    ⟨fun i ↦ ⟨v.val i, v.property i (mem_univ i)⟩, Subtype.ext rfl⟩
  have h_comap :
      ((AddSubgroup.pi univ H).addSubgroupOf (AddSubgroup.pi univ K)).comap f =
        AddSubgroup.pi univ (fun i ↦ (H i).addSubgroupOf (K i)) := rfl
  rw [AddSubgroup.relIndex, ← AddSubgroup.index_comap_of_surjective _ hf, h_comap,
    TauCeti.addSubgroup_index_pi_univ]
  rfl

/-- On a product of compact open lattices, a diagonal matrix scales Haar measure by the product of
the coordinate factors. The reciprocal is the product of the relative-index ratios. -/
private lemma inv_distribHaarChar_diagGL_of_compactOpen (hO_open : IsOpen (O : Set R))
    (hO_compact : IsCompact (O : Set R)) (d : n → Rˣ) :
    (distribHaarChar (n → R) (diagGL d) : ℝ)⁻¹ = ∏ i, (distribHaarChar R (d i) : ℝ)⁻¹ := by
  let L := O.toAddSubgroup
  have h_lattice :
      (intVectors O n).toAddSubgroup = AddSubgroup.pi univ (fun _ : n ↦ L) := by
    ext x
    simp [L, intVectors, AddSubgroup.mem_pi]
  have h_diag : diagGL d • (intVectors O n).toAddSubgroup =
      AddSubgroup.pi univ (fun i ↦ d i • L) := by
    ext x
    change x ∈ diagGL d • (intVectors O n : Set (n → R)) ↔ _
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change (∀ i, ((diagGL d)⁻¹ • x) i ∈ L) ↔ _
    simp only [AddSubgroup.mem_pi, Set.mem_univ, true_implies]
    refine forall_congr' fun i ↦ ?_
    change ((diagGL d)⁻¹ • x) i ∈ (L : Set R) ↔ x i ∈ d i • (L : Set R)
    rw [Set.mem_smul_set_iff_inv_smul_mem, ← map_inv]
    change (Matrix.mulVec (diagGL d⁻¹).val x) i ∈ (L : Set R) ↔ _
    rw [coe_diagGL, Matrix.mulVec_diagonal]
    rfl
  rw [inv_distribHaarChar_eq_relIndex_div (intVectors O n).toAddSubgroup
    (isOpen_intVectors hO_open) (isCompact_pi_infinite fun _ ↦ hO_compact)]
  change ((diagGL d • (intVectors O n).toAddSubgroup).relIndex
      (intVectors O n).toAddSubgroup : ℝ) /
    ((intVectors O n).toAddSubgroup.relIndex
      (diagGL d • (intVectors O n).toAddSubgroup) : ℝ) = _
  rw [h_diag, h_lattice]
  simp_rw [inv_distribHaarChar_eq_relIndex_div L hO_open hO_compact, relIndex_pi_univ,
    Nat.cast_prod, Finset.prod_div_distrib]
  rfl

/-- Let `R` be a locally compact commutative ring with a compact open subring `O` satisfying
`New.IsValuationPair` (any `a b : R` are `O`-multiples of `(1 - e) a + e b` for an idempotent `e`
of `O`). Then `g : GL n R` scales Haar measure on `n → R` by the same factor as
`det g` scales Haar measure on `R`; the inverse of the latter factor is `genIndex (det g)`. -/
lemma inv_distribHaarChar_GL_eq_genIndex_det (hO_open : IsOpen (O : Set R))
    (hO_compact : IsCompact (O : Set R)) (hO_val : IsValuationPair O) (g : GL n R) :
    (distribHaarChar (n → R) g : ℝ)⁻¹ = genIndex g.val.det := by
  -- By Smith normal form `g = k * diagonal d * k'` with `k`, `k'` in `intGL n O`; both sides
  -- are multiplicative, trivial on `intGL n O`, and equal on diagonal matrices.
  obtain ⟨k, hk, k', hk', d, hg⟩ := hO_val.smith_normal_form g.val
  lift d to n → Rˣ using by simpa [hg] using g.det.isUnit
  obtain rfl : g = k * diagGL d * k' := Units.ext hg
  have h_left : (distribHaarChar (n → R) (k * diagGL d * k') : ℝ)⁻¹ =
      ∏ i : n, (distribHaarChar R (d i) : ℝ)⁻¹ := by
    simpa [distribHaarChar_eq_one_of_mem_intGL hO_compact, hk, hk'] using
      inv_distribHaarChar_diagGL_of_compactOpen hO_open hO_compact d
  have h_right : genIndex (k * diagGL d * k').val.det = ∏ i : n, genIndex (d i : R) := by
    simp [hg, genIndex_det_eq_one hO_compact, hk, hk']
  rw [h_left, h_right]
  simp [genIndex_eq_inv_distribHaarChar]

end New

end HaarModulus

/-!
## Integral matrices, the generalised index and indices of lattices

`New.genIndex a = [R : R ∩ a R] / [a R : R ∩ a R]` for a unit `a` of `A` and a pair `R ⊆ A` with
`New.IsAdelic R`.
`New.colLattice R M` is the `R`-span of the columns of `M`. `New.submoduleIndex L L'` is the index
of `L ⊓ L'` in `L'` (`0` if infinite). `New.IsIntMatrix R M` says that `M` has entries in `R`.

* `New.one_le_genIndex`, `New.genIndex_star`: the index is at least `1` on elements of `R` that are
  units of `A`, and it is invariant under `star`.
-/

section GeneralisedIndex

open Units AddSubgroup
open scoped Pointwise

namespace New

variable {A : Type*} [CommRing A] {R : Subring A} {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Integral matrices -/

/-- The determinant of an integral matrix over `R` lies in `R`. -/
lemma IsIntMatrix.det_mem {M : Matrix n n A} (hM : IsIntMatrix R M) : M.det ∈ R := by
  let N : Matrix n n R := fun i j ↦ ⟨M i j, hM i j⟩
  have h_det : N.det = M.det := R.subtype.map_det N
  simp [← h_det]

/-- The adjugate matrix of an integral matrix is integral. -/
lemma IsIntMatrix.adjugate {M : Matrix n n A} (hM : IsIntMatrix R M) :
    IsIntMatrix R M.adjugate := by
  let N : Matrix n n R := fun i j ↦ ⟨M i j, hM i j⟩
  have h_adj : N.adjugate.map R.subtype = M.adjugate := R.subtype.map_adjugate N
  simp [← h_adj, IsIntMatrix]

/-! ### The generalised index for an adelic pair -/

variable [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [PolishSpace A]

omit [PolishSpace A] in
/-- Let `R ⊆ A` satisfy `New.IsAdelic`, so that `R` is compact and open. The generalised index
`genIndex u` (the inverse of the factor by which `u` scales Haar measure on `A`) is at least `1` if
`u ∈ R` is a unit of `A`. -/
lemma one_le_genIndex [hR : IsAdelic R] {u : A} (hu : u ∈ R) (h_unit : IsUnit u) :
    1 ≤ genIndex u := by
  obtain ⟨h_open, h_compact⟩ := hR.isOpen_isCompact
  have h_pos : 0 < genIndex u := genIndex_pos h_unit.unit
  -- `genIndex u` is the cardinality of `R ⧸ u R`, so it is a positive natural number
  rw [genIndex_eq_card h_open h_compact hu h_unit] at h_pos ⊢
  exact_mod_cast h_pos

omit [PolishSpace A] in
/-- Let `R ⊆ A` satisfy `New.IsAdelic`, so that `R` is compact, open and stable under `star`. Then
the generalised index `genIndex a` (the inverse of the factor by which `a` scales Haar measure on
`A`, and `0` for a non-unit) is invariant under `star`. -/
@[simp]
lemma genIndex_star [hR : IsAdelic R] (a : A) : genIndex (star a) = genIndex a := by
  obtain h_nonunit | ⟨a, rfl⟩ := em' (IsUnit a)
  · simp [genIndex.map_nonunit, h_nonunit]
  let L := R.toAddSubgroup
  let σ : RingAut A := starRingAut
  -- `σ` maps `star b • R` to `b • R` (and fixes `R`), preserving relative indices
  have h_map (b : Aˣ) : σ • star b • L = b • L := AddSubgroup.ext fun x ↦ by
    simpa [L, σ, mem_smul_pointwise_iff_exists, Units.smul_def] using
      ⟨fun ⟨r, hr, h⟩ ↦ ⟨star r, hR.star_mem hr, h⟩,
        fun ⟨r, hr, h⟩ ↦ ⟨star r, hR.star_mem hr, by rwa [star_star]⟩⟩
  simp only [← coe_star, genIndex_eq_relIndex_div L hR.isOpen_isCompact.1 hR.isOpen_isCompact.2]
  rw [← relIndex_pointwise_smul σ (star a • L), ← relIndex_pointwise_smul σ L, h_map,
    show σ • L = L by simpa using h_map 1]

/-! ### Indices of lattices -/

omit [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [PolishSpace A] in
/-- The lattice `colLattice R M` spanned by the columns of an invertible matrix `M` is the image
under `M` of the lattice `intVectors R n` of vectors with entries in `R`. -/
lemma toAddSubgroup_colLattice (M : GL n A) :
    (colLattice R M.val).toAddSubgroup = M • (intVectors R n).toAddSubgroup := rfl

omit [PolishSpace A] in
/-- Let `R ⊆ A` satisfy `New.IsAdelic`, so that `R` is compact and open, and let `M` be invertible
over `A`. Let `L = colLattice R M` be the `R`-span of the columns of `M` and `L₀ = intVectors R n`
the lattice of vectors with entries in `R`. Then the quotient of the indices
`submoduleIndex L L₀ = [L₀ : L ∩ L₀]` and `submoduleIndex L₀ L = [L : L ∩ L₀]` is
`genIndex (det M)`, the inverse of the factor by which `det M` scales Haar measure on `A`. -/
lemma submoduleIndex_colLattice_div [hR : IsAdelic R] {M : GL n A} :
    (submoduleIndex (colLattice R M.val) (intVectors R n) : ℝ) /
        (submoduleIndex (intVectors R n) (colLattice R M.val) : ℝ) =
      genIndex M.val.det := by
  obtain ⟨h_open, h_compact⟩ := hR.isOpen_isCompact
  rw [submoduleIndex, submoduleIndex, toAddSubgroup_colLattice,
    ← inv_distribHaarChar_GL_eq_genIndex_det h_open h_compact hR.isValuationPair]
  exact (inv_distribHaarChar_eq_relIndex_div (intVectors R n).toAddSubgroup
    (isOpen_intVectors h_open) (isCompact_pi_infinite fun _ ↦ h_compact) M).symm

omit [PolishSpace A] in
/-- Let `R ⊆ A` satisfy `New.IsAdelic`, so that `R` is compact and open. The `R`-span
`colLattice R M` of the columns of an invertible matrix `M` with entries in `R` has index
`genIndex (det M)` (the inverse of the factor by which `det M` scales Haar measure on `A`) in the
lattice `intVectors R n` of vectors with entries in `R`. -/
lemma submoduleIndex_colLattice_intVectors [hR : IsAdelic R] {M : GL n A}
    (hM : IsIntMatrix R M.val) :
    submoduleIndex (colLattice R M.val) (intVectors R n) = genIndex M.val.det := by
  -- the columns are integral, so `colLattice R M ≤ intVectors R n` and the denominator is `1`
  have h_one : submoduleIndex (intVectors R n) (colLattice R M.val) = 1 :=
    relIndex_eq_one.mpr (colLattice_le fun j i ↦ hM i j)
  rw [← submoduleIndex_colLattice_div, h_one, Nat.cast_one, div_one]

end New

end GeneralisedIndex
