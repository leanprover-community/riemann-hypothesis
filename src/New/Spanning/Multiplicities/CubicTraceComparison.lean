module

public import Lib.LocalGL.Green.LabelCharacters
public import Lib.Adelic.TraceFormula.TestFunction
public import Lib.Adelic.TraceFormula.TraceComparison
public import New.Spanning.Multiplicities.HeckeEigensystems
public import New.Reduction.Data.Sizes
public import New.UpperBound.Objects.LabelsAndIndexTypes
public import Lib.General.Groups.CharacterTheory
public import Lib.LocalGL.Green.CuspidalFunctions
public import Lib.General.NumberTheory.FrobeniusOrbits
public import Mathlib.Algebra.Polynomial.Eval.Irreducible

/-!
# Cubic determinant twists and comparison of traces

In rank a power of three, a primary but reducible polynomial forces the determinant to be a cube.
Subtracting a cubic determinant twist from a primitive label idempotent therefore gives a test
function supported on irreducible characteristic polynomials at the chosen place. To recover the
original trace, work one Hecke eigenpart at a time and choose a twist absent from both sign spaces;
rigidity of primitive labels provides such a twist.

This argument follows the compact edition's `New/Trace/{BadShare,GoodFormTransfer,LabelRigidity}`.
-/

@[expose] public section

noncomputable section

open Fintype Matrix MonoidAlgebra Polynomial

namespace New

section

variable {n k : Type} [Fintype n] [DecidableEq n] [Field k]

/-- On powers of one irreducible polynomial other than the irreducible polynomial itself,
the rank-three-power hypothesis forces the determinant to be a cube. -/
theorem det_cube_of_primary_reducible {e : ℕ} (hr : card n = 3 ^ (e + 1))
    {g : GL n k} {Q : k[X]} {j : ℕ} (hQ : Irreducible Q)
    (h_pow : g.val.charpoly = Q ^ j) (h_red : ¬ Irreducible g.val.charpoly) :
    ∃ d : k, d ^ 3 = g.val.det := by
  have h_deg : card n = j * Q.natDegree := by
    simpa [charpoly_natDegree_eq_dim, natDegree_pow] using congrArg natDegree h_pow
  have hj : j ≠ 1 := fun h ↦ h_red (by simpa [h_pow, h] using hQ)
  have h3j : 3 ∣ j := by
    have h_dvd : j ∣ 3 ^ (e + 1) := ⟨Q.natDegree, hr.symm.trans h_deg⟩
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 h_dvd
    have hi' : i ≠ 0 := by rintro rfl; exact hj (by simpa using hi)
    rw [hi]
    exact dvd_pow_self _ hi'
  obtain ⟨t, ht⟩ := h3j
  refine ⟨(-1 : k) ^ (t * Q.natDegree) * Q.eval 0 ^ t, ?_⟩
  rw [det_eq_sign_charpoly_coeff, h_pow, coeff_zero_eq_eval_zero, eval_pow, h_deg, ht,
    mul_pow, ← pow_mul, ← pow_mul]
  congr 2 <;> ac_rfl

variable [Finite k]

/-- The primitive Green idempotent coefficient is unchanged on every reducible characteristic
polynomial by a cubic determinant twist. This local identity needs neither rigidity nor trace
comparison. -/
theorem labelIdem_cubic_twist_off_irreducible {e : ℕ} (hr : card n = 3 ^ (e + 1))
    {c : k[X]} (h_label : IsLabel (card n) c) (h_irr : Irreducible c)
    {χ : MulChar k ℂ} (hχ : χ ^ 3 = 1)
    (g : GL n k) (h_red : ¬ Irreducible g.val.charpoly) :
    (labelIdem n c).coeff g =
      (labelIdem n (c.scaleRoots (charName (faithfulChar k) χ))).coeff g := by
  let T := faithfulChar k
  let a := charName T χ
  have h_scaled := h_label.scaleRoots a
  have h_one : (labelChar T (c.scaleRoots a)).evalGL (n := n) 1 =
      (labelChar T c).evalGL (n := n) 1 := by
    simpa using (evalGL_labelChar_mul_det (T := T) h_label χ (1 : GL n k)).symm
  have h_g : (labelChar T (c.scaleRoots a)).evalGL g = (labelChar T c).evalGL g := by
    rw [← evalGL_labelChar_mul_det (T := T) h_label χ g]
    by_cases h_zero : (labelChar T c).evalGL g = 0
    · simp [h_zero]
    have h_nonzero : (greenTau T c) (simClassOf g.val.toLin') ≠ 0 := by
      simpa [Hall.evalGL, labelChar_eq_greenTau T h_irr h_label.1] using h_zero
    obtain ⟨Q, j, hQ, h_pow⟩ := Hall.IsCuspidal.exists_charpoly_eq_pow
      (g := g.val.toLin') (isCuspidal_greenTau (T := T) (P := c)) h_nonzero
    have h_pow' : g.val.charpoly = Q ^ j := by simpa using h_pow
    obtain ⟨d, hd⟩ := det_cube_of_primary_reducible hr hQ h_pow' h_red
    have h_ne : d ≠ 0 := by
      rintro rfl
      exact g.det_ne_zero (by simpa using hd.symm)
    have h_det : χ g.val.det = 1 := by
      rw [← hd, map_pow, ← MulChar.pow_apply', hχ, MulChar.one_apply (isUnit_iff_ne_zero.2 h_ne)]
      norm_num
    rw [h_det, mul_one]
  simp [labelIdem, h_label, h_scaled, h_one, h_g, T, a]

end

end New

namespace New
open Polynomial

section
variable {k : Type*} [Field k] [Finite k] {c : k[X]} {r e : ℕ}

theorem IsPrimitivePolynomial.cubicScaleRoots (hc : IsPrimitivePolynomial r c)
    (hq : 9 ∣ Nat.card k - 1) (a : rootsOfUnity 3 k) :
    IsPrimitivePolynomial r (c.scaleRoots a.val) :=
  hc.scaleRoots a.val ((mem_rootsOfUnity' _ _).1 a.property) (by simpa using hq)

/-- Distinct cubic roots of unity give distinct polynomials in the actual
primitive polynomial orbit of a power-of-three degree. -/
theorem IsPrimitivePolynomial.injective_cubicScaleRoots (hc : IsPrimitivePolynomial r c)
    (hr : r = 3^(e+1)) (hq : 9 ∣ Nat.card k - 1) :
    Function.Injective (fun a : rootsOfUnity 3 k => c.scaleRoots a.val) := by
  obtain ⟨hlabel, hirr, ξ, hroot, hξ⟩ := hc
  intro a b hab
  change c.scaleRoots a.val = c.scaleRoots b.val at hab
  let f := algebraMap k (AlgebraicClosure k)
  let x := f a.val.val * ξ
  let y := f b.val.val * ξ
  have hx : aeval x (c.scaleRoots a.val) = 0 := scaleRoots_aeval_eq_zero hroot
  have hy : aeval y (c.scaleRoots b.val) = 0 := scaleRoots_aeval_eq_zero hroot
  rw [← hab] at hy
  obtain ⟨j, hj, hxy⟩ := exists_pow_card_pow_eq_of_root (hirr.map (scaleRootsEquiv a.val)) hx hy
  have hdeg : (c.scaleRoots a.val).natDegree = r := (hlabel.scaleRoots a.val).2.2.1
  change j < (c.scaleRoots a.val).natDegree at hj
  rw [hdeg, hr] at hj
  have cube_a : a.val.val ^ 3 = 1 := (mem_rootsOfUnity' _ _).1 a.property
  have cube_b : b.val.val ^ 3 = 1 := (mem_rootsOfUnity' _ _).1 b.property
  have hxa : x ^ 3 = ξ ^ 3 := by simp [x, mul_pow, ← map_pow, cube_a]
  have hyb : y ^ 3 = ξ ^ 3 := by simp [y, mul_pow, ← map_pow, cube_b]
  have hcubes : (ξ ^ 3) ^ Nat.card k ^ j = (ξ ^ 3) ^ Nat.card k ^ 0 := by
    rw [← hxa, pow_right_comm, hxy, hyb, pow_zero, pow_one]
    exact hxa.symm
  have h0 : j = 0 := by
    have hprim : IsPrimitiveRoot ξ (Nat.card k ^ 3^(e+1) - 1) := hr ▸ hξ
    apply injOn_Iio_pow_card_pow_of_isPrimitiveRoot (k := k) 1 hq hprim Nat.prime_three hj
      (show 0 < 3^(e+1) by positivity)
    simpa using hcubes
  have hh : x = y := by simpa [h0] using hxy
  have hξne : ξ ≠ 0 := by
    have hcard : 0 < Nat.card k ^ r - 1 := by
      have hq1 : 1 < Nat.card k := Finite.one_lt_card
      have hr0 : r ≠ 0 := by rw [hr]; positivity
      exact Nat.sub_pos_of_lt (one_lt_pow₀ hq1 hr0)
    intro he
    have := hξ.pow_eq_one
    simp [he, zero_pow hcard.ne'] at this
  apply Subtype.ext
  apply Units.ext
  exact (algebraMap k (AlgebraicClosure k)).injective (mul_right_cancel₀ hξne hh)

theorem card_cubicRootsOfUnity (hq : 9 ∣ Nat.card k - 1) :
    Nat.card (rootsOfUnity 3 k) = 3 := by
  have h3 : 3 ∣ Nat.card k - 1 := (show 3 ∣ 9 by decide).trans hq
  change Nat.card (powMonoidHom (α := kˣ) 3).ker = 3
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_eq_right h3]

theorem IsPrimitivePolynomial.exists_cubicScaleRoots_avoiding (hc : IsPrimitivePolynomial r c)
    (hr : r = 3^(e+1)) (hq : 9 ∣ Nat.card k - 1)
    {S T : Set k[X]} (hS : S.Subsingleton) (hT : T.Subsingleton) :
    ∃ a : rootsOfUnity 3 k,
      IsPrimitivePolynomial r (c.scaleRoots a.val) ∧ c.scaleRoots a.val ∉ S ∪ T := by
  classical
  by_contra! h
  have hmem (a : rootsOfUnity 3 k) : c.scaleRoots a.val ∈ S ∪ T :=
    h a (hc.cubicScaleRoots hq a)
  let f (a : rootsOfUnity 3 k) : Bool := decide (c.scaleRoots a.val ∈ S)
  have hf : Function.Injective f := by
    intro a b hab
    apply hc.injective_cubicScaleRoots hr hq
    have he : (c.scaleRoots a.val ∈ S) ↔ (c.scaleRoots b.val ∈ S) := by
      simpa [f, decide_eq_decide] using hab
    by_cases ha : c.scaleRoots a.val ∈ S
    · exact hS ha (he.mp ha)
    · exact hT ((hmem a).resolve_left ha) ((hmem b).resolve_left (mt he.mpr ha))
  have hn := Nat.card_le_card_of_injective f hf
  rw [card_cubicRootsOfUnity hq] at hn
  norm_num at hn

/-- Form convenient for the determinant character at the actual finite field. -/
theorem IsPrimitivePolynomial.exists_cubicDetTwist_avoiding (hc : IsPrimitivePolynomial r c)
    (hr : r = 3^(e+1)) (hq : 9 ∣ Nat.card k - 1)
    {S T : Set k[X]} (hS : S.Subsingleton) (hT : T.Subsingleton) :
    ∃ χ : MulChar k ℂ, χ^3 = 1 ∧
      IsPrimitivePolynomial r (c.scaleRoots (charName (faithfulChar k) χ)) ∧
      c.scaleRoots (charName (faithfulChar k) χ) ∉ S ∪ T := by
  obtain ⟨a, hprim, hav⟩ := hc.exists_cubicScaleRoots_avoiding hr hq hS hT
  let C : MulChar k ℂ ≃* kˣ := charName (faithfulChar k)
  let χ := C.symm a.val
  have hχ : χ^3 = 1 := by
    apply C.injective
    rw [map_pow, map_one]
    change (C (C.symm a.val))^3 = 1
    rw [C.apply_symm_apply]
    apply Units.ext
    exact (mem_rootsOfUnity' _ _).1 a.property
  refine ⟨χ,hχ,?_⟩
  change IsPrimitivePolynomial r (c.scaleRoots (C (C.symm a.val))) ∧
    c.scaleRoots (C (C.symm a.val)) ∉ S ∪ T
  rw [C.apply_symm_apply]
  exact ⟨hprim,hav⟩

end

end New

open Fintype Matrix MonoidAlgebra Polynomial Module Submodule LinearMap Representation IsLocalRing

namespace New
open Gf
namespace Data

variable {P : Parameters} (D : Data P)

/-- If the coefficients of b are supported on irreducibility at chosen x, the corresponding
adelic test after off-level Hecke convolution is supported on irreducibility at the same x.
The convolution uses exactly the principal level employed by good forms. -/
theorem convIndicator_lift_irreducible {x : (i : Fin 2) × D.ChosenPlace i}
    (a : ℂ[D.offLevelGroup]) (b : ℂ[D.chosenGL])
    (hb : ∀ z : D.chosenGL, b.coeff z ≠ 0 → Irreducible (z x).val.charpoly)
    {g : Gf D.E D.RowIndex} (hg : ¬Irreducible (g.atPlace (D.chosenPlace x)).val.charpoly) :
    (convIndicator isOpen_levelOf (IsLevel.isCompact (K := D.chosenLevel))
      (mapDomain D.offLevelGroup.subtype a * D.liftGroupAlgebra b)).val g = 0 := by
  induction a using induction_linear with
  | zero => simp
  | add a a' h h' =>
    simpa [mapDomain_add, add_mul] using congrArg₂ (· + ·) h h'
  | single u C =>
    rw [mapDomain_single, convIndicator_single_mul]
    apply mul_eq_zero.mpr
    right
    let y : Gf D.E D.RowIndex := (u : Gf D.E D.RowIndex)⁻¹ * g
    have hu : (u : Gf D.E D.RowIndex).atPlace (D.chosenPlace x) = 1 :=
      mem_trivialOn.1 u.prop _ (Set.mem_range_self x)
    have hy_at : y.atPlace (D.chosenPlace x) = g.atPlace (D.chosenPlace x) := by simp [y, hu]
    have h_eval := convIndicator_mapDomain_section
      (L := stdLevel D.E D.RowIndex) isOpen_levelOf (IsLevel.isCompact (K := D.chosenLevel))
      levelOf_le_stdLevel (stdLevel.reduceFamily D.chosenPlace)
      (fun k ↦ by rw [mem_levelOf, exists_prop_of_true k.property, Subgroup.mem_bot])
      (liftResidue (w := D.chosenPlace)) reduceFamily_liftResidue b y
    change (convIndicator isOpen_levelOf (IsLevel.isCompact (K := D.chosenLevel))
      (D.liftGroupAlgebra b)).val y = 0
    by_cases hy : y ∈ stdLevel D.E D.RowIndex
    · let t : stdLevel D.E D.RowIndex := ⟨y, hy⟩
      have h_eval' : (convIndicator isOpen_levelOf (IsLevel.isCompact (K := D.chosenLevel))
          (D.liftGroupAlgebra b)).val y = b.coeff (stdLevel.reduceFamily D.chosenPlace t) := by
        simpa [hy, t, Data.liftGroupAlgebra] using h_eval
      rw [h_eval']
      by_contra h_ne
      obtain ⟨z, hz⟩ := mem_stdLevel_iff.1 hy (D.chosenPlace x)
      have h_x : stdLevel.reduceFamily D.chosenPlace t x =
          GeneralLinearGroup.map (residue (LocInt (D.chosenPlace x))) z :=
        stdLevel.reduceAt_eq_of_atPlace hz.symm
      have h_irr := hb _ h_ne
      rw [h_x] at h_irr
      change Irreducible (z.val.map (residue (LocInt (D.chosenPlace x)))).charpoly at h_irr
      rw [charpoly_map] at h_irr
      have h_monic := charpoly_monic z.val
      have h_irr_int := Monic.irreducible_of_irreducible_map _ _ h_monic h_irr
      exact hg (by
        rw [← hy_at, ← hz]
        change Irreducible (z.val.map (LocInt (D.chosenPlace x)).subtype).charpoly
        rw [charpoly_map]
        exact (Monic.irreducible_iff_irreducible_map_fraction_map
          (R := LocInt (D.chosenPlace x)) (K := LocField (D.chosenPlace x)) h_monic).1 h_irr_int)
    · simpa [hy, Data.liftGroupAlgebra] using h_eval

open scoped Classical in
/-- A cubic twist at one irreducible factor produces a genuine difference of the old trace tests
supported on irreducibility at this chosen factor. -/
theorem coeff_tuple_diff_irreducible {x : (i : Fin 2) × D.ChosenPlace i}
    {c : ∀ z : (i : Fin 2) × D.ChosenPlace i, (ResField (D.chosenPlace z))[X]}
    (hc : IsLabel (card D.RowIndex) (c x)) (hi : Irreducible (c x))
    {χ : MulChar (ResField (D.chosenPlace x)) ℂ} (hχ : χ ^ 3 = 1)
    (s : D.chosenGL) (h_red : ¬Irreducible (s x).val.charpoly) :
    ((tupleIdem D.RowIndex c) - tupleIdem D.RowIndex
      (Function.update c x
        ((c x).scaleRoots
          (charName (faithfulChar (ResField (D.chosenPlace x))) χ)))).coeff s = 0 := by
  obtain ⟨e, he⟩ := D.exists_r_eq_three_pow
  have hₓ := labelIdem_cubic_twist_off_irreducible (n := D.RowIndex)
    (D.card_rowIndex.trans he) hc hi hχ (s x) h_red
  change _ - _ = (0 : ℂ)
  rw [sub_eq_zero]
  simp only [tupleIdem]
  change (∏ z, (labelIdem D.RowIndex (c z)).coeff (s z)) =
    ∏ z, (labelIdem D.RowIndex ((Function.update c x
      ((c x).scaleRoots (charName (faithfulChar (ResField (D.chosenPlace x))) χ))) z)).coeff (s z)
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i = x
  · subst i
    simpa using hₓ
  · simp [Function.update_of_ne h]

open scoped Classical in
/-- Actual good-form trace seam: retain the original spherical Hecke operator, both sign spaces,
and the entire principal level, but compare the difference of a tuple idempotent and one local
cubic twist.  Only the recovery of the individual tuple trace needs label non-occurrence. -/
theorem trace_mul_tupleIdem_sub_cubic_eq {s s' : D.RowIndex → ℤˣ}
    (V : Space D.E D.RowIndex s) (V' : Space D.E D.RowIndex s')
    [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap]
    (T : D.heckeAlgebra) {x : (i : Fin 2) × D.ChosenPlace i}
    {c : ∀ z : (i : Fin 2) × D.ChosenPlace i, (ResField (D.chosenPlace z))[X]}
    (hc : IsLabel (card D.RowIndex) (c x)) (hi : Irreducible (c x))
    {χ : MulChar (ResField (D.chosenPlace x)) ℂ} (hχ : χ ^ 3 = 1) :
    let c' := Function.update c x
      ((c x).scaleRoots (charName (faithfulChar (ResField (D.chosenPlace x))) χ))
    let f := tupleIdem D.RowIndex c - tupleIdem D.RowIndex c'
    trace ℂ (D.principalForms V) (T.val V * (D.principalRep V).asAlgebraHom f) =
    trace ℂ (D.principalForms V') (T.val V' * (D.principalRep V').asAlgebraHom f) := by
  intro c' f
  obtain ⟨a, ha, hT⟩ : ∃ a ∈ D.sphericalAlgebra,
      ∀ {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s) (y : D.principalForms W),
        (T.val W y).val = (W.formRep (typeKernel D.paramW s)).asAlgebraHom
          (mapDomain D.offLevelGroup.subtype a) y := T.prop
  let α : ℂ[Gf D.E D.RowIndex] := mapDomain D.offLevelGroup.subtype a * D.liftGroupAlgebra f
  have h_act {t : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex t) (y : D.principalForms W) :
      ((T.val W * (D.principalRep W).asAlgebraHom f) y).val =
        (W.formRep (typeKernel D.paramW t)).asAlgebraHom α y := by
    rw [mul_apply_eq_comp, hT, coe_principalRep_asAlgebraHom_apply, map_mul, mul_apply_eq_comp]
  have h_rank : 2 ≤ card D.RowIndex := D.nat_le_of_hasLogBound
  have h_gap : gapThreshold D.RowIndex (10 * card D.RowIndex ^ 5) ≤ D.gap :=
    D.nat_le_of_hasLogBound
  refine trace_comparison_of_irreducible_support D.f_even h_rank V V'
    (fun v ↦ (hs v).mono h_gap) (fun v ↦ (hs' v).mono h_gap) (w := D.chosenPlace x)
    ?_ (h_act V) (h_act V')
  intro g hg
  by_contra h_irr
  exact hg (D.convIndicator_lift_irreducible a f
    (fun z hz ↦ Classical.byContradiction fun h ↦
      hz (D.coeff_tuple_diff_irreducible hc hi hχ z h)) h_irr)

end Data
end New

open Fintype Finset Matrix MonoidAlgebra Polynomial Module Submodule LinearMap Representation

namespace New
namespace Data

variable {P : Parameters} (D : Data P) {s s' : D.RowIndex → ℤˣ}
variable (V : Space D.E D.RowIndex s) (V' : Space D.E D.RowIndex s')

open scoped Classical in
/-- Replace the `x`-component of a label tuple by scaling its polynomial roots by
the residue-field unit corresponding to `χ` under `charName`. All other components are unchanged. -/
abbrev cubicTwistedTuple
    (c : ∀ z : (i : Fin 2) × D.ChosenPlace i, (ResField (D.chosenPlace z))[X])
    (x : (i : Fin 2) × D.ChosenPlace i) (χ : MulChar (ResField (D.chosenPlace x)) ℂ) :=
  Function.update c x ((c x).scaleRoots (charName (faithfulChar (ResField (D.chosenPlace x))) χ))

open scoped Classical in
/-- The only unproved input: for each actual common eigensystem and a primitive factor, one
of the cubic twists is absent on BOTH sign spaces.  The absent twist may depend on the eigensystem.
One need not assume full uniqueness of all primitive labels. -/
def CommonAbsentCubic
    (c : ∀ z : (i : Fin 2) × D.ChosenPlace i, (ResField (D.chosenPlace z))[X])
    (x : (i : Fin 2) × D.ChosenPlace i) : Prop :=
  ∀ q : FinPlace D.E × ℕ → ℂ, ∃ χ : MulChar (ResField (D.chosenPlace x)) ℂ, χ ^ 3 = 1 ∧
    (∀ y ∈ D.eigenPart V q, (D.principalRep V).asAlgebraHom
      (tupleIdem D.RowIndex (D.cubicTwistedTuple c x χ)) y = 0) ∧
    (∀ y ∈ D.eigenPart V' q, (D.principalRep V').asAlgebraHom
      (tupleIdem D.RowIndex (D.cubicTwistedTuple c x χ)) y = 0)

open scoped Classical in
/-- Exact production signature of tuple trace equality, conditional only on the common absent
cubic twist.  The proof uses existing finite Hecke spectral projectors, not line-level cutting. -/
theorem trace_mul_tupleIdem_eq_of_common_absent
    [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap]
    (T : D.heckeAlgebra)
    {c : ∀ z : (i : Fin 2) × D.ChosenPlace i, (ResField (D.chosenPlace z))[X]}
    {x : (i : Fin 2) × D.ChosenPlace i}
    (hc : IsLabel (card D.RowIndex) (c x)) (hi : Irreducible (c x))
    (ha : D.CommonAbsentCubic V V' c x) :
    trace ℂ (D.principalForms V)
        (T.val V * (D.principalRep V).asAlgebraHom (tupleIdem D.RowIndex c)) =
      trace ℂ (D.principalForms V')
        (T.val V' * (D.principalRep V').asAlgebraHom (tupleIdem D.RowIndex c)) := by
  let e := tupleIdem D.RowIndex c
  let F := ((D.finite_setOf_inf_eigenPart_ne_bot V ⊤).union
    (D.finite_setOf_inf_eigenPart_ne_bot V' ⊤)).toFinset
  choose π hπ using fun q ↦ D.exists_hecke_proj_eigenPart q F
  have h_left (d) (hd : D.eigenPart V d ≠ ⊥) : d ∈ F := by simp [F, top_inf_eq, hd]
  have h_right (d) (hd : D.eigenPart V' d ≠ ⊥) : d ∈ F := by simp [F, top_inf_eq, hd]
  have h_action {u : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex u)
      {d q : FinPlace D.E × ℕ → ℂ} (hd : d ∈ F) (y : D.principalForms W)
      (hy : y ∈ D.eigenPart W d) (b : ℂ[D.chosenGL]) :
      ((T * π q).val W * (D.principalRep W).asAlgebraHom b) y =
        if d = q then (T.val W * (D.principalRep W).asAlgebraHom b) y else 0 := by
    have h_mem := D.principalRep_mem_eigenPart W hy b
    simp only [MulMemClass.coe_mul, OperatorFamily.mul_apply, mul_apply_eq_comp]
    rw [hπ q d (mem_insert_of_mem hd) _ h_mem]
    split_ifs <;> simp
  have h_trace {u : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex u)
      [Module.Finite ℂ (D.principalForms W)] (hF : ∀ d, D.eigenPart W d ≠ ⊥ → d ∈ F) :
      trace ℂ _ (T.val W * (D.principalRep W).asAlgebraHom e) =
        ∑ q ∈ F, trace ℂ _ ((T * π q).val W * (D.principalRep W).asAlgebraHom e) := by
    rw [← map_sum]
    congr 1
    apply eqLocus_eq_top.1
    refine top_unique ((D.iSup_eigenPart_eq_top W) ▸ iSup_le fun d y hy ↦ ?_)
    change (T.val W * (D.principalRep W).asAlgebraHom e) y =
      (∑ q ∈ F, (T * π q).val W * (D.principalRep W).asAlgebraHom e) y
    by_cases hz : y = 0
    · simp [hz]
    have hd : d ∈ F := hF d (fun hbot ↦ hz (by simpa [hbot] using hy))
    rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem d hd]
    · rw [h_action W hd y hy, ite_eq_left rfl]
    · intro q _ h_ne
      rw [h_action W hd y hy, ite_eq_right h_ne.symm]
  have h_vanish {u : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex u)
      [Module.Finite ℂ (D.principalForms W)] (hF : ∀ d, D.eigenPart W d ≠ ⊥ → d ∈ F)
      (q : FinPlace D.E × ℕ → ℂ) (b : ℂ[D.chosenGL])
      (hzero : ∀ y ∈ D.eigenPart W q, (D.principalRep W).asAlgebraHom b y = 0) :
      (T * π q).val W * (D.principalRep W).asAlgebraHom b = 0 := by
    apply eqLocus_eq_top.1
    refine top_unique ((D.iSup_eigenPart_eq_top W) ▸ iSup_le fun d y hy ↦ ?_)
    change ((T * π q).val W * (D.principalRep W).asAlgebraHom b) y = (0 : End ℂ _) y
    by_cases hz : y = 0
    · simp [hz]
    have hd : d ∈ F := hF d (fun hbot ↦ hz (by simpa [hbot] using hy))
    rw [h_action W hd y hy]
    split_ifs with h
    · subst d
      simp [mul_apply_eq_comp, hzero y hy]
    · rfl
  change trace ℂ _ (T.val V * (D.principalRep V).asAlgebraHom e) =
    trace ℂ _ (T.val V' * (D.principalRep V').asAlgebraHom e)
  rw [h_trace V h_left, h_trace V' h_right]
  refine sum_congr rfl fun q hq ↦ ?_
  obtain ⟨χ, hχ, hχ₁, hχ₂⟩ := ha q
  let b := tupleIdem D.RowIndex (D.cubicTwistedTuple c x χ)
  have h1 := h_vanish V h_left q b hχ₁
  have h2 := h_vanish V' h_right q b hχ₂
  have hdiff := D.trace_mul_tupleIdem_sub_cubic_eq V V' (T * π q) hc hi hχ
  change trace ℂ _ ((T * π q).val V * (D.principalRep V).asAlgebraHom (e - b)) =
    trace ℂ _ ((T * π q).val V' * (D.principalRep V').asAlgebraHom (e - b)) at hdiff
  simpa only [map_sub, mul_sub, h1, h2, sub_zero] using hdiff

end Data
end New

open Fintype Finset Matrix MonoidAlgebra Polynomial Module Submodule LinearMap Representation

namespace New
namespace Data

variable {P : Parameters} (D : Data P) {s s' : D.RowIndex → ℤˣ}
variable (V : Space D.E D.RowIndex s) (V' : Space D.E D.RowIndex s')

open scoped Classical in
/-- Primitive labels that actually act nontrivially on the principal eigenspace at this chosen
place. This models only the individual factor, not the remaining tensor labels. -/
def occurringPrimitiveLabels (q : FinPlace D.E × ℕ → ℂ)
    (x : (i : Fin 2) × D.ChosenPlace i) : Set (ResField (D.chosenPlace x))[X] :=
  {c | IsPrimitivePolynomial (card D.RowIndex) c ∧ ∃ y ∈ D.eigenPart V q,
    (asAlgebraHom ((D.principalRep V).comp (MonoidHom.mulSingle _ x)))
      (labelIdem D.RowIndex c) y ≠ 0}

/-- Sufficient form of rigidity. An even weaker input is CommonAbsentCubic independently of
this sufficient criterion. No assertion is made that this follows in the readable repository yet. -/
def RigidLabels : Prop :=
  ∀ q x, (D.occurringPrimitiveLabels V q x).Subsingleton

theorem nine_dvd_residue_card_sub_one (x : (i : Fin 2) × D.ChosenPlace i) :
    9 ∣ Nat.card (ResField (D.chosenPlace x)) - 1 := by
  have h3 : 3 ∣ P.q₂ D.towerExp := by
    exact (P.three_dvd_q₀.mul_right P.d).trans (dvd_pow_self _ (by omega))
  have h9 : 9 ∣ P.q₂ D.towerExp ^ 2 := by
    simpa using pow_dvd_pow_of_dvd h3 2
  have hq : (D.chosenPlace x).q = D.levelPrime x.1 := D.q_eq_levelPrime x.2.prop.2
  rw [card_ResField, hq]
  exact
    h9.trans (D.dvd_levelPrime_sub_one x.1)

open scoped Classical in
theorem common_absent_cubic_of_rigid {c :
    ∀ z : (i : Fin 2) × D.ChosenPlace i, (ResField (D.chosenPlace z))[X]}
    {x : (i : Fin 2) × D.ChosenPlace i}
    (hc : IsPrimitivePolynomial (card D.RowIndex) (c x))
    (hV : D.RigidLabels V) (hV' : D.RigidLabels V') :
    D.CommonAbsentCubic V V' c x := by
  intro q
  obtain ⟨e, he⟩ := D.exists_r_eq_three_pow
  obtain ⟨χ, hχ, h_prim, h_avoid⟩ := hc.exists_cubicDetTwist_avoiding (D.card_rowIndex.trans he)
    (D.nine_dvd_residue_card_sub_one x) (hV q x) (hV' q x)
  refine ⟨χ, hχ, ?_, ?_⟩
  all_goals
    intro y hy
    apply piTensorElem_apply_eq_zero (i := x)
    by_contra h_ne
    have h_neq : _ := h_ne
    simp only [cubicTwistedTuple, Function.update_self] at h_neq
  · exact h_avoid (Or.inl ⟨h_prim, y, hy, h_neq⟩)
  · exact h_avoid (Or.inr ⟨h_prim, y, hy, h_neq⟩)

open scoped Classical in
/-- The original trace-multiplicity theorem on the actual good tuples, only conditional on
primitive-label rigidity of each sign space. This file does not import the original comparison. -/
theorem trace_mul_goodTuple_eq_of_rigid
    [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap]
    (T : D.heckeAlgebra) (hV : D.RigidLabels V) (hV' : D.RigidLabels V')
    {c : ∀ z : (i : Fin 2) × D.ChosenPlace i, (ResField (D.chosenPlace z))[X]}
    (hc : c ∈ D.goodTupleFamilies) :
    trace ℂ (D.principalForms V)
        (T.val V * (D.principalRep V).asAlgebraHom (tupleIdem D.RowIndex c)) =
      trace ℂ (D.principalForms V')
        (T.val V' * (D.principalRep V').asAlgebraHom (tupleIdem D.RowIndex c)) := by
  obtain ⟨w, hw⟩ := (mem_goodTuples.1 (D.mem_goodTupleFamilies.1 hc 0)).2
  exact D.trace_mul_tupleIdem_eq_of_common_absent V V' T hw.1 hw.2.1
    (D.common_absent_cubic_of_rigid V V' hw hV hV')

end Data
end New

end
