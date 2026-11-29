module

public import New.Spanning.Multiplicities.CubicTraceComparison
public import New.Spanning.Multiplicities.TameLabelRigidity
public import New.Spanning.Multiplicities.YZeroProductLabel
public import New.Congruences.GaloisRepresentations.BaseLevelOfLabel
public import New.Congruences.GaloisRepresentations.RowsFromEigensystems
public import New.Determinant.Norms.AdjointThetaLift
public import Lib.PadicHodge.PeriodRings.Ainf
public import Lib.General.Algebra.ComplexEmbeddings
public import Lib.ClassField.Places.ValuationSubrings
public import Lib.General.NumberTheory.ImaginaryQuadraticField

/-!
# Primitive-label rigidity on the actual row and single-lift spaces
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

open Fintype Polynomial Matrix MonoidAlgebra Module Submodule Representation Function

namespace New

open Gf Selmer

namespace Data

variable {P : Parameters} (D : Data P)

open scoped Classical in
/-- Primitive factor occurrence on the actual W_j lifts to a primitive block and one trivial
auxiliary character on the actual definite single lift. This does not use trace comparison. -/
theorem singleLift_primitive_product_label {j : D.LiftIndex}
    {q : FinPlace D.E × ℕ → ℂ} {x : (i : Fin 2) × D.ChosenPlace i}
    {c : (ResField (D.chosenPlace x))[X]}
    (hc : c ∈ D.occurringPrimitiveLabels (D.spaceW j) q x) :
    let O := D.descentPair TameChar.one j
    let i : O.ChosenIndex := x
    let c' := c.scaleRoots (charName (faithfulChar (ResField (D.chosenPlace x)))
      (O.tamePart (D.chosenPlace x))⁻¹)
    IsPrimitivePolynomial (card D.RowIndex) c' ∧
    ∃ y ∈ D.eigenPart (D.spaceW j) q, y ≠ 0 ∧
      HasProductLabel (w := D.chosenPlace x) (D.singleLift TameChar.one j y).val.val
        (D.isConjApart_chosenPlace.star_ne x x)
        (faithfulChar (ResField (D.chosenPlace x))) (card D.RowIndex) c'
        (1 : Fin 1 → MulChar (ResField (D.chosenPlace x)) ℂ)
        (fun l : Fin 1 ↦ card {a : D.RowIndex ⊕ Fin D.t //
          (if a ∈ Set.range O.incl then 0 else 1 : Fin 2) = l.succ}) := by
  intro O i c'
  obtain ⟨hprim, y, hy, h_idem⟩ := hc
  have hy_ne : y ≠ 0 := by
    rintro rfl
    exact h_idem (map_zero _)
  have hM : P.q₂ D.towerExp ^ 2 ∣ Nat.card (ResField (O.chosenPlace i)) - 1 := by
    have hq : (D.chosenPlace x).q = D.levelPrime x.1 := D.q_eq_levelPrime x.2.prop.2
    change P.q₂ D.towerExp ^ 2 ∣ Nat.card (ResField (D.chosenPlace x)) - 1
    rw [card_ResField, hq]
    exact D.dvd_levelPrime_sub_one x.1
  have h_tame : (O.tamePart (O.chosenPlace i)) ^ P.q₂ D.towerExp = 1 := by
    have h_ch := D.isChosen_levelPlaces_chosenPlace TameChar.one i
    dsimp [O, descentPair, liftTamePart]
    exact D.chiMLocal_zpow_mul_pow_eq_one j (TameChar.one.tamePart_eq_one_of_isChosen h_ch)
  have h_prim : IsPrimitivePolynomial (card D.RowIndex) c' :=
    hprim.scaleRoots _ (charName_pow_eq_one (by
      change (O.tamePart (O.chosenPlace i))⁻¹ ^ P.q₂ D.towerExp = 1
      rw [inv_pow, h_tame, inv_one])) hM
  refine ⟨h_prim, y, hy, hy_ne, ?_⟩
  let L : D.principalForms (D.spaceW j) →ₗ[ℂ]
      Gf D.E (D.RowIndex ⊕ Fin D.t) → WeylIndex (D.RowIndex ⊕ Fin D.t) O.columnCount → ℂ :=
    (AlgForm (D.RowIndex ⊕ Fin D.t) O.columnCount O.detExp).subtype ∘ₗ
      (levelSpace (algFormRep O.columnCount O.detExp)
        (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl))
        O.levelChar).subtype ∘ₗ D.singleLift TameChar.one j
  have hL : Injective L := fun z z' h ↦
    D.singleLift_injective TameChar.one (Subtype.ext (Subtype.ext h))
  let u : O.FormV := D.singleLift TameChar.one j y
  have h_loc (k : GL (D.RowIndex ⊕ Fin D.t) (LocField (O.chosenPlace i))) :
      ((algFormRep O.columnCount O.detExp) (ofSplitPlace (O.isConjApart_chosenPlace.star_ne i i) k)
        u.val).val =
      fun z : Gf D.E (D.RowIndex ⊕ Fin D.t) ↦ u.val.val
        (z * ofSplitPlace (O.isConjApart_chosenPlace.star_ne i i) k) := rfl
  have h_type := hasParahoricType_chosenGLRep (i := i) h_loc
  have h_fun : (fun g : GL D.RowIndex (ResField (O.chosenPlace i)) ↦
      (O.chosenGLRep (algFormRep O.columnCount O.detExp) (Pi.mulSingle i g) u).val.val) =
      (fun g : GL D.RowIndex (ResField (D.chosenPlace x)) ↦
        L (D.principalRep (D.spaceW j) (Pi.mulSingle x g) y)) := by
    funext g
    have hArg : (Pi.mulSingle i g : O.ChosenGL D.RowIndex) = Pi.mulSingle x g := by
      unfold Pi.mulSingle
      congr
      exact Subsingleton.elim _ _
    rw [hArg]
    exact congrArg (fun z : O.FormV ↦ z.val.val)
      (D.singleLift_principalRep TameChar.one (Pi.mulSingle x g) y).symm
  rw [h_fun] at h_type
  refine HasParahoricType.hasProductLabel L hL h_idem h_type
    (Function.injective_of_subsingleton _) fun l ↦ ?_
  apply h_prim.2.1.not_isRoot_of_natDegree_ne_one
  rw [h_prim.1.2.2.1, D.card_rowIndex]
  obtain ⟨e, he⟩ := D.exists_r_eq_three_pow
  rw [he, pow_succ]
  have hp : 0 < (3 : ℕ) ^ e := pow_pos (by decide) _
  omega

open scoped Classical in
/-- The definite single lift of all nonzero members of a fixed actual eigenpart shares one
common spherical Hecke polynomial family. -/
theorem exists_common_heckePolynomial_singleLift (j : D.LiftIndex)
    (q : FinPlace D.E × ℕ → ℂ) :
    ∃ H : FinPlace D.E → ℂ[X], ∀ y ∈ D.eigenPart (D.spaceW j) q, y ≠ 0 →
      IsEigenform (D.singleLift TameChar.one j y).val.val H := by
  let O := D.descentPair TameChar.one j
  let n := D.RowIndex ⊕ Fin D.t
  let π := rightRegular ℂ (Gf D.E n) (WeylIndex n O.columnCount → ℂ)
  choose! t ht using fun (w : FinPlace D.E) (hw : w.IsSplit) ↦
    exists_heckeSplit_eq_smul (π := π) (hw := hw)
      (fun X : ℂ ↦ SiegelWeil.qPochhammer w.q O.rankDiff (O.charW.frobValue D.RowIndex w * X) *
        heckePolyEval D.RowIndex w (fun i ↦ q (w, i))
          (w.q ^ O.rankDiff * O.charW.frobValue D.RowIndex w / O.charV.frobValue n w * X))
  refine ⟨fun w ↦ heckePoly w.q (card n) (t w), fun y hy hy_ne ↦ ?_⟩
  let f := (D.singleLift TameChar.one j y).val.val
  have hf : f ≠ 0 := by
    intro h
    apply hy_ne
    apply D.singleLift_injective TameChar.one (j := j)
    rw [map_zero]
    exact Subtype.ext (Subtype.ext h)
  refine D.isEigenform_of_hasHeckePolyAt hf fun w hw ↦ ?_
  have h_off : w ∉ O.places.conjClosure := by
    simpa [O, descentPair, levelPlaces, toAutChar_one_and_toTwist_one_and_Q_one] using hw.notMem_conjClosure
  have h_poly := D.hasLiftHeckePolynomial_singleLift TameChar.one hy w hw.isSplit h_off
  exact ⟨h_poly.1, t w, rfl, ht w hw.isSplit _ h_poly⟩

end Data
end New

open Polynomial Matrix Fintype NumberField Cardinal

namespace New
namespace Data

variable {P : Parameters} (D : Data P)

theorem q₂_lt_residue_card_sub_one (x : (i : Fin 2) × D.ChosenPlace i) :
    P.q₂ D.towerExp < Nat.card (ResField (D.chosenPlace x)) - 1 := by
  have hq : (D.chosenPlace x).q = D.levelPrime x.1 := D.q_eq_levelPrime x.2.prop.2
  have hthree : 3 ∣ P.q₂ D.towerExp :=
    (P.three_dvd_q₀.mul_right P.d).trans (dvd_pow_self _ (by omega))
  have hlarge : 3 ≤ P.q₂ D.towerExp := Nat.le_of_dvd (NeZero.pos _) hthree
  rw [card_ResField, hq]
  exact (show P.q₂ D.towerExp < (P.q₂ D.towerExp) ^ 2 by nlinarith).trans_le
    (Nat.le_of_dvd (Nat.sub_pos_of_lt (D.levelPrime_prime x.1).one_lt) (D.dvd_levelPrime_sub_one x.1))

theorem two_is_unit_at_chosen (x : (i : Fin 2) × D.ChosenPlace i) :
    (placeOver (D.chosenPlace x)).valuation (2 : Ω) = 1 := by
  have hq : (D.chosenPlace x).q = D.levelPrime x.1 := D.q_eq_levelPrime x.2.prop.2
  have hdiv := D.nine_dvd_residue_card_sub_one x
  rw [card_ResField, hq] at hdiv
  have h₂ : 2 < D.levelPrime x.1 := by
    have h := Nat.le_of_dvd (Nat.sub_pos_of_lt (D.levelPrime_prime x.1).one_lt) hdiv
    omega
  exact (D.chosenPlace x).isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2
    fun hm ↦ Nat.not_dvd_of_pos_of_lt (by decide) h₂
      ((FinPlace.natCast_mem_iff_dvd _ x.2.prop.2).1 hm)

private noncomputable def padicIso_two : PadicIso 2 :=
  ⟨(exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
    (Rat.castHom ℂ) (algebraMap ℚ (PadicAlgCl 2))
    (Rat.castHom ℂ).injective (algebraMap ℚ (PadicAlgCl 2)).injective).choose⟩

open scoped Classical in
theorem rigidLabels_YZero : D.RigidLabels (D.spaceY 0) := by
  intro p x c hc c' hc'
  letI : ThePrime 2 := { out := Nat.prime_two }
  letI : PadicIso 2 := padicIso_two
  obtain ⟨H, hH⟩ := D.exists_product_label_witness_lowerChain_one p x
  obtain ⟨y, hy, he, hp⟩ := hH c hc
  obtain ⟨y', hy', he', hp'⟩ := hH c' hc'
  simp only [map_one, Units.val_one, scaleRoots_one] at hp hp'
  have hc₂ : IsPrimitivePolynomial (card D.RowIndex) c := hc.1
  have hc₂' : IsPrimitivePolynomial (card D.RowIndex) c' := hc'.1
  exact rigid_label_of_common_definite_eigen (ℓ := 2) (E := D.E) (w := D.chosenPlace x)
    (n := D.Y D.m) (κ := (D.columnsY, D.lastEntry D.m))
    (A := placeOver (D.chosenPlace x)) (d := card D.RowIndex) (B := P.q₂ D.towerExp)
    (D.lowerChain TameChar.one y).property (D.lowerChain TameChar.one y').property
    he he' (D.chosenPlace x).isPlaceOver_placeOver (D.two_is_unit_at_chosen x)
    hc₂ hc₂' (NeZero.ne _) (D.q₂_lt_residue_card_sub_one x)
    (fun l ↦ D.chainTamePart_one_pow_eq_one l (D.chosenPlace x))
    (fun l ↦ D.chainTamePart_one_pow_eq_one l (D.chosenPlace x)) hp hp'

open scoped Classical in
theorem rigidLabels_W (j : D.LiftIndex) : D.RigidLabels (D.spaceW j) := by
  intro p x c hc c' hc'
  letI : ThePrime 2 := { out := Nat.prime_two }
  letI : PadicIso 2 := padicIso_two
  obtain ⟨H, hH⟩ := D.exists_common_heckePolynomial_singleLift j p
  obtain ⟨hprim, y, hy, hy_ne, hp⟩ := D.singleLift_primitive_product_label (j := j) (q := p) (x := x) hc
  obtain ⟨hprim', y', hy', hy'_ne, hp'⟩ := D.singleLift_primitive_product_label (j := j) (q := p) (x := x) hc'
  have he := hH y hy hy_ne
  have he' := hH y' hy' hy'_ne
  have h_scaled := rigid_label_of_common_definite_eigen (ℓ := 2) (E := D.E) (w := D.chosenPlace x)
    (n := D.RowIndex ⊕ Fin D.t)
    (κ := ((D.descentPair TameChar.one j).columnCount, (D.descentPair TameChar.one j).detExp))
    (A := placeOver (D.chosenPlace x)) (d := card D.RowIndex) (B := P.q₂ D.towerExp)
    (D.singleLift TameChar.one j y).val.property (D.singleLift TameChar.one j y').val.property
    he he' (D.chosenPlace x).isPlaceOver_placeOver (D.two_is_unit_at_chosen x)
    hprim hprim' (NeZero.ne _) (D.q₂_lt_residue_card_sub_one x)
    (fun _ ↦ one_pow _) (fun _ ↦ one_pow _) hp hp'
  exact (scaleRootsEquiv _).injective h_scaled

end Data
end New

end
