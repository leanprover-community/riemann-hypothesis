module

import Lib.General.NumberTheory.FrobeniusOrbits
import New.OneLift.ComparisonOperator.ExchangeData
public import Lib.GaloisRep.LocalGlobal.LocalFormTypes
public import Lib.Weil.Unramified.HeckeTransfer
public import New.Determinant.Chain.ChainNorms
public import New.Spanning.Multiplicities.HeckeEigensystems

/-!
# Product labels of the initial space of the lower chain

The initial space Y₀ need not be definite. An occurrence of a primitive label in a fixed Hecke
eigensystem on Y₀ maps to a nonzero eigenform on the definite endpoint Yₘ of the untwisted chain.
There the original label and the auxiliary block characters give its product label.
-/

public section

namespace New.Data
open NumberField Matrix LevelPlaces
open scoped BigOperators Classical

variable {P : Parameters} (D : Data P)

set_option maxHeartbeats 1500000 in
theorem hasParahoricType_lowerChain_one
    (x : (D.levelPlaces (TameChar.one : D.TameChar)).ChosenIndex)
    (y : D.principalForms (D.spaceY 0)) :
    HasParahoricType
      ((D.lowerChain (TameChar.one : D.TameChar) y).val)
      ((D.levelPlaces (TameChar.one : D.TameChar)).apart.star_ne (.inl x) (.inl x))
      (BlockIndex.firstBlock D.m) (blockNumber D.m) 1
      (fun l : Fin D.m => D.chainTamePart (TameChar.one : D.TameChar) l (D.chosenPlace x))
      (fun a => (D.lowerChain (TameChar.one : D.TameChar)
        (D.principalRep (D.spaceY 0) (Pi.mulSingle x a) y)).val) := by
  classical
  let θ : D.TameChar := TameChar.one
  let O := D.levelPlaces θ
  refine ⟨blockNumber_eq_zero_iff _, ?_⟩
  intro k a hk ha
  let z : O.ChosenIndex ⊕ O.TwistIndex := .inl x
  let g : D.LevelReductionsY θ D.m := Pi.mulSingle z (reduceGL k)
  let a' : GL D.RowIndex (ResField (D.chosenPlace x)) := a
  let q : D.chosenGL := Pi.mulSingle x a'
  let K : stdLevel D.E (D.Y D.m) :=
    ⟨ofSplitPlace (O.apart.star_ne z z) k, by simp; exact k.property⟩
  have hred : stdLevel.reduceFamily O.placeAt K = g :=
    reduceFamily_ofSplitPlace (w := O.placeAt) z k
  have htri (j : O.ChosenIndex ⊕ O.TwistIndex) : (g j).val.BlockTriangular (blockNumber D.m) := by
    by_cases hj : j = z
    · subst j
      have hkt : (reduceGL k).val.BlockTriangular (blockNumber D.m) := hk
      simpa only [g, Pi.mulSingle_eq_same] using hkt
    · simpa only [g, Pi.mulSingle_eq_of_ne hj, Units.val_one] using (Matrix.blockTriangular_one : (1 : Matrix (D.Y D.m) (D.Y D.m) (ResField (O.placeAt j))).BlockTriangular (blockNumber D.m))
  have hfirst (j : O.ChosenIndex) :
      (g (.inl j)).val.submatrix (BlockIndex.firstBlock D.m) (BlockIndex.firstBlock D.m) =
        (q j).val := by
    by_cases hj : j = x
    · subst j
      rw [show g (.inl x) = reduceGL k from Pi.mulSingle_eq_same _ _,
        show q x = a' from Pi.mulSingle_eq_same _ _]
      exact ha
    · have hne : (Sum.inl j : O.ChosenIndex ⊕ O.TwistIndex) ≠ z :=
        fun h => hj (Sum.inl.inj h)
      let j' : Σ i : Fin 2, D.ChosenPlace i := j
      let x' : Σ i : Fin 2, D.ChosenPlace i := x
      have hneq : j' ≠ x' := hj
      have hq : q j' = 1 := by
        change (Pi.mulSingle x' a' : D.chosenGL) j' = 1
        exact Pi.mulSingle_eq_of_ne (M := fun w : Σ i : Fin 2, D.ChosenPlace i =>
          GL D.RowIndex (ResField (D.chosenPlace w))) hneq a'
      change (g (.inl j)).val.submatrix (BlockIndex.firstBlock D.m) (BlockIndex.firstBlock D.m) =
        (q j').val
      rw [show g (.inl j) = 1 from Pi.mulSingle_eq_of_ne hne _, hq, Units.val_one, Units.val_one]
      exact Matrix.submatrix_one _ (BlockIndex.firstBlock D.m).injective
  have he := D.algFormRep_lowerChain θ q y K g hred htri hfirst
  have hcoef :
      (∏ j : O.ChosenIndex ⊕ O.TwistIndex, ∏ l : Fin D.m,
        D.chainTamePart θ l (O.placeAt j) ((g j).val.toSquareBlock (blockNumber D.m) l.succ).det) =
      ∏ l : Fin D.m, D.chainTamePart θ l (D.chosenPlace x)
        (blockHom (blockNumber D.m) l.succ ⟨reduceGL k, hk⟩).det.val := by
    rw [Finset.prod_eq_single z]
    · apply Finset.prod_congr rfl
      intro l _
      rw [show g z = reduceGL k from Pi.mulSingle_eq_same _ _]
      rfl
    · intro j hj hjz
      rw [Finset.prod_eq_one]
      intro l hl
      rw [show g j = 1 by simp [g, Pi.mulSingle_eq_of_ne hjz]]
      have hD : (((1 : GL (D.Y D.m) (ResField (O.placeAt j))).val).toSquareBlock
          (blockNumber D.m) l.succ).det = 1 := by
        change (blockHom (blockNumber D.m) l.succ 1).det.val = _
        simp
      rw [hD, map_one]
    · simp
  have hv := congrArg Subtype.val he
  rw [hcoef] at hv
  rw [MulChar.one_apply a.det.isUnit, one_smul]
  exact hv

end New.Data

namespace New.Data
open NumberField Space
open scoped Classical
variable {P : Parameters} (D : Data P)

theorem chainTamePart_one_eq (j : ℕ) (w : FinPlace D.E) :
    D.chainTamePart TameChar.one j w = D.chiMLocal w ^ ((j + 1 : ℕ) : ℤ) := by
  have ht : (TameChar.one : D.TameChar).tamePart w = 1 :=
    (TameChar.one : D.TameChar).tamePart_eq_one w
      (by simp [toAutChar_one_and_toTwist_one_and_Q_one])
  simp [liftTamePart, TameChar.pow, ht]

theorem chainTamePart_one_injective (w : FinPlace D.E) (hw : D.IsChosen w) :
    Function.Injective (fun l : Fin D.m => D.chainTamePart TameChar.one l w) := by
  intro a b hab
  by_contra hne
  have hv : a.val ≠ b.val := fun h => hne (Fin.ext h)
  let z : ℤ := ((a.val + 1 : ℕ) : ℤ) - ((b.val + 1 : ℕ) : ℤ)
  have hz : z ≠ 0 := by dsimp [z]; omega
  have hzlim : z.natAbs ≤ 8 * D.m := by
    have ha := a.isLt
    have hb := b.isLt
    dsimp [z]
    omega
  have h := (D.chiMLocal_zpow_ne_one_iff_isChosen z hz hzlim w).2 hw
  apply h
  change D.chiMLocal w ^ z = 1
  change D.chainTamePart TameChar.one a w = D.chainTamePart TameChar.one b w at hab
  rw [D.chainTamePart_one_eq, D.chainTamePart_one_eq] at hab
  exact (zpow_sub _ _ _).trans (div_eq_one.mpr hab)

theorem chainTamePart_one_pow_eq_one (j : ℕ) (w : FinPlace D.E) :
    D.chainTamePart TameChar.one j w ^ P.q₂ D.towerExp = 1 := by
  have ht : (TameChar.one : D.TameChar).tamePart w = 1 :=
    (TameChar.one : D.TameChar).tamePart_eq_one w
      (by simp [toAutChar_one_and_toTwist_one_and_Q_one])
  exact D.chiMLocal_zpow_mul_pow_eq_one _ (by simp [TameChar.pow, ht])

end New.Data

namespace New.Data
open NumberField Space SiegelWeil
open scoped Classical

variable {P : Parameters} (D : Data P)

/-- The one-step characters for the untwisted chain are unramified off the chosen places. -/
theorem charUnramifiedAt_rankTwist_one_of_splitOffLevel (j : ℕ) (n : Type*) [Fintype n]
    {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) :
    CharUnramifiedAt (rankTwist (D.chainChar TameChar.one j) n).baseChange.finPart w := by
  obtain ⟨h1, h2⟩ : w ∉ Set.range D.chosenPlace ∧ star w ∉ Set.range D.chosenPlace := by
    simpa only [Set.mem_union, Set.mem_preimage, not_or] using hw.notMem_conjClosure
  have hN₁ : ¬ D.IsChosen w := by simpa only [D.range_chosenPlace, Set.mem_ofPred_eq] using h1
  have hN₂ : ¬ D.IsChosen (star w) := by simpa only [D.range_chosenPlace, Set.mem_ofPred_eq] using h2
  have ht (v : FinPlace D.E) : (TameChar.one : D.TameChar).tamePart v = 1 :=
    (TameChar.one : D.TameChar).tamePart_eq_one v (by simp [toAutChar_one_and_toTwist_one_and_Q_one])
  apply D.hasWeight_liftChar.hasWeight_rankTwist.charUnramifiedAt <;>
    simp [liftTamePart, TameChar.pow, ht, D.chiMLocal_eq_one_of_not_isChosen hN₁,
      D.chiMLocal_eq_one_of_not_isChosen hN₂]

theorem datumY_one_projOn_eq_of_splitOffLevel (j : ℕ) {w : FinPlace D.E}
    (hw : D.IsSplitOffLevel w) :
    ((D.spaceY j).hom (D.spaceY (j+1))).projOn {w} (D.datumY TameChar.one j) =
      D.datumY TameChar.one j := by
  have hdisj : Disjoint (D.twistModulus TameChar.one 1).places.conjClosure {w} := by
    simpa [places_twistModulus, ← D.range_chosenPlace, toAutChar_one_and_toTwist_one_and_Q_one] using hw.notMem_conjClosure
  simp only [datumY, pointDatumY, projOn_integrated]
  rw [projOn_schrodingerOp_vacElem _ hdisj]

/-- Any particular eigensystem at Y₀ gives common Hecke scalar functions at
every point of the actual injective lower chain. The choice of function
precedes the form y. -/
theorem exists_common_heckePolynomial_lowerChainUpTo
    (p : FinPlace D.E × ℕ → ℂ) {w : FinPlace D.E} (hw : D.IsSplitOffLevel w)
    (j : ℕ) (hj : j ≤ D.m) :
    ∃ F : ℂ → ℂ, ∀ y ∈ D.eigenPart (D.spaceY 0) p,
      HasHeckePolynomial ((D.spaceY j).formRep _) hw.isSplit F
        (D.lowerChainUpTo TameChar.one j y) := by
  induction j with
  | zero =>
    refine ⟨heckePolyEval D.RowIndex w (fun i : ℕ => p (w,i)), fun y hy => ?_⟩
    exact D.hasHeckePolynomial_of_mem_eigenPart (D.spaceY 0) hy hw
  | succ j ih =>
    obtain ⟨F,hF⟩ := ih (Nat.le_of_succ_le hj)
    have hlt : j < D.m := hj
    have hc : Fintype.card (D.Y (j+1)) = Fintype.card (D.Y j) + D.t := by
      change Fintype.card (D.Y j ⊕ Fin D.t) = _
      simp
    let a := rankTwist (D.chainChar TameChar.one (j+1)) (D.Y j)
    let b := rankTwist (D.chainChar TameChar.one (j+1)) (D.Y (j+1))
    refine ⟨fun X => qPochhammer w.q D.t (a.frobValue (D.Y j) w * X) *
      F (w.q ^ D.t * a.frobValue (D.Y j) w / b.frobValue (D.Y (j+1)) w * X), fun y hy => ?_⟩
    have hstep := SiegelWeil.hasHeckePolynomial_formLift hc
      (D.charUnramifiedAt_rankTwist_one_of_splitOffLevel (j+1) (D.Y j) hw)
      (D.charUnramifiedAt_rankTwist_one_of_splitOffLevel (j+1) (D.Y (j+1)) hw)
      hw.isSplit (D.datumY_one_projOn_eq_of_splitOffLevel j hw)
      (D.isArrow_thetaKernelY_datumY TameChar.one hlt) (hF y hy)
    have hval : D.lowerChainUpTo TameChar.one (j+1) y =
        D.liftY TameChar.one j (D.lowerChainUpTo TameChar.one j y) := rfl
    rw [hval]
    unfold liftY
    rw [LinearMap.smul_apply]
    constructor
    · exact Submodule.smul_mem _ _ hstep.1
    · intro X
      rw [map_smul, hstep.2 X, smul_comm]


/-- Spherical data at the actual definite endpoint, as functions on its adelic group. -/
theorem exists_common_heckePolynomial_lowerChain
    (p : FinPlace D.E × ℕ → ℂ) :
    ∃ F : FinPlace D.E → ℂ → ℂ, ∀ y ∈ D.eigenPart (D.spaceY 0) p,
      ∀ w (hw : D.IsSplitOffLevel w),
      HasHeckePolynomial
        (rightRegular ℂ (Gf D.E (D.Y D.m)) (WeylIndex (D.Y D.m) D.columnsY → ℂ))
        hw.isSplit (F w) (D.lowerChain TameChar.one y).val := by
  classical
  let F : FinPlace D.E → ℂ → ℂ := fun w =>
    if hw : D.IsSplitOffLevel w then
      (D.exists_common_heckePolynomial_lowerChainUpTo p hw D.m le_rfl).choose
    else 0
  refine ⟨F, fun y hy w hw => ?_⟩
  simp only [F, dite_eq_left hw]
  exact (New.hasHeckePolynomial_toAlgForm_iff _ D.isHCParam_paramY).2
      ((D.exists_common_heckePolynomial_lowerChainUpTo p hw D.m le_rfl).choose_spec y hy)

end New.Data

namespace New.Data
open NumberField Matrix Space LevelPlaces Polynomial
open scoped Classical

variable {P : Parameters} (D : Data P)

set_option maxHeartbeats 1000000 in
theorem lowerChain_one_product_label
    (x : Σ i : Fin 2, D.ChosenPlace i)
    (y : D.principalForms (D.spaceY 0)) {c : (ResField (D.chosenPlace x))[X]}
    (hc : IsPrimitivePolynomial (Fintype.card D.RowIndex) c)
    (h_idem : (Representation.asAlgebraHom
      ((D.principalRep (D.spaceY 0)).comp (MonoidHom.mulSingle _ x)))
      (labelIdem D.RowIndex c) y ≠ 0) :
    HasProductLabel (w := D.chosenPlace x) (D.lowerChain TameChar.one y).val
      ((D.levelPlaces (TameChar.one : D.TameChar)).apart.star_ne (.inl x) (.inl x))
      (faithfulChar (ResField (D.chosenPlace x))) (Fintype.card D.RowIndex)
      (c.scaleRoots (charName (faithfulChar (ResField (D.chosenPlace x))) 1).val)
      (fun l : Fin D.m => D.chainTamePart TameChar.one l (D.chosenPlace x))
      (fun l : Fin D.m => Fintype.card {i : D.Y D.m // blockNumber D.m i = l.succ}) := by
  let L := (AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m)).subtype ∘ₗ
    D.lowerChain TameChar.one
  have hL : Function.Injective L := by
    intro y z h
    apply D.lowerChainAtLevel_injective 1
    apply Subtype.ext
    apply Subtype.ext
    exact h
  have hchosen : D.IsChosen (D.chosenPlace x) := by
    change D.chosenPlace x ∈ {w | D.IsChosen w}
    rw [← D.range_chosenPlace]
    exact ⟨x, rfl⟩
  refine HasParahoricType.hasProductLabel (w := D.chosenPlace x)
    (e := BlockIndex.firstBlock D.m) L hL h_idem ?_
    (D.chainTamePart_one_injective _ hchosen) ?_
  · have happ (a : GL D.RowIndex (ResField (D.chosenPlace x))) :
          L (((D.principalRep (D.spaceY 0)).comp (MonoidHom.mulSingle _ x)) a y) =
            (D.lowerChain TameChar.one (D.principalRep (D.spaceY 0) (Pi.mulSingle x a) y)).val := by
      change L (D.principalRep (D.spaceY 0) ((MonoidHom.mulSingle _ x) a) y) = _
      rw [MonoidHom.mulSingle_apply]
      rfl
    have heq := funext happ
    rw [heq]
    exact D.hasParahoricType_lowerChain_one x y
  intro l hr
  let T := faithfulChar (ResField (D.chosenPlace x))
  have hs : IsPrimitivePolynomial (Fintype.card D.RowIndex)
      (c.scaleRoots (charName T 1).val) :=
    hc.scaleRoots _ (charName_pow_eq_one (show (1 : MulChar (ResField (D.chosenPlace x)) ℂ) ^ (1 : ℕ) = 1 by simp))
      (by simp : (1 : ℕ)^2 ∣ Nat.card (ResField (D.chosenPlace x)) - 1)
  apply hs.2.1.not_isRoot_of_natDegree_ne_one _ hr
  rw [hs.1.2.2.1, D.card_rowIndex]
  obtain ⟨e, he⟩ := D.exists_r_eq_three_pow
  rw [he, pow_succ]
  have hp : 0 < (3 : ℕ) ^ e := pow_pos (by decide) _
  omega

private theorem y0_isEigenform_of_hasHeckePolyAt
    {n M : Type} [Fintype n] [DecidableEq n]
    {f : Gf D.E n → M → ℂ} (hf : f ≠ 0) {Q : FinPlace D.E → ℂ[X]}
    (h : ∀ (w : FinPlace D.E) (hw : D.IsSplitOffLevel w), HasHeckePolyAt f w hw.isSplit (Q w)) :
    IsEigenform f Q := by
  classical
  let S := Finset.image D.chosenPlace ⊤
  refine ⟨hf, ?_⟩
  filter_upwards [S.eventually_cofinite_notMem, S.finite_toSet.star.eventually_cofinite_notMem]
    with w h₁ h₂ hq
  have hs := isSplit_of_q_prime hq
  have hw : D.IsSplitOffLevel w := by
    refine ⟨hs, ?_⟩
    have h₂' : star w ∉ S := by simpa using h₂
    simp_all [S, Set.mem_union]
  exact ⟨hs, h w hw⟩


/-- A common actual definite Hecke eigensystem for every nonzero Y₀ constituent over p. -/
theorem exists_isEigenform_lowerChain_one
    (p : FinPlace D.E × ℕ → ℂ) :
    ∃ H : FinPlace D.E → ℂ[X], ∀ y ∈ D.eigenPart (D.spaceY 0) p,
      y ≠ 0 → IsEigenform (D.lowerChain TameChar.one y).val H := by
  classical
  obtain ⟨F, hF⟩ := D.exists_common_heckePolynomial_lowerChain p
  let R := rightRegular ℂ (Gf D.E (D.Y D.m)) (WeylIndex (D.Y D.m) D.columnsY → ℂ)
  choose! t ht using fun w (hw : D.IsSplitOffLevel w) =>
    exists_heckeSplit_eq_smul (hw := hw.isSplit) (π := R) (F w)
  refine ⟨fun w => heckePoly w.q (Fintype.card (D.Y D.m)) (t w), fun y hy hy0 => ?_⟩
  apply D.y0_isEigenform_of_hasHeckePolyAt
  · intro hz
    apply hy0
    apply D.lowerChainAtLevel_injective 1
    apply Subtype.ext
    apply Subtype.ext
    change (D.lowerChain TameChar.one y).val = (D.lowerChain TameChar.one 0).val
    simpa only [map_zero, ZeroMemClass.coe_zero] using hz
  · intro w hw
    have h := hF y hy w hw
    exact ⟨h.1, t w, rfl, ht w hw _ h⟩


/-- An occurrence lifts to an actual nonzero definite eigenform with its explicit product label.
The polynomial H is chosen before the primitive label and depends only on p. -/
theorem exists_product_label_witness_lowerChain_one
    (p : FinPlace D.E × ℕ → ℂ)
    (x : Σ i : Fin 2, D.ChosenPlace i) :
    ∃ H : FinPlace D.E → ℂ[X], ∀ c : (ResField (D.chosenPlace x))[X],
      (IsPrimitivePolynomial (Fintype.card D.RowIndex) c ∧
        ∃ y ∈ D.eigenPart (D.spaceY 0) p,
          (Representation.asAlgebraHom
            ((D.principalRep (D.spaceY 0)).comp (MonoidHom.mulSingle _ x)))
            (labelIdem D.RowIndex c) y ≠ 0) →
      ∃ y ∈ D.eigenPart (D.spaceY 0) p,
        IsEigenform (D.lowerChain TameChar.one y).val H ∧
        HasProductLabel (w := D.chosenPlace x) (D.lowerChain TameChar.one y).val
          ((D.levelPlaces (TameChar.one : D.TameChar)).apart.star_ne (.inl x) (.inl x))
          (faithfulChar (ResField (D.chosenPlace x))) (Fintype.card D.RowIndex)
          (c.scaleRoots (charName (faithfulChar (ResField (D.chosenPlace x))) 1).val)
          (fun l : Fin D.m => D.chainTamePart TameChar.one l (D.chosenPlace x))
          (fun l : Fin D.m => Fintype.card {i : D.Y D.m // blockNumber D.m i = l.succ}) := by
  obtain ⟨H, hH⟩ := D.exists_isEigenform_lowerChain_one p
  refine ⟨H, fun c ⟨hc, y, hy, hidem⟩ => ⟨y, hy, hH y hy ?_, D.lowerChain_one_product_label x y hc hidem⟩⟩
  intro h
  subst y
  exact hidem (by simp)


end New.Data
