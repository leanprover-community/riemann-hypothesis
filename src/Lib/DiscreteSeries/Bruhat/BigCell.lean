module

public import Lib.DiscreteSeries.Bruhat.FloorMeasures
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.BigCell

/-!
# The big cell: Bruhat decomposition of terms with non-zero leading minors, and its freeness

The big cell of the Bruhat decomposition for the unipotent group `𝖴` = `New.Shape.Form.besselU`
(isometries that are block upper unitriangular in the basis below), over a ring with involution.
The existence, uniqueness, and integrality results are delegated to Tau Ceti.

* `New.Filling.exists_big_cell_decomp`: over a field, if the leading minors `δ_1, …, δ_{n-1}` of
  `Z(γ)` are nonzero, then `γ ∈ 𝖴 w_p σ 𝖴` with `σ` fixing the hyperbolic pairs. Here `n = ϱ + 1`.
* `New.Filling.big_cell_unique`: for a fixed `σ` fixing the hyperbolic pairs, the element
  `v₁ w_p σ v₂⁻¹` determines `p a` for `a < ϱ` and `(v₁, v₂) ∈ 𝖴 × 𝖴`.
* `New.Filling.big_cell_factors_mem_intGL`: for a form that is unimodular over a subring `R` closed
  under `star` (`IsStarStable R`), the factors of an element of `GL(R)` in `𝖴 w_p σ 𝖴` whose
  parameters `p a` have inverses in `R` lie in `GL(R)`.

`Z(γ)` = `New.Shape.Form.frameGram T γ` is the matrix of products of the frame
`(e_0, …, e_{ϱ-1}, z)` with its image, indexed by `Fin n`; its last index `𝔰.top` is the one of `z`.
`New.Floors.FloorGroups.weylElem j p` (`w_p`) sends `e_a` to `p a • e*_a` and `e*_a` to
`(star (p a))⁻¹ • e_a` on the first `j` hyperbolic pairs, and `New.Shape.Form.floorGroup j` is the
group of isometries that fix these pairs. The floor `j` is the `j`-th hyperbolic pair `(e_j, e*_j)`.

Notions from other files:
* `New.Shape.BesselIndex`: The index set of the basis: `inl a` for e_a, `inr (inl _)` for the middle
  vectors, among them z, and `inr (inr a)` for e*_a.
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.

## Relation to the literature

This is a case of the known Bruhat decomposition of a unitary group on its big cell. See
`Lib.DiscreteSeries.Bruhat.ComplexPlace`.
-/

@[expose] public section

open Matrix New.Floors FloorGroups Sum Function Fin

namespace New.Filling

variable {A : Type} [CommRing A] {𝔰 : Shape} {T : 𝔰.Form A}

/-- `T.splitGram` agrees with Tau Ceti's `TauCeti.splitGram 𝔰.ϱ T`. -/
private lemma splitGram_eq_tauCeti : T.splitGram = TauCeti.splitGram 𝔰.ϱ T :=
  (TauCeti.splitGram_eq_fromBlocks 𝔰.ϱ T).symm

/-- In the block decomposition `(e, (middle, e*))` of `T.splitGram`, the middle row block has `T`
on the middle columns and zeros on the isotropic blocks, restricting the matrix product sum to
`MiddleIndex`. -/
private lemma splitGram_mul_apply_inr_inl (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)
    (m : 𝔰.MiddleIndex) (j : 𝔰.BesselIndex) :
    (T.splitGram * M) (inr (inl m)) j = ∑ m' : 𝔰.MiddleIndex, T m m' * M (inr (inl m')) j := by
  rw [splitGram_eq_tauCeti, TauCeti.splitGram_mul_apply_middle]

section WeylAndFrame

variable [StarRing A] {σ : T.G} {p : ℕ → Aˣ}

/-- Let `σ` fix all hyperbolic pairs (`σ ∈ floorGroup ϱ`), and let `w_p` send `e_a` to `p a • e*_a`
and `e*_a` to `(star (p a))⁻¹ • e_a`. In the blocks `(e, (middle, e*))` the matrix of `w_p σ`
consists of the diagonal matrices of `w_p` in the places `(e, e*)` and `(e*, e)` and of the middle
block of `σ`. -/
theorem coe_weylElem_mul (hσ : σ ∈ floorGroup 𝔰.ϱ) :
    ((weylElem 𝔰.ϱ p * σ : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) =
      fromBlocks 0 (fromCols 0 (diagonal fun a : Fin 𝔰.ϱ ↦ star ((p a)⁻¹ : Aˣ).val))
        (fromRows 0 (diagonal fun a : Fin 𝔰.ϱ ↦ (p a).val))
        (fromBlocks (σ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A).toBlocks₂₂.toBlocks₁₁ 0 0 0) := by
  -- On each hyperbolic pair, both rows of σ agree with the identity before the Weyl action.
  ext i j
  rw [Subgroup.coe_mul, Units.val_mul]
  change ((weylOn (· < 𝔰.ϱ) (fun k ↦ (p k : A)) : T.G).val.val *ᵥ (fun k ↦ σ.val.val k j)) i = _
  rw [weylOn_mulVec_apply]
  rcases i with a | m | a
  · have ha : ¬2 * 𝔰.ϱ - (a : ℕ) < 𝔰.ϱ := by omega
    simp only [floorOf.eq_1, is_lt, Units.isUnit, and_self, ↓reduceIte, BesselIndex.level,
      oppositeIndex.eq_1, eStar, elim_inr, ha, ↓inverse_star_unit]
    rw [floorGroup_apply_row hσ (eStar a) j a.is_lt a.is_lt]
    rcases j with b | n | b <;> simp [Matrix.one_apply, diagonal_apply, eStar, mul_ite]
  · have hm : ¬floorOf (inr (inl m) : 𝔰.BesselIndex) < 𝔰.ϱ := by
      cases m <;> simp [Shape.n]
    simp only [hm, Units.isUnit, and_true, and_self, ↓reduceIte]
    rcases j with b | n | b
    · rw [mem_floorGroup.1 hσ _ (inl b) b.is_lt]; simp
    · rfl
    · rw [mem_floorGroup.1 hσ _ (eStar b) b.is_lt]; simp
  · simp only [floorOf.eq_2, is_lt, Units.isUnit, and_self, ↓reduceIte, BesselIndex.level,
      oppositeIndex.eq_2, elim_inl]
    rw [floorGroup_apply_row hσ (inl a) j a.is_lt a.is_lt]
    rcases j with b | n | b <;> simp [Matrix.one_apply, diagonal_apply, mul_ite]

/-- Let `w_p` be the Weyl element sending `e_a ↦ p a · e*_a` and `e*_a ↦ e_a / star (p a)` for
`a < ϱ` and fixing the other basis vectors, and let `σ` fix all hyperbolic pairs. Then `Z(w_p σ)`,
the matrix of products of the frame `(e_0, …, e_{ϱ-1}, z)` with its image under `w_p σ`, is
diagonal. Its diagonal entries are `p 0, …, p (ϱ - 1)` followed by the entry of `Z(σ)` at
`(z, z)`. -/
theorem frameGram_weylElem_mul (hσ : σ ∈ floorGroup 𝔰.ϱ) :
    T.frameGram (weylElem 𝔰.ϱ p * σ).val = diagonal (n := Fin (𝔰.ϱ + 1))
      (snoc (fun a : Fin 𝔰.ϱ ↦ (p a).val) (T.frameGram σ 𝔰.top 𝔰.top)) := by
  refine Matrix.ext fun i k ↦ ?_
  rw [frameGram, submatrix_apply, coe_weylElem_mul hσ, Shape.besselFrame]
  cases i using Fin.lastCases with
  | last =>
    rw [snoc_last]
    cases k using Fin.lastCases with
    | last =>
      rw [snoc_last, diagonal_apply_eq, snoc_last, frameGram, submatrix_apply, Shape.besselFrame,
        snoc_last, splitGram_mul_apply_inr_inl, splitGram_mul_apply_inr_inl]
      rfl
    | cast k =>
      rw [snoc_castSucc, diagonal_apply_ne _ (castSucc_lt_last k).ne', splitGram_mul_apply_inr_inl]
      exact Finset.sum_eq_zero fun m' _ ↦ by
        simp only [fromBlocks_apply₂₁, fromRows_apply_inl, Matrix.zero_apply, mul_zero]
  | cast i =>
    rw [snoc_castSucc]
    cases k using Fin.lastCases with
    | last =>
      rw [snoc_last, diagonal_apply_ne _ (castSucc_lt_last i).ne, splitGram_mul_apply_inl]
      simp only [eStar, fromBlocks_apply₂₂, fromBlocks_apply₂₁, Matrix.zero_apply]
    | cast k =>
      rw [snoc_castSucc, splitGram_mul_apply_inl]
      simp only [eStar, fromBlocks_apply₂₁, fromRows_apply_inr, diagonal_apply,
        Fin.castSucc_inj, snoc_castSucc]

/-- Let `w_p` (`weylElem ϱ p`) be the Weyl element sending `e_a ↦ p_a e*_a` and
`e*_a ↦ e_a / star (p_a)` for `a < ϱ` and fixing the other basis vectors. If `σ ∈ floorGroup ϱ`
(it fixes all hyperbolic pairs) and `l ≤ ϱ`, then the leading minor `δ_l` of `Z(w_p σ)` is the
product `p 0 ⋯ p (l - 1)`. Here `Z(w_p σ)` is the matrix of products of the frame with its image,
and `δ_l` is the determinant of its upper left block of order `l`. -/
theorem leadingMinor_weylElem_mul (hσ : σ ∈ floorGroup 𝔰.ϱ) (l : Fin (𝔰.ϱ + 1)) :
    leadingMinor (T.frameGram (weylElem 𝔰.ϱ p * σ).val) l.castSucc =
      ∏ a : Fin l, (p a).val := by
  rw [frameGram_weylElem_mul hσ, leadingMinor, submatrix_diagonal _ _ (castLE_injective _),
    det_diagonal]
  exact Finset.prod_congr rfl fun a _ ↦ snoc_castSucc (α := fun _ ↦ A) _ _ (a.castLE l.is_le)

/-- Let `Z(γ)` (`frameGram`) be the (ϱ+1)×(ϱ+1) matrix of the products h(f_j, γ f_l) of the frame
f = (e_0, …, e_{ϱ-1}, z) with its image under γ. Let `w_p` (`weylElem ϱ p`) be the Weyl element
sending e_a ↦ p_a e*_a and e*_a ↦ e_a/p̄_a for a < ϱ and fixing the other basis vectors. If
`σ ∈ floorGroup ϱ` (it fixes all hyperbolic pairs) and the entry of `Z(σ)` at `(z, z)` is `p ϱ`,
then for every `l : Fin (n + 1)`, i.e. 0 ≤ l ≤ ϱ + 1, the leading minor of order `l` of `Z(w_p σ)`
is `p 0 ⋯ p (l - 1)`. -/
theorem leadingMinor_weylElem_mul_of_last_entry (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (h_last : T.frameGram σ 𝔰.top 𝔰.top = p 𝔰.ϱ) (l : Fin (𝔰.n + 1)) :
    leadingMinor (T.frameGram (weylElem 𝔰.ϱ p * σ).val) l = ∏ a ∈ Finset.range l, (p a).val := by
  rw [frameGram_weylElem_mul hσ, h_last, Finset.prod_range]
  have h_diag : snoc (fun a : Fin 𝔰.ϱ ↦ (p a).val) (p 𝔰.ϱ).val = fun a : Fin 𝔰.n ↦ (p a).val :=
    funext (lastCases (snoc_last ..) (fun a ↦ snoc_castSucc ..))
  rw [h_diag, leadingMinor, submatrix_diagonal _ _ (castLE_injective l.is_le), det_diagonal]
  rfl

/-- If `x a` and its inverse lie in `R` for every `a` with `P a` (`Ring.inverse` is `0` at
non-units), then `weylOn P x` lies in `GL(R)`: this is the isometry that sends `e_a` to
`x a • e*_a` and `e*_a` to `(star (x a))⁻¹ • e_a` on those floors `a` where `P a` holds
and `x a` is a unit and fixes all other basis vectors. -/
lemma weylOn_mem_intGL {R : Subring A} [IsStarStable R]
    {P : ℕ → Prop} {x : ℕ → A} (hx : ∀ a : ℕ, P a → x a ∈ R ∧ Ring.inverse (x a) ∈ R) :
    (weylOn P x : T.G).val ∈ intGL 𝔰.BesselIndex R := by
  have h_integral (v : ℕ → A) (hv : ∀ a : ℕ, P a → v a ∈ R ∧ Ring.inverse (v a) ∈ R) :
      IsIntMatrix R (weylOn P v : T.G).val.val := by
    intro a b
    simp only [weylOn, of_apply]
    split_ifs with h_swap
    exacts [(hv _ h_swap.1).1,
      by rw [Ring.inverse_star]; exact IsStarStable.star_mem (hv _ h_swap.1).2,
      zero_mem R, one_mem R, zero_mem R]
  refine mem_intGL.2 ⟨h_integral x hx, ?_⟩
  change IsIntMatrix R (weylOn P (star x) : T.G).val.val
  exact h_integral (star x) fun a ha ↦
    ⟨IsStarStable.star_mem (hx a ha).1,
      by rw [Pi.star_apply, Ring.inverse_star]; exact IsStarStable.star_mem (hx a ha).2⟩

end WeylAndFrame

/-! ### Bridge to Tau Ceti's big cell API -/

private lemma floorOf_eq_besselFloor (i : 𝔰.BesselIndex) :
    floorOf i = TauCeti.besselFloor i := by
  rcases i with a | (k | ⟨⟩) | a <;> simp [floorOf]

private lemma level_eq_splitLevel (i : 𝔰.BesselIndex) :
    BesselIndex.level i = TauCeti.splitLevel i := by
  rcases i with a | m | a <;> simp [BesselIndex.level]

private lemma besselFrame_eq_tauCeti (a : Fin (𝔰.ϱ + 1)) :
    𝔰.besselFrame a = TauCeti.besselFrame a := by
  induction a using Fin.lastCases <;> simp [Shape.besselFrame]

private lemma frameGram_eq_tauCeti (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) :
    T.frameGram M = Matrix.frameGram T M := by
  ext a b
  rw [Shape.Form.frameGram, submatrix_apply, Matrix.frameGram_apply, splitGram_eq_tauCeti,
    besselFrame_eq_tauCeti, besselFrame_eq_tauCeti]

section TauCetiBigCell

variable [StarRing A] {σ : T.G} {p q : ℕ → Aˣ}

/-- Canonical group isomorphism identifying `T.G` with `unitaryGroupOf (TauCeti.splitGram 𝔰.ϱ T)`.
-/
private def toTauG : T.G ≃* unitaryGroupOf (TauCeti.splitGram 𝔰.ϱ T) :=
  MulEquiv.subgroupCongr (congrArg unitaryGroupOf splitGram_eq_tauCeti)

private lemma mem_besselU_iff_tauCeti {g : T.G} :
    g ∈ T.besselU ↔ toTauG g ∈ TauCeti.besselU 𝔰.ϱ T := by
  rw [mem_besselU, TauCeti.mem_besselU_iff_forall_le]
  exact forall₂_congr fun i j ↦ by rw [level_eq_splitLevel i, level_eq_splitLevel j]; rfl

private lemma mem_floorGroup_iff_tauCeti {l : ℕ} {g : T.G} :
    g ∈ floorGroup l ↔ toTauG g ∈ TauCeti.floorFixingSubgroup 𝔰.ϱ T l := by
  rw [mem_floorGroup, TauCeti.mem_floorFixingSubgroup]
  exact forall₂_congr fun _ j ↦ by rw [floorOf_eq_besselFloor j]; rfl

private lemma mem_intGL_iff_mem_besselCongruenceSubgroup_one {R : Subring A} {g : T.G} :
    g.val ∈ intGL 𝔰.BesselIndex R ↔ toTauG g ∈ TauCeti.besselCongruenceSubgroup 𝔰.ϱ T R 1 := by
  rw [mem_intGL, TauCeti.mem_besselCongruenceSubgroup_one, Subring.mem_matrix, Subring.mem_matrix]
  rfl

private lemma isHermitian_of_splitGram_conjTranspose (hT : T.splitGramᴴ = T.splitGram) :
    T.IsHermitian := by
  ext i j
  exact congrFun₂ hT (inr (inl i)) (inr (inl j))

private lemma toTauG_weylElem (p : ℕ → Aˣ) :
    toTauG (weylElem 𝔰.ϱ p : T.G) = TauCeti.splitWeylElement 𝔰.ϱ (fun a : Fin 𝔰.ϱ ↦ p a) T := by
  refine Subtype.ext (Units.ext ?_)
  have h := coe_weylElem_mul (T := T) (p := p) (one_mem (floorGroup 𝔰.ϱ))
  rw [mul_one] at h
  change ((weylElem 𝔰.ϱ p : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) = _
  rw [h, TauCeti.coe_splitWeylElement]
  ext (a | m | a) (b | n | b) <;>
    simp [diagonal_apply, Matrix.one_apply, Units.coe_star_inv, toBlocks₂₂, toBlocks₁₁]

/-- The normal form on the big cell over a field: if the leading minors `δ_1, …, δ_{n-1}` of the
matrix `Z(γ)` of products of the frame with its image are nonzero (the index also allows `δ_0 = 1`),
then `γ = u⁻¹ w_p σ u'`. Here `u`, `u'` are in the unipotent group `𝖴`, `σ` fixes all hyperbolic
pairs, and `w_p = weylElem ϱ p`, for units `p a`, sends e_a ↦ p_a e*_a and e*_a ↦ e_a/p̄_a for
a < ϱ and fixes the other basis vectors. -/
theorem exists_big_cell_decomp {A : Type} [Field A] [StarRing A] {T : 𝔰.Form A}
    [hT : IsHermitianUnit T.splitGram] {γ : T.G}
    (h_minor : ∀ l : Fin 𝔰.n, leadingMinor (T.frameGram γ) l.castSucc ≠ 0) :
    ∃ u ∈ T.besselU, ∃ u' ∈ T.besselU, ∃ p : ℕ → Aˣ, ∃ σ ∈ T.floorGroup 𝔰.ϱ,
      γ = u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' := by
  -- Delegate to Tau Ceti's big cell decomposition and extend the Weyl parameters to `ℕ`.
  have hδ (i : Fin (𝔰.ϱ + 2)) (hi : (i : ℕ) ≤ 𝔰.ϱ) :
      Matrix.frameMinor T
        ((toTauG γ : GL 𝔰.BesselIndex A) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i ≠ 0 := by
    rw [Matrix.frameMinor_def, ← frameGram_eq_tauCeti]
    exact h_minor ⟨i, Nat.lt_succ_of_le hi⟩
  obtain ⟨u, hu, u', hu', p, σ, hσ, h_eq⟩ :=
    TauCeti.exists_eq_inv_mul_splitWeylElement_mul_mul
      (isHermitian_of_splitGram_conjTranspose hT.conjTranspose_eq) hδ
  let p' : ℕ → Aˣ := fun a ↦ if h : a < 𝔰.ϱ then p ⟨a, h⟩ else 1
  have hp' : (fun a : Fin 𝔰.ϱ ↦ p' a) = p := funext fun a ↦ dite_eq_left a.isLt
  rw [← toTauG.apply_symm_apply u, ← mem_besselU_iff_tauCeti] at hu
  rw [← toTauG.apply_symm_apply u', ← mem_besselU_iff_tauCeti] at hu'
  rw [← toTauG.apply_symm_apply σ, ← mem_floorGroup_iff_tauCeti] at hσ
  refine ⟨toTauG.symm u, hu, toTauG.symm u', hu', p', toTauG.symm σ, hσ, toTauG.injective ?_⟩
  rw [map_mul, map_mul, map_mul, map_inv, toTauG.apply_symm_apply, toTauG.apply_symm_apply,
    toTauG.apply_symm_apply, toTauG_weylElem, hp', ← mul_assoc]
  exact h_eq

/-- If `σ` fixes all hyperbolic pairs and `v₁ w_p σ v₂⁻¹ = w₁ w_q σ w₂⁻¹` with `v = (v₁, v₂)`,
`w = (w₁, w₂)` in `𝖴 × 𝖴`, then `v = w` and `p`, `q` agree below `ϱ`. So `(v, w_p)` can be
recovered from the element `v₁ w_p σ v₂⁻¹`. Here `𝖴` = `besselU` is the unipotent group and
`w_p` exchanges `e_a` and `e*_a` up to the scalars `p a`. -/
theorem big_cell_unique (hσ : σ ∈ floorGroup 𝔰.ϱ) {v w : T.besselU × T.besselU}
    (h_eq : (v.1 : T.G) * (weylElem 𝔰.ϱ p * σ) * (v.2 : T.G)⁻¹ =
      (w.1 : T.G) * (weylElem 𝔰.ϱ q * σ) * (w.2 : T.G)⁻¹) :
    (∀ a : Fin 𝔰.ϱ, p a = q a) ∧ v = w := by
  -- Transport the equality via `toTauG` into the `u⁻¹ w_p σ u'` form and apply Tau Ceti.
  have h_tau := congrArg toTauG h_eq
  simp only [map_mul, map_inv, toTauG_weylElem, ← mul_assoc] at h_tau
  rw [← inv_inv (toTauG (v.1 : T.G)), ← inv_inv (toTauG (w.1 : T.G))] at h_tau
  obtain ⟨hpq, -, h_left, h_right⟩ :=
    TauCeti.eq_of_inv_mul_splitWeylElement_mul_mul_eq
      (inv_mem (mem_besselU_iff_tauCeti.1 v.1.prop))
      (inv_mem (mem_besselU_iff_tauCeti.1 v.2.prop))
      (inv_mem (mem_besselU_iff_tauCeti.1 w.1.prop))
      (inv_mem (mem_besselU_iff_tauCeti.1 w.2.prop))
      (mem_floorGroup_iff_tauCeti.1 hσ) (mem_floorGroup_iff_tauCeti.1 hσ) h_tau
  exact ⟨congrFun hpq,
    Prod.ext (Subtype.ext (toTauG.injective (inv_inj.1 h_left)))
      (Subtype.ext (toTauG.injective (inv_inj.1 h_right)))⟩

/-- Let `T.splitGram` be unimodular over `R`, and let `w_p = weylElem ϱ p` send e_a ↦ p_a e*_a and
e*_a ↦ e_a/p̄_a for a < ϱ, fixing the other basis vectors. If `u⁻¹ w_p σ u'` lies in `GL(R)`, where
`u`, `u'` are in the unipotent group `𝖴` and `σ` fixes all hyperbolic pairs, and the inverses of
`p a`, `a < ϱ`, lie in `R`, then `u`, `σ` and `u'` lie in `GL(R)`. -/
theorem big_cell_factors_mem_intGL {R : Subring A} [IsStarStable R]
    (hT : IsUnimodular R T.splitGram) {u u' : T.G} (hu : u ∈ T.besselU) (hu' : u' ∈ T.besselU)
    (hσ : σ ∈ floorGroup 𝔰.ϱ) (hp : ∀ a : Fin 𝔰.ϱ, ((p a)⁻¹ : Aˣ).val ∈ R)
    (h_int : (u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u').val ∈ intGL 𝔰.BesselIndex R) :
    u.val ∈ intGL 𝔰.BesselIndex R ∧ σ.val ∈ intGL 𝔰.BesselIndex R ∧
      u'.val ∈ intGL 𝔰.BesselIndex R := by
  -- Convert `intGL` to Tau Ceti's level-one congruence subgroup `K_R(1)` and apply Tau Ceti.
  rw [mem_intGL_iff_mem_besselCongruenceSubgroup_one, map_mul, map_mul, map_mul, map_inv,
    toTauG_weylElem, ← mul_assoc (toTauG u)⁻¹] at h_int
  obtain ⟨hu_int, hσ_int, hu'_int⟩ :=
    TauCeti.mem_besselCongruenceSubgroup_of_inv_mul_splitWeylElement_mul_mul_mem
      (isHermitian_of_splitGram_conjTranspose hT.1) (fun _ hx ↦ IsStarStable.star_mem hx)
      (Subring.mem_matrix.2 (by rw [← splitGram_eq_tauCeti]; exact hT.isIntMatrix)) hp
      (mem_besselU_iff_tauCeti.1 hu) (mem_besselU_iff_tauCeti.1 hu')
      (mem_floorGroup_iff_tauCeti.1 hσ) h_int
  exact ⟨mem_intGL_iff_mem_besselCongruenceSubgroup_one.2 hu_int,
    mem_intGL_iff_mem_besselCongruenceSubgroup_one.2 hσ_int,
    mem_intGL_iff_mem_besselCongruenceSubgroup_one.2 hu'_int⟩

end TauCetiBigCell

end New.Filling
