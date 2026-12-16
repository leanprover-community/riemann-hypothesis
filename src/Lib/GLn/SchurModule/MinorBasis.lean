module

public import Lib.GLn.SchurModule.Basic
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UpperTriangular.Product
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# A basis of minor products for Borel semi-invariants over any ring

Polynomials are in variables `X (a, i)`, where `a` is a row with colour `c a` and `i : ℕ` is a
column (`New.MatrixPoly`). For finitely many rows and `l = New.GL.columnWeight τ h`, the module
`New.nabla R c l` of Borel semi-invariants has a basis of products of minors that does not depend on
the ring `R`. The existence of this family is deduced from Tau Ceti's multi-place standard
bideterminant basis (`TauCeti.DualWeylModule`) and Jacobi's bialternant formula
(`TauCeti.diagramSchurPoly_mul_alternant`).

## Main definitions and results

* `New.GL.columnWeight`, `New.GL.ColoredTableau`, `New.GL.minorProduct`: the weight of a family of
  coloured columns, its fillings by rows, and the product of the minors of a filling.
* `New.GL.diagramWeight_eq_columnWeight`, `New.GL.minorProduct_mem_nabla`: `New.diagramWeight` is a
  column weight, and every product of minors of a coloured filling lies in `New.nabla`.
* `New.GL.exists_isStdMinorFamily`: some finite family of fillings has products of minors that are
  linearly independent and span the semi-invariants of its weight over every ring, recorded as
  `New.GL.IsStdMinorFamily`.

Notions from other files:
* `New.nabla`: For a row colouring c and weight l, the module of Borel semi-invariants: polynomials
  f with f(yβ) = ∏β_{τ,ii}^{l(τ,i)} f(y) for generic upper triangular matrices β_τ, one per colour.
* `New.minor`: For an h-tuple I of rows, the polynomial determinant of the h×h matrix of variables
  in rows I and the first h columns.
* `New.GL.alternant`: For x in ℂ^N and l : ℕ → ℕ, the alternant det(x_i^{l(N−1−j)+j}), 0 ≤ i, j < N,
  if l(N) = 0, and zero otherwise.

## Relation to the literature

Known result: The standard basis theorem for Schur (dual Weyl) modules over any ring, with their
character. Here the module is the space of polynomials on matrices that are semi-invariant under a
triangular group, for several row colours at once. It is spanned by a family of products of minors
coming from semistandard tableaux, and this family is linearly
independent over every ring. For a single colour its character is given by Weyl's quotient of
alternants. Source: De Concini, Eisenbud, Procesi, Young diagrams and determinantal varieties,
Invent. Math. 56 (1980); Akin, Buchsbaum, Weyman, Schur functors and Schur complexes, Adv. Math. 44
(1982), II.2.16, II.4.11.

See also `Lib.DiscreteSeries.Character.WeylCharacterFormula`.
-/

@[expose] public section

noncomputable section

section Bordering

open MvPolynomial Finset Finsupp Matrix Fin

namespace New.GL

variable {Φ J m R : Type} [CommRing R]
variable [Fintype J] {c : m → Φ} {τ : J → Φ} {h : J → ℕ}

/-- For finitely many columns j with colour τ_j and height h_j, the weight whose value at (τ,i)
counts the columns of colour τ with height exceeding i. -/
def columnWeight (τ : J → Φ) (h : J → ℕ) : Φ × ℕ →₀ ℕ :=
  ∑ j : J, ∑ i ∈ range (h j), Finsupp.single ((τ j : Φ), i) 1

/-- The type of assignments giving each column j an h_j-tuple of rows, all of colour τ_j. -/
abbrev ColoredTableau (c : m → Φ) (τ : J → Φ) (h : J → ℕ) : Type :=
  ∀ j : J, Fin (h j) → {a // c a = τ j}

variable (S : Type) [CommRing S] (I : ColoredTableau c τ h)

/-- For a coloured column filling I, the polynomial over S that is the product over columns j of
the minor with rows I_j on the first h_j columns. -/
def minorProduct : MatrixPoly m S := ∏ j : J, minor S fun s ↦ (I j s).val

/-- The weight `New.diagramWeight N κ` equals the weight `New.GL.columnWeight` of the family having
`κ τ h` columns of colour `τ` and height `h`, for every `τ` and `h < N τ`: its columns are the
triples `⟨τ, h, j⟩` with `j < κ τ h`, of colour `τ` and height `h`. -/
lemma diagramWeight_eq_columnWeight [Fintype Φ] (N : Φ → ℕ) (κ : Φ → ℕ → ℕ) :
    diagramWeight N κ =
      columnWeight (fun j : Σ τ : Φ, Σ h : Fin (N τ), Fin (κ τ h) ↦ j.fst)
        fun j : Σ τ : Φ, Σ h : Fin (N τ), Fin (κ τ h) ↦ (j.snd.fst : ℕ) := by
  -- `↓`: the sums over the sigma type must be split before the definitions unfold
  simp [↓Fintype.sum_sigma, diagramWeight, sum_range, columnWeight]

/-- For an assignment I of h_j rows of colour τ_j to each column j, the product of minors
`New.GL.minorProduct` of I is a Borel semi-invariant: it lies in `New.nabla` for the weight
`New.GL.columnWeight` of τ, h. -/
lemma minorProduct_mem_nabla : minorProduct R I ∈ nabla R c (columnWeight τ h) := by
  -- each minor is a semi-invariant, and semi-invariants form a graded monoid
  rw [minorProduct, columnWeight]
  apply SetLike.prod_mem_graded
  exact fun j _ ↦ minor_mem_nabla fun s ↦ (I j s).prop

end New.GL

end Bordering

/-!
## The basis theorem and the character identity

We reduce to a finite set of colours, associate a Young diagram `colourDiagram` to each colour, and
derive `New.GL.exists_isStdMinorFamily` from Tau Ceti's multi-place standard bideterminant basis
and Jacobi's bialternant formula.
-/

section MinorBasis

open MvPolynomial Finset Submodule Matrix
open TauCeti (BoundedSSYT multiDualWeylModule diagramSchurPoly)
open TauCeti.DualWeylModule

namespace New.GL

/-- A standard family of fillings `I` for rows coloured by `c` and columns `j` of colour `τ j` and
height `h j`: each `I i` (a `ColoredTableau`) gives column `j` an `h j`-tuple of rows of colour
`τ j`; `minorProduct R (I i)` is the product of the minors on these rows and the first `h j`
columns. -/
structure IsStdMinorFamily {Φ J m ι : Type} [Fintype m] [Fintype J] [Fintype ι]
    {c : m → Φ} {τ : J → Φ} {h : J → ℕ} (I : ι → ColoredTableau c τ h) : Prop where
  /-- Over every commutative ring the products of minors are linearly independent. -/
  linearIndependent (R : Type) [CommRing R] :
    LinearIndependent R fun i : ι ↦ minorProduct R (I i)
  /-- Over every commutative ring the span of the products of minors contains the
  semi-invariants of weight `columnWeight τ h`. -/
  nabla_le_span (R : Type) [CommRing R] :
    nabla R c (columnWeight τ h) ≤ span R (Set.range fun i : ι ↦ minorProduct R (I i))
  /-- If `t` is the only colour and `e` enumerates the rows, then the sum over the fillings of the
  products of the `x a` over their entries `a`, times the alternant of the zero weight, is the
  alternant of the weight `columnWeight τ h (t, ·)`. -/
  character [Subsingleton Φ] (t : Φ) (N : ℕ) (e : Fin N ≃ m) (x : m → ℂ) :
    (∑ i : ι, ∏ j : J, ∏ s : Fin (h j), x (I i j s)) * alternant (x ∘ e) 0 =
      alternant (x ∘ e) fun k : ℕ ↦ columnWeight τ h (t, k)

/-- Reindexing rows and reversing columns relates `New.GL.alternant` to `TauCeti.alternant`. -/
private lemma alternant_eq_sign_mul_eval {m : Type} {M : ℕ} (e e' : Fin M ≃ m) (x : m → ℂ)
    (f : ℕ → ℕ) (hf : f M = 0) :
    alternant (x ∘ e) f = (Equiv.Perm.sign (Fin.revPerm (n := M)) *
        Equiv.Perm.sign (e.trans e'.symm)) •
      eval (x ∘ e') (TauCeti.alternant (Fin M) ℂ fun j ↦ f j + (M - 1 - j)) := by
  have hcomp : (fun j : Fin M ↦ f j.rev + j) = (fun j : Fin M ↦ f j + (M - 1 - j)) ∘ Fin.revPerm :=
    funext fun j ↦ by simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]; omega
  have hrow : x ∘ e = (x ∘ e') ∘ (e.trans e'.symm) := funext fun i ↦ by simp
  simp only [alternant, hf, ite_true]
  rw [← TauCeti.eval_alternant, hcomp, TauCeti.alternant_comp_perm, hrow, Units.smul_def, map_zsmul,
    ← eval_rename, TauCeti.rename_alternant, Units.smul_def, map_zsmul, ← Units.smul_def,
    ← Units.smul_def, mul_smul]

section Bridge

variable {Φ J : Type} [DecidableEq Φ] [Fintype J] (τ : J → Φ) (h : J → ℕ)

private def maxHeight : ℕ := univ.sup h

private lemma columnWeight_apply_eq_card (t : Φ) (k : ℕ) :
    columnWeight τ h (t, k) = #{j : J | τ j = t ∧ k < h j} := by
  simp [columnWeight, Finsupp.single_apply, eq_comm, card_filter, ite_and]

private lemma snd_lt_maxHeight {p : Φ × ℕ} (hp : p ∈ (columnWeight τ h).support) :
    p.2 < maxHeight h := by
  have hpos : 0 < columnWeight τ h p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  rw [columnWeight_apply_eq_card] at hpos
  obtain ⟨j, hj⟩ := card_pos.mp hpos
  exact lt_of_lt_of_le (mem_filter.mp hj).2.2 (Finset.le_sup (f := h) (mem_univ j))

/-- The Young diagram at colour `t` whose `k`-th row length is `columnWeight τ h (t, k)`. -/
private def colourDiagram (t : Φ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun k : Fin (maxHeight h) ↦ columnWeight τ h (t, k)) fun a b hab ↦ by
    dsimp only; rw [columnWeight_apply_eq_card, columnWeight_apply_eq_card]
    exact card_le_card fun j hj ↦ by
      rw [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1, lt_of_le_of_lt hab hj.2.2⟩

private lemma colourDiagram_colLen_le (t : Φ) : (colourDiagram τ h t).colLen 0 ≤ maxHeight h :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

private lemma colourDiagram_rowLen (t : Φ) (k : ℕ) :
    (colourDiagram τ h t).rowLen k = columnWeight τ h (t, k) := by
  rw [colourDiagram]
  refine YoungDiagram.rowLen_ofRowLensFin_of_eq_zero_of_le
    (g := fun i ↦ columnWeight τ h (t, i)) _ (fun i hi ↦ ?_) k
  rw [columnWeight_apply_eq_card, card_eq_zero, filter_eq_empty_iff]
  exact fun j _ hlt ↦ Nat.not_lt_of_ge ((Finset.le_sup (f := h) (mem_univ j)).trans hi) hlt.2

/-- Positive-height columns of colour `t` and height `k` match those of `colourDiagram τ h t`. -/
private lemma card_col_eq_card_colLen (t : Φ) (k : ℕ) :
    Fintype.card {j : {j : J // τ j = t ∧ 0 < h j} // h j.val = k} =
      Fintype.card {i : Fin ((colourDiagram τ h t).rowLen 0) //
        (colourDiagram τ h t).colLen i = k} := by
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun j : J ↦ τ j = t ∧ 0 < h j)
      (fun j : J ↦ h j = k)), Fintype.card_subtype, Fintype.card_subtype]
  cases k with
  | zero =>
    rw [YoungDiagram.card_filter_colLen_eq_zero, card_eq_zero, filter_eq_empty_iff]
    exact fun _ _ h ↦ Nat.ne_of_gt h.1.2 h.2
  | succ r =>
    rw [YoungDiagram.card_filter_colLen_eq_rowLen_sub, colourDiagram_rowLen, colourDiagram_rowLen,
      columnWeight_apply_eq_card, columnWeight_apply_eq_card]
    have hsplit : #{j : J | (τ j = t ∧ 0 < h j) ∧ h j = r + 1} +
        #{j : J | τ j = t ∧ r + 1 < h j} = #{j : J | τ j = t ∧ r < h j} := by
      simp only [card_filter, ← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by grind
    omega

private def colEquiv (t : Φ) :
    {j : J // τ j = t ∧ 0 < h j} ≃ Fin ((colourDiagram τ h t).rowLen 0) :=
  Equiv.ofFiberEquiv fun k ↦ Fintype.equivOfCardEq (card_col_eq_card_colLen τ h t k)

private lemma colLen_colEquiv (t : Φ) (j : {j : J // τ j = t ∧ 0 < h j}) :
    (colourDiagram τ h t).colLen (colEquiv τ h t j) = h j.val :=
  Equiv.ofFiberEquiv_map (fun k ↦ Fintype.equivOfCardEq (card_col_eq_card_colLen τ h t k)) j

variable {m : Type} [Fintype m] (c : m → Φ)

private abbrev rowCount (t : Φ) : ℕ := Fintype.card {a : m // c a = t}
private def rowEquiv (t : Φ) : Fin (rowCount c t) ≃ {a : m // c a = t} :=
  (Fintype.equivFin {a : m // c a = t}).symm
private abbrev MultiVar : Type := Σ t : Φ, Fin (rowCount c t) × Fin (maxHeight h)
private abbrev SSYTFamily : Type := ∀ t : Φ, BoundedSSYT (rowCount c t) (colourDiagram τ h t)

/-- Injection of the finite multi-place variables into `m × ℕ`. -/
private def varEmb (p : MultiVar h c) : m × ℕ := ((rowEquiv c p.1 p.2.1).val, (p.2.2 : ℕ))

private lemma varEmb_injective : Function.Injective (varEmb h c) := by
  rintro ⟨t₁, r₁, k₁⟩ ⟨t₂, r₂, k₂⟩ heq
  obtain ⟨hrow, hcol⟩ := Prod.mk.inj heq
  obtain rfl : t₁ = t₂ :=
    (rowEquiv c t₁ r₁).prop.symm.trans ((congrArg c hrow).trans (rowEquiv c t₂ r₂).prop)
  exact Sigma.ext rfl (heq_of_eq (Prod.ext
    ((rowEquiv c t₁).injective (Subtype.ext hrow)) (Fin.ext hcol)))

/-- Projection onto columns `< maxHeight h`, mapping further columns to `0`. -/
private def polyProj (R : Type) [CommRing R] :
    MatrixPoly m R →ₐ[R] MvPolynomial (MultiVar h c) R :=
  aeval fun p ↦ if hp : p.2 < maxHeight h then
    X ⟨c p.1, ((rowEquiv c (c p.1)).symm ⟨p.1, rfl⟩, ⟨p.2, hp⟩)⟩ else 0

/-- Every semi-invariant in `nabla R c (columnWeight τ h)` depends only on columns `< maxHeight h`,
so `rename (varEmb h c)` recovers it from `polyProj`. -/
private lemma rename_varEmb_polyProj {R : Type} [CommRing R] {f : MatrixPoly m R}
    (hf : f ∈ nabla R c (columnWeight τ h)) : rename (varEmb h c) (polyProj h c R f) = f := by
  -- Test semi-invariance on the diagonal projection onto the first `maxHeight h` columns.
  let b : Φ × ℕ × ℕ → MatrixPoly m R :=
    fun p ↦ if p.2.1 = p.2.2 ∧ p.2.1 < maxHeight h then 1 else 0
  have hcomp : (rename (varEmb h c)).comp (polyProj h c R) = aeval (borelMul c b X) :=
    algHom_ext fun ⟨a, k⟩ ↦ by
      rw [AlgHom.comp_apply, polyProj, aeval_X, aeval_X, borelMul, sum_eq_single k
        (fun i _ hik ↦ by simp [b, hik]) (fun hk ↦ absurd (self_mem_range_succ k) hk)]
      split_ifs with hk <;> simp [b, hk, varEmb]
  have hweight : ((columnWeight τ h).prod fun p k ↦ b (p.1, p.2, p.2) ^ k) = 1 :=
    prod_eq_one fun p hp ↦ by simp [b, snd_lt_maxHeight τ h hp]
  have hnabla := mem_nabla.mp hf (MatrixPoly m R) b X
  rw [hweight, one_mul, aeval_X_left_apply] at hnabla
  exact (AlgHom.congr_fun hcomp f).trans hnabla

variable [Fintype Φ]

/-- Projecting a Borel semi-invariant in `nabla R c (columnWeight τ h)` lands in Tau Ceti's
multi-place dual Weyl module for `colourDiagram τ h`. -/
private lemma polyProj_mem_multiDualWeylModule {R : Type} [CommRing R] {f : MatrixPoly m R}
    (hf : f ∈ nabla R c (columnWeight τ h)) :
    polyProj h c R f ∈ multiDualWeylModule R (rowCount c)
      (fun t (s : Fin (maxHeight h)) ↦ (colourDiagram τ h t).rowLen s) := by
  refine mem_multiDualWeylModule_of_forall_aeval_mul_of_isUpperTriangular fun S _ _ Y B hB ↦ ?_
  let y : m × ℕ → S := fun p ↦
    if hp : p.2 < maxHeight h then Y (c p.1) ((rowEquiv c (c p.1)).symm ⟨p.1, rfl⟩) ⟨p.2, hp⟩ else 0
  let b : Φ × ℕ × ℕ → S := fun p ↦
    if h : p.2.1 < maxHeight h ∧ p.2.2 < maxHeight h then B p.1 ⟨p.2.1, h.1⟩ ⟨p.2.2, h.2⟩ else 0
  have hevalY : (aeval fun p : MultiVar h c ↦ Y p.1 p.2.1 p.2.2).comp (polyProj h c R) = aeval y :=
    algHom_ext fun ⟨a, k⟩ ↦ by
      rw [AlgHom.comp_apply, polyProj, aeval_X, aeval_X]; dsimp only [y]; split_ifs <;> simp
  have hevalYB :
      (aeval fun p : MultiVar h c ↦ (Y p.1 * B p.1) p.2.1 p.2.2).comp (polyProj h c R) =
        aeval (borelMul c b y) := algHom_ext fun ⟨a, k⟩ ↦ by
    rw [AlgHom.comp_apply, polyProj, aeval_X, aeval_X]
    split_ifs with hk
    · -- Upper triangularity of `B` truncates the matrix product to indices `i ≤ k`.
      rw [aeval_X, Matrix.mul_apply, borelMul, sum_subset (range_mono (Nat.succ_le_of_lt hk))
        fun i hi hik ↦ by
          have hlt : (⟨k, hk⟩ : Fin (maxHeight h)) < ⟨i, mem_range.mp hi⟩ :=
            Fin.mk_lt_mk.mpr (by rw [mem_range] at hik; omega)
          simp [b, mem_range.mp hi, hk, hB (c a) hlt], sum_range]
      exact sum_congr rfl fun i _ ↦ by simp [y, b, hk]
    · simp [borelMul, b, hk]
  have hweight : ((columnWeight τ h).prod fun p k ↦ b (p.1, p.2, p.2) ^ k) =
      ∏ t : Φ, ∏ i : Fin (maxHeight h), B t i i ^ (colourDiagram τ h t).rowLen i := by
    rw [Finsupp.prod_of_support_subset _ (fun p hp ↦ mem_product.mpr
      ⟨mem_univ _, mem_range.mpr (snd_lt_maxHeight τ h hp)⟩) _ (fun _ _ ↦ pow_zero _), prod_product]
    exact prod_congr rfl fun t _ ↦ by
      rw [prod_range]; exact prod_congr rfl fun i _ ↦ by simp [b, colourDiagram_rowLen]
  rw [← AlgHom.comp_apply, hevalYB, ← AlgHom.comp_apply, hevalY, ← hweight]
  exact mem_nabla.mp hf S b y

/-- Read a family of bounded semistandard tableaux as a `ColoredTableau c τ h` via `colEquiv`. -/
private def toColoredTableau (T : SSYTFamily τ h c) : ColoredTableau c τ h :=
  fun j s ↦
    let col := colEquiv τ h (τ j) ⟨j, rfl, Fin.pos s⟩
    have hmem : ((s : ℕ), (col : ℕ)) ∈ colourDiagram τ h (τ j) :=
      YoungDiagram.mem_iff_lt_colLen.mpr
        ((colLen_colEquiv τ h (τ j) ⟨j, rfl, Fin.pos s⟩).symm ▸ s.isLt)
    rowEquiv c (τ j) (ssytFilling (T (τ j)) s col hmem)

/-- `minorProduct R (toColoredTableau T)` is the image under `rename (varEmb h c)` of the
multi-place product of standard bideterminants. -/
private lemma minorProduct_toColoredTableau (R : Type) [CommRing R] (T : SSYTFamily τ h c) :
    minorProduct R (toColoredTableau τ h c T) =
      rename (varEmb h c) (∏ t : Φ, rename (Sigma.mk t)
        (bideterminant R (colourDiagram τ h t) (colourDiagram_colLen_le τ h t)
          (ssytFilling (T t)))) := by
  classical
  -- Drop zero-height columns (whose minor is `1`), then group positive-height columns by colour.
  have hzero : ∏ j ∈ univ.filter (fun j : J ↦ ¬ 0 < h j),
      minor R (fun s ↦ (toColoredTableau τ h c T j s).val) = 1 :=
    prod_eq_one fun j hj ↦ by
      have : IsEmpty (Fin (h j)) := Nat.eq_zero_of_not_pos (mem_filter.mp hj).2 ▸ inferInstance
      exact Matrix.det_isEmpty
  rw [minorProduct, ← prod_filter_mul_prod_filter_not univ (fun j : J ↦ 0 < h j), hzero, mul_one,
    ← prod_fiberwise_of_maps_to (t := univ) (g := τ) fun _ _ ↦ mem_univ _, map_prod]
  refine prod_congr rfl fun t _ ↦ ?_
  rw [bideterminant_eq_prod_univ, map_prod, map_prod, ← prod_coe_sort]
  refine Fintype.prod_equiv
    ((Equiv.subtypeEquivRight fun j ↦ by simp [and_comm]).trans (colEquiv τ h t)) _ _ fun j ↦ ?_
  rcases j with ⟨j, hj⟩
  rw [mem_filter, mem_filter] at hj
  obtain ⟨⟨-, hjpos⟩, hjτ⟩ := hj
  subst hjτ
  have hlen := colLen_colEquiv τ h (τ j) ⟨j, rfl, hjpos⟩
  rw [Equiv.trans_apply, Equiv.subtypeEquivRight_apply, minor, columnMinor_def,
    mvPolynomialMinor_eq_det_submatrix, rename_rename, AlgHom.map_det,
    ← det_reindex_self (finCongr hlen)]
  exact congrArg det (Matrix.ext fun a b ↦ by
    simp [toColoredTableau, varEmb, mvPolynomialX_apply])

/-- Single-colour character identity for `toColoredTableau`: the torus action on a nonzero standard
minor product reads off its tableau content, and Jacobi's bialternant formula gives the identity. -/
private lemma character_toColoredTableau (hli : LinearIndependent ℂ fun T : SSYTFamily τ h c ↦
    minorProduct ℂ (toColoredTableau τ h c T))
    (hSub : Subsingleton Φ) (t : Φ) (M : ℕ) (e : Fin M ≃ m) (x : m → ℂ) :
    (∑ T : SSYTFamily τ h c, ∏ j : J, ∏ s : Fin (h j), x (toColoredTableau τ h c T j s)) *
        alternant (x ∘ e) 0 =
      alternant (x ∘ e) fun k : ℕ ↦ columnWeight τ h (t, k) := by
  let : Unique Φ := ⟨⟨t⟩, fun s ↦ hSub.elim s t⟩
  let e' : Fin (rowCount c t) ≃ m :=
    (rowEquiv c t).trans (Equiv.subtypeUnivEquiv fun a ↦ hSub.elim (c a) t)
  obtain rfl : M = rowCount c t := by
    rw [← Fintype.card_fin M, Fintype.card_congr (e.trans e'.symm), Fintype.card_fin]
  let μ₀ : YoungDiagram := colourDiagram τ h t
  -- Compare row-scaling eigenvalues of `minorProduct ℂ (toColoredTableau T)` and `bideterminant`.
  let scale : MatrixPoly m ℂ →ₐ[ℂ] MatrixPoly m ℂ := aeval fun p ↦ C (x p.1) * X p
  have hcomm : scale.comp (rename (varEmb h c ∘ Sigma.mk t)) =
      (rename (varEmb h c ∘ Sigma.mk t)).comp (mvPolynomialMulLeft (diagonal (x ∘ e'))) :=
    algHom_ext fun ⟨r, k⟩ ↦ by simp [scale, varEmb, e', diagonal, apply_ite C]
  have hsum :
      (∑ T : SSYTFamily τ h c, ∏ j : J, ∏ s : Fin (h j), x (toColoredTableau τ h c T j s)) =
        eval (x ∘ e') (diagramSchurPoly (rowCount c t) ℂ μ₀) := by
    rw [TauCeti.eval_diagramSchurPoly]
    refine Fintype.sum_equiv (Equiv.piUnique _) _ _ fun T ↦ ?_
    have hleft : scale (minorProduct ℂ (toColoredTableau τ h c T)) =
        (∏ j : J, ∏ s : Fin (h j), x (toColoredTableau τ h c T j s)) •
          minorProduct ℂ (toColoredTableau τ h c T) := by
      simp only [scale, minorProduct, minor, map_prod, AlgHom.map_det, AlgHom.mapMatrix_apply,
        Matrix.map, of_apply, aeval_X, ← C_mul', ← prod_mul_distrib]
      exact prod_congr rfl fun j _ ↦ det_mul_column _ _
    have hright : scale (minorProduct ℂ (toColoredTableau τ h c T)) =
        (∏ a : Fin (rowCount c t), (x ∘ e') a ^ (T t).weight a) •
          minorProduct ℂ (toColoredTableau τ h c T) := by
      have hEq : minorProduct ℂ (toColoredTableau τ h c T) = rename (varEmb h c ∘ Sigma.mk t)
          (bideterminant ℂ μ₀ (colourDiagram_colLen_le τ h t) (ssytFilling (T t))) := by
        rw [minorProduct_toColoredTableau, Fintype.prod_unique, rename_rename]; rfl
      rw [hEq, ← AlgHom.comp_apply, hcomm, AlgHom.comp_apply,
        mvPolynomialMulLeft_diagonal_bideterminant, map_smul]
      simp [TauCeti.BoundedSSYT.weight_apply]
    exact smul_left_injective ℂ (hli.ne_zero T) (hleft.symm.trans hright)
  rw [hsum]
  by_cases hμ₀ : μ₀.colLen 0 ≤ rowCount c t
  · have hbialt := congrArg (eval (x ∘ e'))
      (TauCeti.diagramSchurPoly_mul_alternant (R := ℂ) (rowCount c t) μ₀ hμ₀)
    rw [map_mul] at hbialt
    have hrow : (fun k ↦ columnWeight τ h (t, k)) = μ₀.rowLen :=
      funext fun k ↦ (colourDiagram_rowLen τ h t k).symm
    rw [hrow, alternant_eq_sign_mul_eval e e' x 0 rfl,
      alternant_eq_sign_mul_eval e e' x μ₀.rowLen (YoungDiagram.rowLen_eq_zero_iff.mpr hμ₀)]
    simp only [Pi.zero_apply, zero_add]
    rw [mul_smul_comm, hbialt]
    simp_rw [YoungDiagram.betaNumber_def]
  · have hlt : rowCount c t < μ₀.colLen 0 := Nat.lt_of_not_ge hμ₀
    have hne : columnWeight τ h (t, rowCount c t) ≠ 0 := by
      rw [← colourDiagram_rowLen τ h t]
      exact Nat.ne_of_gt
        (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt))
    rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hlt, map_zero, zero_mul]
    simp only [alternant, hne, ite_false]

/-- Existence of a standard minor family when the colour type `Φ` is finite. -/
private lemma exists_isStdMinorFamily_of_fintype :
    ∃ (ι : Type) (_ : Fintype ι) (I : ι → ColoredTableau c τ h), IsStdMinorFamily I := by
  have hli (R : Type) [CommRing R] :
      LinearIndependent R fun T : SSYTFamily τ h c ↦ minorProduct R (toColoredTableau τ h c T) := by
    have hbase := linearIndependent_prod_rename_bideterminant_ssytFilling (R := R) (rowCount c)
      (fun _ ↦ maxHeight h) (colourDiagram τ h) (colourDiagram_colLen_le τ h)
    have hker : LinearMap.ker (rename (R := R) (varEmb h c)).toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr (rename_injective _ (varEmb_injective h c))
    convert hbase.map' (rename (R := R) (varEmb h c)).toLinearMap hker using 1
    exact funext fun T ↦ minorProduct_toColoredTableau τ h c R T
  refine ⟨SSYTFamily τ h c, inferInstance, toColoredTableau τ h c, hli, fun R _ f hf ↦ ?_,
    fun {hSub} t M e x ↦ character_toColoredTableau τ h c (hli ℂ) hSub t M e x⟩
  have hmem := multiDualWeylModule_le_span_prod_rename_bideterminant_ssytFilling (R := R)
    (rowCount c) (fun _ ↦ maxHeight h) (colourDiagram τ h) (colourDiagram_colLen_le τ h)
    (polyProj_mem_multiDualWeylModule τ h c hf)
  have hren := apply_mem_span_image_of_mem_span (rename (R := R) (varEmb h c)).toLinearMap hmem
  rw [AlgHom.toLinearMap_apply, rename_varEmb_polyProj τ h c hf] at hren
  refine span_mono ?_ hren
  rintro _ ⟨_, ⟨T, rfl⟩, rfl⟩
  exact ⟨T, minorProduct_toColoredTableau τ h c R T⟩

end Bridge

/-- Take finitely many rows coloured by `c`, and finitely many columns `j` of colour `τ j` and
height `h j`. Then there is a finite type `ι` and a family `I` of fillings indexed by it that is
standard in the sense of `IsStdMinorFamily`. Each `I i` gives column `j` an `h j`-tuple of rows of
colour `τ j`, and has minor product `minorProduct R (I i)`: the product of the minors on these rows
and the first `h j` columns.

This is an existence form of the standard basis theorem for Schur modules (Akin–Buchsbaum–Weyman),
stated for products of minors with coloured rows; the index type is not identified with the
semistandard tableaux.

This generalizes [DeConcini, Eisenbud and Procesi, *Young diagrams and determinantal varieties*
(§3, Theorem 3.3 (0), p. 147)][deconcini-eisenbud-procesi1980]. -/
lemma exists_isStdMinorFamily {Φ J m : Type} [Fintype m] [Fintype J] (c : m → Φ)
    (τ : J → Φ) (h : J → ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (I : ι → ColoredTableau c τ h), IsStdMinorFamily I := by
  classical
  rcases isEmpty_or_nonempty Φ with hΦ | ⟨⟨t₀⟩⟩
  · let : Fintype Φ := Fintype.ofIsEmpty
    exact exists_isStdMinorFamily_of_fintype τ h c
  -- Restrict to the nonempty finite set of colours containing `t₀` and all row/column colours.
  let active : Finset Φ := insert t₀ (image c univ ∪ image τ univ)
  let t_act : active := ⟨t₀, mem_insert_self _ _⟩
  let c₀ : m → active := fun a ↦
    ⟨c a, mem_insert_of_mem (mem_union_left _ (mem_image_of_mem c (mem_univ a)))⟩
  let τ₀ : J → active := fun j ↦
    ⟨τ j, mem_insert_of_mem (mem_union_right _ (mem_image_of_mem τ (mem_univ j)))⟩
  have hmap : columnWeight τ h = (columnWeight τ₀ h).mapDomain (Prod.map Subtype.val id) := by
    simp [columnWeight, Finsupp.mapDomain_finsetSum, τ₀]
  obtain ⟨ι, _, I₀, hI₀⟩ := exists_isStdMinorFamily_of_fintype τ₀ h c₀
  refine ⟨ι, inferInstance, fun i j s ↦ ⟨(I₀ i j s).val, congrArg Subtype.val (I₀ i j s).prop⟩,
    fun R _ ↦ hI₀.linearIndependent R, fun R _ f hf ↦ ?_, ?_⟩
  · -- Extend `b₀` by `0` outside `active` to pass semi-invariance from `c` to `c₀`.
    refine hI₀.nabla_le_span R (mem_nabla.mpr fun S _ _ b₀ y ↦ ?_)
    let b : Φ × ℕ × ℕ → S := fun p ↦ if hp : p.1 ∈ active then b₀ (⟨p.1, hp⟩, p.2) else 0
    have hmul : borelMul c₀ b₀ y = borelMul c b y :=
      funext fun ⟨a, k⟩ ↦ by simp [borelMul, b, c₀, (c₀ a).prop]
    have hwt : ((columnWeight τ₀ h).prod fun p k ↦ b₀ (p.1, p.2, p.2) ^ k) =
        (columnWeight τ h).prod fun p k ↦ b (p.1, p.2, p.2) ^ k := by
      rw [hmap, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      exact prod_congr rfl fun p _ ↦ by simp [b, p.1.prop]
    rw [hmul, hwt]; exact mem_nabla.mp hf S b y
  · intro hSub t M e x
    have hwt (k : ℕ) : columnWeight τ h (t, k) = columnWeight τ₀ h (t_act, k) := by
      rw [show t = t_act.val from hSub.elim _ _, hmap]
      exact Finsupp.mapDomain_apply_of_injective
        (Subtype.val_injective.prodMap Function.injective_id) _ (t_act, k)
    simp_rw [hwt]; exact hI₀.character t_act M e x

end New.GL

end MinorBasis

end
