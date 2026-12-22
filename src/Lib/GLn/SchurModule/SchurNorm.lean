module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Finset.Slice
public import Mathlib.Analysis.Matrix.Order -- shake: keep (opened namespace `MatrixOrder`)
import TauCeti.Analysis.Matrix.Compound
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Kronecker
public import Lib.GLn.SchurModule.SchurOrthogonality
public import Lib.GLn.SchurModule.GramMatrix
import Lib.Base
import Lib.GLn.SchurModule.WeylKernel

/-!
# Norm bound for Schur matrices and basic facts on the weight representations

Let `S(z) = New.schur κ z` be the Schur matrix of rectangular complex matrices `z τ` of size
`n' τ × n τ`, assuming `New.FitsRanks n n' κ`. Let `G` and `G'` be the integral Gram matrices
`New.weylGram` for `n` and for `n'`. The file gives a formula for `S(w)ᴴ G' S(z)` and bounds the
norm of `S(z)` for these forms. It then proves base change, integrality and invariance of the Gram
pairing for the matrices `New.weylRep` and the action `New.Space.weightRep` of the rational unitary
group of `New.stdSpace`.

## Main definitions and results

* `New.GL.schur_conjTranspose_weylGram_schur`: `S(w)ᴴ G' S(z) = ∏ det(wᴴ z) ^ d · G S(wᴴ z)`, with
  `d = New.schurDetExp n n' κ` the number of columns of height `#(n τ)` if `#(n τ) < #(n' τ)`, and
  `0` otherwise.
* `New.weylNormSq_schur_le`: there are numbers `ρ τ i ≥ 0` (in the proof, the squares of the sorted
  singular values). Their sum over `i < #(n τ)` is at most the sum of the squared absolute values of
  the entries of `z τ`. The Schur matrix multiplies the squared norm by at most the product of the
  `ρ τ i`, to the powers given by the weight `New.diagramWeight`.
* `New.stdSpace_weightRep_apply`, `New.map_weightRep`: γ acts by `New.weylRep` at the matrices
  Φ_τ(γ̄), also after a ring map σ out of ℂ. Here Φ_τ is the embedding that the CM type chooses at
  τ.
* `New.gramForm_conjWeylRep`, `New.gramForm_map_weightRep`: the Gram pairing `New.gramForm` is
  invariant under the compact unitary groups, and under rational γ after any ring endomorphism σ of
  ℂ.

Notions from other files:
* `New.schur`: The Schur matrix S_κ(z) of matrices z_τ of size n'_τ×n_τ. Row i holds chosen
  coordinates of b'_i(zy) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}. Here b'_i and b_j are the
  standard basis polynomials in the rows n' and n, and d is given by `New.schurDetExp`.
* `New.conjWeylRep`: The action of ∏_τ U(s) on coordinate vectors of weight κ by `New.weylRep` at
  the complex conjugate matrices; `New.Space.weightRep` is its restriction to rational points.

## Relation to the literature

Known result: The contravariant form on Weyl's lattice, the Fischer product, and irreducibility
under U(n). This file treats only the contravariant form: its adjoint formula, its invariance under
U(n), and a bound of operator norms by singular values. Source: Jantzen, Representations of
Algebraic Groups, 2nd ed. 2003; Goodman, Wallach, Symmetry, Representations, and Invariants, 2009,
ch. 5; Howe, Perspectives on invariant theory, 1995.
-/

@[expose] public section

/-!
## Adjoint formula for Schur matrices and the norm bound

The Hermitian forms are `New.weylNormSq` (`ξ ↦ re (ξ* G ξ)`), and `z τ` has size `n' τ × n τ`.
`New.FitsRanks n n' κ` is assumed: `#(n τ) ≤ #(n' τ)`, and `κ τ` has no column of height strictly
between the two.
-/

namespace New

open Finset Matrix ComplexOrder MatrixOrder «GL» Complex

variable {Φ : Type} {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}
  [Fintype Φ] [∀ τ : Φ, DecidableEq (n τ)]
  [DecidableEq Φ] [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)]

/-- The adjoint formula: let `w`, `z` be families of complex `n' τ × n τ` matrices, and assume
`FitsRanks n n' κ`: at each `τ`, `#(n τ) ≤ #(n' τ)` and `κ τ h = 0` for `#(n τ) < h < #(n' τ)`. Let
`G` and `G'` be the integer Gram matrices `weylGram` for `n` and `n'`, taken in `ℂ`, and let
`S = schur κ` be the Schur matrix map between the Weyl coordinate spaces for `n` and `n'`. Then
`S(w)ᴴ G' S(z) = (∏ τ, det ((w τ)ᴴ z τ) ^ d τ) • G S(wᴴ z)`, where `d τ = schurDetExp n n' κ τ` is
`κ τ (#(n τ))` if `#(n τ) < #(n' τ)` and `0` otherwise. -/
lemma GL.schur_conjTranspose_weylGram_schur (hF : FitsRanks n n' κ)
    (w z : ∀ τ : Φ, Matrix (n' τ) (n τ) ℂ) :
    (schur κ w)ᴴ * ((weylGram n' κ).map (Int.cast : ℤ → ℂ) * schur κ z) =
      (∏ τ : Φ, ((w τ)ᴴ * z τ).det ^ schurDetExp n n' κ τ) •
        (weylGramOver * schur κ fun τ : Φ ↦ (w τ)ᴴ * z τ) := by
  -- Apply both sides to a vector `ξ`. By `vecMul_schur_eq_iff` and `toPoly_schur` the claim becomes
  -- an identity of polynomials: substituting `zᵀ` and then the conjugate `w'` of `w` is
  -- substituting `zᵀ * w'`, which multiplies `D` by the product of determinants.
  refine ext_iff_mulVec.mpr fun ξ ↦ ?_
  let w' (τ : Φ) : Matrix (n' τ) (n τ) ℂ := (w τ).map (starRingEnd ℂ)
  let D : MatrixPoly ((τ : Φ) × n τ) ℂ := detPow ℂ n (schurDetExp n n' κ)
  have h_sub : rowSubst w' (rowSubst (fun τ ↦ (z τ)ᵀ) (toPoly n κ ξ * D)) =
      (∏ τ, ((w' τ)ᵀ * z τ).det ^ schurDetExp n n' κ τ) •
        (rowSubst (fun τ ↦ (z τ)ᵀ * w' τ) (toPoly n κ ξ) * D) := by
    have h_det (τ : Φ) : ((z τ)ᵀ * w' τ).det = ((w' τ)ᵀ * z τ).det := by
      rw [← det_transpose, transpose_mul, transpose_transpose]
    simp [D, rowSubst_rowSubst, h_det]
  -- Rewritten by `vecMul_schur_eq_iff` and `nablaCombination_weylGramOver_mulVec`, the two sides
  -- applied to `ξ` are the two sides of `h_sub` (with `rowSubst` of the product split).
  simpa [conjTranspose, hF, transpose_map, -transpose_map_starRingEnd, vecMul_schur_eq_iff,
    nablaCombination_weylGramOver_mulVec, ← mulVec_mulVec, mulVec_transpose, smul_mulVec] using
    h_sub

/-- Sorting: for numbers `d a ≥ 0`, `a ∈ S`, there is a sequence `ρ 0, ρ 1, …` whose first `#S`
terms sum to `∑ a ∈ S, d a`. Also, the product of `d` over any `A ⊆ S` is at most the product of the
first `#A` terms. -/
lemma exists_enum_prod_le {ι : Type*} (d : ι → NNReal) (S : Finset ι) :
    ∃ ρ : ℕ → NNReal,
      ∑ i ∈ range #S, ρ i = ∑ a ∈ S, d a ∧ ∀ A ⊆ S, ∏ a ∈ A, d a ≤ ∏ i ∈ range #A, ρ i := by
  classical
  induction S using induction_on_max_value d with
    | empty => simp
    | insert a S ha h_max ih =>
      obtain ⟨ρ, h_sum, h_prod⟩ := ih
      -- Put the largest value `d a` in front of the list for `S`.
      let ρ' : ℕ → NNReal
        | 0 => d a
        | i + 1 => ρ i
      refine ⟨ρ', by simp [ρ', sum_range_succ', add_comm, h_sum, ha], fun A h_A_subset ↦ ?_⟩
      obtain rfl | ⟨c, hc⟩ : A = ∅ ∨ A.Nonempty := A.eq_empty_or_nonempty
      · simp
      -- Remove from `A` one element `b` (namely `a`, if present) so that the rest lies in `S`.
      obtain ⟨b, hb, h_sub, h_le⟩ : ∃ b ∈ A, A.erase b ⊆ S ∧ d b ≤ d a := by
        by_cases haA : a ∈ A
        · exact ⟨a, haA, fun x hx ↦ (mem_insert.mp (h_A_subset (mem_of_mem_erase hx))).resolve_left
            (ne_of_mem_erase hx), le_rfl⟩
        · exact ⟨c, hc, fun x hx ↦ (mem_insert.mp (h_A_subset (mem_of_mem_erase hx))).resolve_left
            fun hxa ↦ haA (hxa ▸ mem_of_mem_erase hx),
            h_max c ((mem_insert.mp (h_A_subset hc)).resolve_left fun hca ↦ haA (hca ▸ hc))⟩
      rw [← prod_erase_mul A d hb, ← card_erase_add_one hb, prod_range_succ']
      exact mul_le_mul' (h_prod _ h_sub) h_le

/-- Product of the diagonal entries `d τ a` along the rows selected by a column filling `T`. -/
private noncomputable abbrev fillingDiagonalEntry (d : ∀ τ : Φ, n τ → NNReal)
    (T : ColumnFilling n κ) : NNReal :=
  ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h), ∏ s : Fin h, d τ (fillingRows T τ h j s)

/-- The quadratic form `η* G S(D) η` for diagonal matrices `D τ` with entries `d τ a ≥ 0`
diagonalises in the filling basis `F = fillingMatrixOver ℂ n κ`: the Gram matrix factors as
`G = Fᴴ * F`, and in the filling basis `S(D)` acts diagonally with entries
`fillingDiagonalEntry d T`. -/
private lemma dotProduct_weylGram_schur_diagonal (d : ∀ τ : Φ, n τ → NNReal)
    (η : WeylIndexFamily n κ → ℂ) :
    star η ⬝ᵥ (weylGramOver * schur κ fun τ : Φ ↦ diagonal fun a : n τ ↦ (d τ a : ℂ)) *ᵥ η =
      ∑ T : ColumnFilling n κ,
        (fillingDiagonalEntry d T : ℂ) * (‖(fillingMatrixOver ℂ n κ *ᵥ η) T‖ : ℂ) ^ 2 := by
  let F : Matrix (ColumnFilling n κ) (WeylIndexFamily n κ) ℂ := fillingMatrixOver ℂ n κ
  have h_gram : (weylGramOver : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℂ) = Fᴴ * F := by
    simp [weylGramOver_eq_transpose_mul, F, conjTranspose, transpose_map, fillingMatrixOver,
      Function.comp_def]
  rw [h_gram, Matrix.mul_assoc, fillingMatrixOver_mul_schur, minorsMatrix_diagonal,
    ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, ← mulVec_mulVec, dotProduct]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, conj_mul']
  simp only [fillingDiagonalEntry, NNReal.coe_prod, ofReal_prod, F]

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (n' τ)]
    [∀ τ : Φ, DecidableEq (n' τ)] in
/-- Product over all places `τ` and column heights `h < #(n τ)` of the leading `h`-fold
singular-value bound `(∏ i < h, ρ τ i) ^ κ τ h`, bounding the diagonal action on columns of height
below `#(n τ)` in the tensor model (`dotProduct_weylGram_schur_diagonal_le`). -/
noncomputable abbrev columnBoundProd (n : Φ → Type) [∀ τ : Φ, Fintype (n τ)]
    (κ : Φ → ℕ → ℕ) (ρ : Φ → ℕ → NNReal) : NNReal :=
  ∏ τ : Φ, ∏ h : Fin (rankAt n τ), (∏ i ∈ range h, ρ τ i) ^ κ τ h

/-- Let `d τ a ≥ 0`, and let `ρ τ 0 ⋯ ρ τ (h - 1)` bound every product of `h` of the `d τ a`. For
the diagonal matrices `D τ` with entries `d τ a`, the form `η* G S(D) η` is at most `η* G η` times
the product `columnBoundProd n κ ρ` of these bounds over the columns of the diagram of height
`h < #(n τ)`, each taken at its height. Here `G` is the Gram matrix, `S = schur κ`, and `κ τ h` is
the number of columns of height `h` at `τ`. -/
lemma dotProduct_weylGram_schur_diagonal_le (d : ∀ τ : Φ, n τ → NNReal) (ρ : Φ → ℕ → NNReal)
    (h_prod : ∀ (τ : Φ) (A : Finset (n τ)), ∏ a ∈ A, d τ a ≤ ∏ i ∈ range #A, ρ τ i)
    (η : WeylIndexFamily n κ → ℂ) :
    star η ⬝ᵥ (weylGramOver * schur κ fun τ : Φ ↦ diagonal fun a : n τ ↦ (d τ a : ℂ)) *ᵥ η ≤
      (columnBoundProd n κ ρ : NNReal) * weylNormSq η := by
  -- The form is restricted from tensors, where `D` acts diagonally in an orthonormal basis.
  have h_form :
      star η ⬝ᵥ (weylGramOver * schur κ fun τ : Φ ↦ diagonal fun a : n τ ↦ (d τ a : ℂ)) *ᵥ η =
        ∑ T : ColumnFilling n κ,
          (fillingDiagonalEntry d T : ℂ) * (‖(fillingMatrixOver ℂ n κ *ᵥ η) T‖ : ℂ) ^ 2 :=
    dotProduct_weylGram_schur_diagonal d η
  have h_norm : (weylNormSq η : ℂ) =
      ∑ T : ColumnFilling n κ, (‖(fillingMatrixOver ℂ n κ *ᵥ η) T‖ : ℂ) ^ 2 := by
    simpa [coe_weylNormSq, fillingDiagonalEntry] using
      dotProduct_weylGram_schur_diagonal (fun _ _ ↦ 1) η
  -- A column of height `h` has `h` distinct rows.
  have h_entry (T : ColumnFilling n κ) :
      fillingDiagonalEntry d T ≤ columnBoundProd n κ ρ := by
    simp only [fillingDiagonalEntry, columnBoundProd, ← Fin.prod_const]
    gcongr with τ _ h _ j
    simpa [prod_image (fillingRows_injective T τ h j).injOn,
      card_image_of_injective _ (fillingRows_injective T τ h j)] using
      h_prod τ (univ.image (fillingRows T τ h j))
  rw [h_form, h_norm, mul_sum]
  exact sum_le_sum fun T _ ↦
    mod_cast mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (h_entry T)) (sq_nonneg _)

open scoped Matrix.Norms.L2Operator

/-- Pull back the compound matrix bounds along the filling matrix. -/
private lemma star_dotProduct_weylGram_schur_conjTranspose_mul_self_le
    {m : Φ → Type} [∀ τ, Fintype (m τ)] (z : ∀ τ : Φ, Matrix (m τ) (n τ) ℂ)
    (ξ : WeylIndexFamily n κ → ℂ) :
    star ξ ⬝ᵥ (weylGramOver * schur κ fun τ ↦ (z τ)ᴴ * z τ) *ᵥ ξ ≤
      ((∏ τ : Φ, ∏ p : Σ h : Fin (rankAt n τ), Fin (κ τ h),
        ‖((z τ).submatrix (rowEquivFin m τ).symm (rowEquivFin n τ).symm).compound p.1‖ ^ 2
          : ℝ) : ℂ) * weylNormSq ξ := by
  let Col := Σ τ : Φ, Σ h : Fin (rankAt n τ), Fin (κ τ h)
  let e (T : ColumnFilling n κ) (s : Col) : Set.powersetCard (Fin (rankAt n s.1)) s.2.1 :=
    Set.powersetCard.ofFinEmbEquiv (.ofStrictMono _ (T s.1 s.2.1 s.2.2).2)
  have he : Function.Injective e := fun _ _ h ↦ by
    ext τ h' j s; exact congrArg Fin.val <|
      DFunLike.congr_fun (Set.powersetCard.ofFinEmbEquiv.injective (congrFun h ⟨τ, h', j⟩)) s
  let A (s : Col) :=
    ((z s.1).submatrix (rowEquivFin m s.1).symm (rowEquivFin n s.1).symm).compound s.2.1
  have h_eq : minorsMatrix κ (fun τ ↦ (z τ)ᴴ * z τ) =
      (kroneckerPi fun s ↦ (A s)ᴴ * A s).submatrix e e := by
    ext T T'; simp only [submatrix_apply, kroneckerPi_apply, Col, Fintype.prod_sigma,
      minorsMatrix_apply, A, ← compound_conjTranspose, ← compound_mul, compound_apply,
      conjTranspose_submatrix, submatrix_mul_equiv, submatrix_submatrix, e,
      Equiv.symm_apply_apply]; rfl
  have h_kron := Matrix.le_iff.mp <| kroneckerPi_le_kroneckerPi
    (fun s ↦ (posSemidef_conjTranspose_mul_self (A s)).nonneg)
    fun s ↦ Matrix.le_iff.mpr <| (l2_opNorm_sq_le_iff_posSemidef (sq_nonneg _)).mp le_rfl
  rw [kroneckerPi_smul, kroneckerPi_one,
    show ∏ s : Col, ‖A s‖ ^ 2 = ∏ τ, ∏ p, ‖A ⟨τ, p⟩‖ ^ 2 from Fintype.prod_sigma _] at h_kron
  let F := fillingMatrixOver ℂ n κ
  have h_gram : (weylGramOver : Matrix _ _ ℂ) = Fᴴ * F := by
    simp [weylGramOver_eq_transpose_mul, F, conjTranspose, transpose_map, Function.comp_def]
  have h_q := (h_kron.submatrix e).dotProduct_mulVec_nonneg (F *ᵥ ξ)
  simp only [submatrix_sub, submatrix_smul, Pi.sub_apply, Pi.smul_apply, submatrix_one e he,
    ← h_eq, star_mulVec_dotProduct, mulVec_mulVec, Matrix.sub_mul, smul_mul, Matrix.one_mul,
    sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, dotProduct_smul, Complex.real_smul,
    ← h_gram, ← coe_weylNormSq] at h_q
  rwa [← fillingMatrixOver_mul_schur, ← Matrix.mul_assoc, ← h_gram] at h_q

section FitsRanks

variable (hF : FitsRanks n n' κ)
include hF

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (n' τ)] in
/-- Count the boxes of the diagram by rows and by columns. Assume `FitsRanks n n' κ`. The exponent
`diagramWeight (rankAt n') κ (τ, i)` is the number of columns of height `h` with
`i < h < #(n' τ)`. For `i < #(n τ)` these are the `schurDetExp n n' κ τ` columns of height `#(n τ)`
(none if `#(n τ) = #(n' τ)`) and the columns of height `h` with `i < h < #(n τ)`. -/
lemma prod_pow_diagramWeight_eq (ρ : Φ → ℕ → NNReal) :
    ∏ τ : Φ, ∏ i ∈ range (rankAt n τ), ρ τ i ^ diagramWeight (rankAt n') κ (τ, i) =
      (∏ τ : Φ, (∏ i ∈ range (rankAt n τ), ρ τ i) ^ schurDetExp n n' κ τ) *
        columnBoundProd n κ ρ := by
  classical
  rw [columnBoundProd, ← prod_mul_distrib]
  refine prod_congr rfl fun τ _ ↦ ?_
  -- Separate the columns of full height from those of smaller height.
  have h_weight (i : ℕ) (hi : i ∈ range (rankAt n τ)) :
      diagramWeight (rankAt n') κ (τ, i) =
        schurDetExp n n' κ τ + ∑ h ∈ Ioo i (rankAt n τ), κ τ h := by
    rw [diagramWeight_eq_of_fitsRanks hF, add_apply, diagramWeight_apply]
    simp [sum_apply, Finsupp.single_apply, ite_and, mem_range.mp hi, add_comm]
  rw [prod_congr rfl fun i hi ↦ congrArg (fun m ↦ ρ τ i ^ m) (h_weight i hi)]
  simp only [pow_add, prod_mul_distrib, prod_pow]
  congr 1
  -- Each column of height `h` contains exactly the rows `i < h`.
  rw [Fin.prod_univ_eq_prod_range (fun h ↦ (∏ i ∈ range h, ρ τ i) ^ κ τ h)]
  simp only [← prod_pow_eq_pow_sum, ← prod_pow]
  apply prod_comm'
  intro i h
  simp only [mem_range, mem_Ioo]
  omega

/-- Let `z τ` be complex `n' τ × n τ` matrices, and assume `FitsRanks n n' κ`: at each `τ`,
`#(n τ) ≤ #(n' τ)` and `κ τ h = 0` for `#(n τ) < h < #(n' τ)`. There are numbers `ρ τ i ≥ 0` (in the
proof, the squares of the sorted singular values of `z τ`) with two properties. (a)
`∑ i < #(n τ), ρ τ i` is at most `∑ a b, ‖z τ a b‖ ^ 2`. (b) For every complex coordinate vector `ξ`
on `WeylIndexFamily n κ`, the squared Gram norm `weylNormSq` of the Schur matrix image
`schur κ z *ᵥ ξ` is at most `∏ τ, ∏ i < #(n τ), ρ τ i ^ λ(τ, i)` times `weylNormSq ξ`, where
`λ(τ, i) = diagramWeight (rankAt n') κ (τ, i)` is the sum of `κ τ h` over `i < h < #(n' τ)`. -/
lemma weylNormSq_schur_le (z : ∀ τ : Φ, Matrix (n' τ) (n τ) ℂ) :
    ∃ ρ : Φ → ℕ → NNReal,
      -- (a)
      (∀ τ : Φ, (range (rankAt n τ)).sum (ρ τ) ≤ ∑ a : n' τ, ∑ b : n τ, ‖z τ a b‖ ^ 2) ∧
      -- (b)
      ∀ ξ : WeylIndexFamily n κ → ℂ,
        weylNormSq (schur κ z *ᵥ ξ) ≤
          (∏ τ : Φ, ∏ i ∈ range (rankAt n τ), ρ τ i ^ diagramWeight (rankAt n') κ (τ, i)) *
            weylNormSq ξ := by
  let Z (τ : Φ) := (z τ).submatrix (rowEquivFin n' τ).symm (rowEquivFin n τ).symm
  let ρ (τ : Φ) (i : ℕ) : NNReal := ⟨(toEuclideanLin (Z τ)).singularValues i ^ 2, sq_nonneg _⟩
  let c : ℝ := ∏ τ : Φ, (∏ i ∈ range (rankAt n τ), (ρ τ i : ℝ)) ^ schurDetExp n n' κ τ
  let M : ℝ := ∏ τ : Φ, ∏ p : Σ h : Fin (rankAt n τ), Fin (κ τ h), ‖(Z τ).compound p.1‖ ^ 2
  refine ⟨ρ, fun τ ↦ ?_, fun ξ ↦ ?_⟩
  · have h_tr := (isHermitian_conjTranspose_mul_self (Z τ)).sum_eigenvalues₀_eq_re_trace
    rw [trace_mul_comm, re_trace_mul_conjTranspose_self] at h_tr
    simp_rw [eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues] at h_tr
    rw [NNReal.coe_sum (f := ρ τ), ← Fintype.card_fin (rankAt n τ), ← Fin.sum_univ_eq_sum_range]
    exact le_of_eq <| h_tr.trans <| Fintype.sum_equiv (rowEquivFin n' τ).symm _ _ fun _ ↦
      Fintype.sum_equiv (rowEquivFin n τ).symm _ _ fun _ ↦ rfl
  have h_det (τ : Φ) : ((z τ)ᴴ * z τ).det = ∏ i ∈ range (rankAt n τ), (ρ τ i : ℂ) := by
    rw [← det_submatrix_equiv_self (rowEquivFin n τ).symm,
      ← submatrix_mul_equiv _ _ _ (rowEquivFin n' τ).symm, ← conjTranspose_submatrix,
      (isHermitian_conjTranspose_mul_self (Z τ)).det_eq_prod_eigenvalues₀]
    simp_rw [eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues]
    rw [← Fintype.card_fin (rankAt n τ), ← Fin.prod_univ_eq_prod_range]; rfl
  have h_scalar : c * M =
      ∏ τ : Φ, ∏ i ∈ range (rankAt n τ), (ρ τ i : ℝ) ^ diagramWeight (rankAt n') κ (τ, i) := by
    rw [← prod_mul_distrib]; refine prod_congr rfl fun τ _ ↦ ?_
    rw [prod_pow, Matrix.prod_l2_opNorm_compound _ _ _ fun p _ ↦ p.1.isLt.le, ← prod_pow,
      ← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi ↦ ?_
    have h_exp : diagramWeight (rankAt n') κ (τ, i) =
        schurDetExp n n' κ τ + #{p : Σ h : Fin (rankAt n τ), Fin (κ τ h) | i < (p.1 : ℕ)} := by
      rw [diagramWeight_eq_of_fitsRanks hF, add_apply, diagramWeight_apply, card_filter,
        Fintype.sum_sigma, show Ioo i (rankAt n τ) = (range (rankAt n τ)).filter (i < ·) by grind,
        sum_filter, ← Fin.sum_univ_eq_sum_range]
      simp [Finsupp.single_apply, ite_and, mem_range.mp hi, apply_ite card, add_comm]
    rw [h_exp, pow_add, ← pow_mul, mul_comm _ 2, pow_mul]; rfl
  suffices (weylNormSq (schur κ z *ᵥ ξ) : ℂ) ≤ ((c * M : ℝ) : ℂ) * weylNormSq ξ by
    exact_mod_cast h_scalar ▸ this
  rw [coe_weylNormSq, star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc (schur κ z)ᴴ, GL.schur_conjTranspose_weylGram_schur hF, smul_mulVec,
    dotProduct_smul, smul_eq_mul, ofReal_mul, mul_assoc,
    show ∏ τ : Φ, ((z τ)ᴴ * z τ).det ^ schurDetExp n n' κ τ = (c : ℂ) by simp [c, h_det]]
  exact mul_le_mul_of_nonneg_left (star_dotProduct_weylGram_schur_conjTranspose_mul_self_le z ξ)
    (zero_le_real.mpr <| prod_nonneg fun _ _ ↦ pow_nonneg (prod_nonneg fun _ _ ↦ by positivity) _)

end FitsRanks

end New

/-!
## Base change, integrality and invariant metric of weight representations

`New.weylRep κ e g` is ∏_τ det(g_τ)^e_τ times the Schur matrix of g.
-/

section WeightRepBasic

open Matrix ComplexConjugate Units

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {T R S : Type} [CommRing R] [CommRing S] [Fintype T] [DecidableEq T]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  (γ : U (stdSpace E n).J) (v : WeylIndex n κ → ℂ)

/-- Base change: applying a ring map f entrywise to the matrices g_τ applies f entrywise to the
matrix `New.weylRep` κ e g (∏_τ det(g_τ)^{e_τ} times the Schur matrix of g). -/
lemma weylRep_map {κ : T → ℕ → ℕ} {e : T → ℤ} (f : R →+* S) (g : T → GL n R) :
    weylRep κ e (fun τ : T ↦ GeneralLinearGroup.map f (g τ)) = (weylRep κ e g).map f := by
  change ((∏ τ, (GeneralLinearGroup.map f (g τ)).det ^ e τ : Sˣ) : S) •
      schur κ (fun τ ↦ (g τ : Matrix n n R).map f) =
    (((∏ τ, (g τ).det ^ e τ : Rˣ) : R) • schur κ (fun τ ↦ (g τ : Matrix n n R))).map f
  rw [Matrix.map_smul' (hf := map_mul f), schur_map .refl]
  refine congrArg (· • _) ?_
  change ((∏ τ, (GeneralLinearGroup.map f (g τ)).det ^ e τ : Sˣ) : S) =
    ((Units.map f (∏ τ, (g τ).det ^ e τ) : Sˣ) : S)
  simp only [GeneralLinearGroup.map_det, map_prod, map_zpow]

/-- Integrality: if every g_τ is an invertible matrix over the subring A (with inverse over A,
`New.intGL`), then every entry of `New.weylRep` κ e g lies in A. -/
lemma weylRep_entry_mem {κ : T → ℕ → ℕ} {e : T → ℤ} (A : Subring R) {g : T → GL n R}
    (h_mem_intGL : ∀ τ : T, g τ ∈ intGL n A) (i j : WeylIndexFamily (fun _ : T ↦ n) κ) :
    weylRep κ e g i j ∈ A := by
  -- Each `g τ` is the image of an invertible matrix over `A`, and `weylRep` commutes with
  -- ring maps.
  choose g₀ hg₀ using (h_mem_intGL : ∀ τ : T, ∃ g₀ : GL n A,
    GeneralLinearGroup.map A.subtype g₀ = g τ)
  simp [← funext hg₀, weylRep_map]

/-- The component at the infinite place w of the rational embedding of γ, as a matrix, is γ with
the embedding Φ_w chosen by the CM type applied to its entries. -/
lemma stdSpace_ratEmbed_apply (w : NumberField.InfinitePlace E) :
    (((stdSpace E n).ratEmbed γ).1 w).val.val = (Φ w).mapMatrix γ := by
  ext i j
  rw [← G.adeleMatrix_fst]
  change ((1 * (γ.val.val.map toAdele) * 1 : Matrix n n (𝔸 E)) i j).1 w = _
  simp

/-- On the definite space `New.stdSpace`, γ acts by `New.weylRep` at the family of matrices
Φ_τ(γ̄). -/
lemma stdSpace_weightRep_apply :
    (stdSpace E n).weightRep κ e γ v =
      weylRep κ e (fun τ : NumberField.InfinitePlace E ↦
        GeneralLinearGroup.map ((Φ τ).comp conj) γ) *ᵥ v := by
  refine congrArg (fun g ↦ weylRep κ e g *ᵥ v) ?_
  ext
  simp [stdSpace_ratEmbed_apply, starRingEnd_apply (R := E)]

/-- The Gram pairing on coordinate vectors of weight κ is invariant under the product of the
compact groups U(n), acting in weight (κ, e). -/
lemma gramForm_conjWeylRep {κ : T → ℕ → ℕ} {e : T → ℤ} (x : T → USign 1) (ξ η : WeylIndex n κ → ℂ) :
    gramForm (n := n) (conjWeylRep κ e x ξ) (conjWeylRep κ e x η) = gramForm ξ η := by
  -- `conjWeylRep` acts through the entrywise conjugates `g τ` of the `x τ`, again unitary.
  let g (τ : T) : Matrix n n ℂ := (x τ : Matrix n n ℂ).map conj
  have h_unitary (τ : T) : (g τ)ᴴ * g τ = 1 := by
    simpa [U.map, g, star_eq_conjTranspose] using
      mem_unitaryGroupOf_iff.mp (U.map conj (by simp) rfl (x τ)).prop
  have h_det (τ : T) : (g τ).det * conj (g τ).det = 1 := by
    simpa [mul_comm] using congrArg det (h_unitary τ)
  have h_rep (ζ : WeylIndex n κ → ℂ) :
      conjWeylRep κ e x ζ = (∏ τ, (g τ).det ^ e τ) • schur κ g *ᵥ ζ := by
    change (((∏ τ, (GeneralLinearGroup.map conj (x τ).val).det ^ e τ : ℂˣ) : ℂ) •
        schur κ g) *ᵥ ζ = _
    simp only [smul_mulVec, Units.coe_prod, Units.val_zpow_eq_zpow_val]
    rfl
  -- The determinant factor has absolute value one.
  have h_factor : (∏ τ, (g τ).det ^ e τ) * ∏ τ, conj (g τ).det ^ e τ = 1 := by
    simp [← Finset.prod_mul_distrib, ← mul_zpow, h_det]
  -- By `GL.schur_conjTranspose_weylGram_schur` the Schur matrix of unitary matrices keeps the Gram
  -- matrix.
  have h_gram : (schur κ g)ᴴ * ((weylGram _ κ).map (↑) * schur κ g) = (weylGram _ κ).map (↑) := by
    simp [GL.schur_conjTranspose_weylGram_schur .refl, h_unitary]
  simp [h_rep, gramForm, star_mulVec, dotProduct_mulVec, h_gram, ← mul_assoc, h_factor]

/-- After a ring map σ out of ℂ, γ acts by `New.weylRep` at the matrices σ(Φ_τ(γ̄)). -/
lemma map_weightRep (σ : ℂ →+* R) (γ : U (stdSpace E n).J) (v : WeylIndex n κ → ℂ) :
    σ ∘ (stdSpace E n).weightRep κ e γ v =
      weylRep κ e (fun τ : NumberField.InfinitePlace E ↦
        GeneralLinearGroup.map ((σ.comp (Φ τ)).comp conj) γ) *ᵥ σ ∘ v := by
  ext
  simp [stdSpace_weightRep_apply, σ.map_mulVec, weylRep_map]

/-- The Gram pairing of the σ-conjugates of two coordinate vectors, σ a ring endomorphism of ℂ,
is unchanged when a rational unitary matrix γ acts on both vectors first. -/
lemma gramForm_map_weightRep (σ : ℂ →+* ℂ) (γ : U (stdSpace E n).J) (u v : WeylIndex n κ → ℂ) :
    gramForm (σ ∘ (stdSpace E n).weightRep κ e γ u) (σ ∘ (stdSpace E n).weightRep κ e γ v) =
      gramForm (σ ∘ u) (σ ∘ v) := by
  -- The images `x τ` of `γ` under the embeddings `σ ∘ Φ τ` are unitary, and after `σ` the element
  -- `γ` acts as `x` does in `conjWeylRep`, because embeddings of the CM field commute with
  -- conjugation.
  let x (τ : NumberField.InfinitePlace E) : USign (1 : n → ℤˣ) :=
    U.map (σ.comp (Φ τ)) (by simp) (by simp [stdSpace]) γ
  have h_rep (w : WeylIndex n κ → ℂ) :
      σ ∘ (stdSpace E n).weightRep κ e γ w = conjWeylRep κ e x (σ ∘ w) := by
    rw [map_weightRep]
    refine congrArg (fun g ↦ weylRep κ e g *ᵥ σ ∘ w) ?_
    ext τ i j
    exact map_star_complex (σ.comp (Φ τ)) _
  rw [h_rep, h_rep, gramForm_conjWeylRep]

end New

end WeightRepBasic
