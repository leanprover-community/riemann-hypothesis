module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import TauCeti.Analysis.Matrix.DeterminantBound
public import New.Spanning.RemainingTerms.BorderedDeterminant
import Lib.General.Analysis.GaussianIntegral
import Lib.General.NumberTheory.SUnitsAndClassNumber
import New.Spanning.Unfolding.ReducedPoints

/-!
# Frames of near terms: short shared vectors and moves between frames

This file proves lemmas for counting the frames `γ f` of the remaining terms `p = (c', γ)` modulo
moves. Here `f = (e₁, …, e_ϱ, z)` is the standard frame, `New.frameImage γ` is the frame `γ f`, and
`Z = S.frameProducts γ` is the matrix of products of `f` with `γ f`. At boxed points the frames are
uniformly independent, so the vectors shared by the two frames of a near term are short.

## Main definitions and results

* `New.Filling.IsNearTermAt.eq_of_frameImage_eq`: near terms moved by elements of
  `New.Filling.classUnipotent₀` are determined by their frames.
* `New.Filling.HasCellRank.mulVec_eStar_eq_zero_and_sum_indexX₀_le`,
  `New.Filling.col_eq_zero_of_norm_lt_one`: certain vectors have a short `X₀`-part, and a short
  vector of the lattice of `c` in `X₀` is zero.
* `New.Filling.exists_mem_classUnipotent₀_frameImage_mul_eq`: take two terms with the same integral
  `S.frameProducts`, with nonzero leading minor of order `j`, and the same shared vectors, whose
  frames agree outside the first block of rows and differ in that block by `S.frameModulus` times an
  integral matrix. Then an element of `S.classUnipotent₀ c` carries one frame to the other.

Notions from other files:
* `New.Filling.paddedLeading`: the first j rows of Z, completed by rows of the identity matrix.
* `New.Filling.HasCellRank`: γ has cell rank j, that is, the flags of the two frames share vectors
  from the index j on (`NormOnePairOccursFrom`), the leading minor D_j of Z(γ) is nonzero, and the
  discriminant `termDisc` of γ is nonzero exactly when j = ϱ + 1.
* `New.Filling.classUnipotent₀`: the rational unipotent elements of level M for the class c that fix
  every vector of the frame.
* `New.Filling.IsNear`: γ is near if y and γ⁻¹y are both boxed points for some archimedean y.

## Relation to the literature

See `New.Spanning.RemainingTerms.Sum` for related work.
-/

@[expose] public section

/-!
## Short vectors of terms with a cell rank, and near terms with equal frames

Throughout, "`γ` has cell rank `j`" means `S.HasCellRank j γ` (this is not the level `M = S.M`). In
this section only `IsNearTermAt.eq_of_frameImage_eq` assumes `S.IsAdmissible`, and no lemma assumes
a primitive 5040th root of unity in `E`.
-/

section MiddleRelation

open Matrix Finset Pointwise Fin

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
  {c : S.Classes} {γ : S.G E} {j : Fin (𝔰.ϱ + 2)}

/-- Let `γ` have cell rank `j` (`HasCellRank`), let `Z = S.frameProducts γ` be the matrix of
products of the frame `f` with `γ f`, and let `k` be the last index or `j ≤ k`. The combination `y`
of the frame `γ f` with the coefficients of column `k` of `(paddedLeading j Z)⁻¹` has (a) no
coordinates along the isotropic vectors `e*_a` dual to the `e_a` and (b) an `X₀`-part of squared
length at most `1/5` under the embedding `Φ v` of every infinite place `v`. -/
lemma HasCellRank.mulVec_eStar_eq_zero_and_sum_indexX₀_le (h : S.HasCellRank j γ)
    (k : Fin (𝔰.ϱ + 1)) (hk : k.val < j → k = 𝔰.top) :
    let y : 𝔰.BesselIndex → E := frameImage γ *ᵥ col (paddedLeading j (S.frameProducts γ))⁻¹ k
    -- (a)
    (∀ a : Fin 𝔰.ϱ, y (eStar a) = 0) ∧
    -- (b)
    ∀ v : NumberField.InfinitePlace E, 5 * ∑ i : 𝔰.κ, ‖Φ v (y (𝔰.indexX₀ i))‖ ^ 2 ≤ 1 := by
  intro y
  obtain hjk | hkj := le_or_gt j.val k.val
  · -- For `j ≤ k` the vector is in the span of the standard frame, where these coordinates vanish.
    obtain ⟨w, hw⟩ := h.exists_shared_frame_vector hjk
    simp [y, ← hw, frameImage_one_mulVec]
  · -- Otherwise `k` is the last index and `paddedLeading j Z = Z`, so `Z` maps the column to the
    -- last basis vector. Then `N` times the sum is `1` minus a square, and `5 ≤ N`.
    obtain rfl : k = 𝔰.top := hk hkj
    let x : Fin (𝔰.ϱ + 1) → E := col (paddedLeading j (S.frameProducts γ))⁻¹ 𝔰.top
    have h_padded : paddedLeading j (S.frameProducts γ) = S.frameProducts γ := by
      ext a l
      simp [paddedLeading, a.is_le.trans_lt hkj]
    have hZ : S.frameProducts γ *ᵥ x = Pi.single 𝔰.top 1 := by
      nth_rw 1 [← h_padded]
      simp only [x]
      rw [← mulVec_single_one, mulVec_mulVec, h.paddedLeading_mul_inv, one_mulVec]
    refine ⟨frameImage_mulVec_eStar_eq_zero hZ, fun v ↦ ?_⟩
    calc 5 * ∑ i, ‖Φ v (y (𝔰.indexX₀ i))‖ ^ 2 ≤ S.N * ∑ i, ‖Φ v (y (𝔰.indexX₀ i))‖ ^ 2 := by
          grw [S.five_le_N]
      _ = ‖Φ v 1‖ ^ 2 - (S.N * ‖Φ v (x 𝔰.top)‖) ^ 2 := mul_sum_norm_sq_frameImage_mulVec_eq hZ v
      _ ≤ 1 := by simp [mul_nonneg]

/-- If `q` and `q'` are matrices whose columns lie in `Λ ∩ X₀`, for the lattice `Λ` of the class
`c`, then the hermitian products of their columns, the entries of `qᴴ * q'`, are algebraic
integers. -/
lemma isIntegral_conjTranspose_mul {ι : Type} {S : Filling E 𝔰} {c : S.Classes}
    {q q' : Matrix 𝔰.κ ι E} (hq : q ∈ S.integralColumns ι c) (hq' : q' ∈ S.integralColumns ι c)
    (l l' : ι) : IsIntegral ℤ ((qᴴ * q') l l') := by
  simpa [← algebraMap_mem_Ô, Matrix.mul_apply] using
    isIntMatrix_conjTranspose_mul_of_classCoordX₀ hq hq' l l'

/-- Let `l` be a matrix over `E` whose columns are vectors of `X₀` in the lattice of the class `c`
(their lattice coordinates `S.classCoordX₀ c * l` are integral). If column `i` has squared length
below `1` at every infinite place, it is zero. -/
lemma col_eq_zero_of_norm_lt_one {n : Type} {l : Matrix 𝔰.κ n E}
    (hl_int : l ∈ S.integralColumns n c) {i : n}
    (h_short : ∀ v : NumberField.InfinitePlace E, ∑ a : 𝔰.κ, ‖Φ v (l a i)‖ ^ 2 < 1) :
    l.col i = 0 := by
  -- The hermitian norm of column `i` is an algebraic integer whose conjugates all have absolute
  -- value below `1`, so it is `0`; and the form is definite on `X₀`.
  have h_int := isIntegral_conjTranspose_mul hl_int hl_int i i
  have h_small (v : NumberField.InfinitePlace E) : ‖Φ v ((lᴴ * l) i i)‖ < 1 :=
    calc _ = ‖∑ k, star (Φ v (l k i)) * Φ v (l k i)‖ := by simp [Matrix.mul_apply]
      _ ≤ ∑ k, ‖star (Φ v (l k i)) * Φ v (l k i)‖ := norm_sum_le _ _
      _ < 1 := by simpa [← sq] using h_short v
  exact eq_zero_of_star_dotProduct_self (eq_zero_of_forall_norm_lt_one h_int h_small)

/-- Left multiplication by a move for `c` preserves the terms over `(c, s, c')`. -/
lemma termsOver.mul_of_mem_classUnipotent₀ {u : S.G E} {s : S.ResidueGL} {c' : S.Classes}
    (hu : u ∈ S.classUnipotent₀ c) (hγ : γ ∈ S.termsOver c s c') :
    u * γ ∈ S.termsOver c s c' := by
  -- The principal level condition on `h_c⁻¹ u h_c` puts `u` over `(c, 1, c)`.
  have h_one : u ∈ S.termsOver c 1 c := hu.1.2
  simpa using termsOver.mul h_one hγ

/-- Let `S` satisfy the standing hypotheses `S.IsAdmissible` on the level and the sizes. Let `u` and
`u'` be in `U⁰_c = S.classUnipotent₀ c`, the rational unipotent elements of level `S.M` for the
class `c` that fix the standard frame. Let `p = (c', γ)` and `p' = (c'', γ')` be near terms for `c`
at the same position `t` (`IsNearTermAt`). If `u γ` and `u' γ'` have the same frame image
(`frameImage`), then `p = p'`. -/
lemma IsNearTermAt.eq_of_frameImage_eq [S.IsAdmissible]
    {t : S.reducedImage besselS} {p p' : S.Classes × S.G E}
    {u u' : S.G E} (hu : u ∈ S.classUnipotent₀ c) (hu' : u' ∈ S.classUnipotent₀ c)
    (hp : S.IsNearTermAt c t p) (hp' : S.IsNearTermAt c t p')
    (h_frame : frameImage (u * p.2).val.val = frameImage (u' * p'.2).val.val) :
    p = p' := by
  obtain ⟨⟨⟨-, hp_rep⟩, -⟩, s, hs, rfl⟩ := hp
  obtain ⟨⟨⟨-, hp'_rep⟩, -⟩, s', hs', h_label⟩ := hp'
  have h_over : u * p.2 ∈ S.termsOver c s p.1 := termsOver.mul_of_mem_classUnipotent₀ hu hs
  have h_over' : u' * p'.2 ∈ S.termsOver c s' p'.1 := termsOver.mul_of_mem_classUnipotent₀ hu' hs'
  -- Equal frames put `s` and `s'` in one coset; their labels are equal too, so `s' = s`.
  obtain rfl : s' = s := by
    have h_coset : s'⁻¹ * s ∈ S.reducedImage besselS :=
      termsOver.inv_mul_mem_reducedImage h_over' h_over h_frame.symm
    exact Subgroup.groupEquivQuotientProdSubgroup.injective
      (Prod.ext (QuotientGroup.eq.2 h_coset) h_label)
  -- So the classes agree, and the two terms lie in one double coset, which both represent.
  obtain ⟨h_class, h_mem⟩ : p.1 = p'.1 ∧ (u * p.2)⁻¹ * (u' * p'.2) ∈ S.classUnipotent₀ p.1 :=
    termsOver.eq_and_mem_classUnipotent₀ h_over h_over' h_frame
  have h_coset : DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent₀ p.1) p.2 =
      DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent₀ p.1) p'.2 :=
    (DoubleCoset.eq ..).2
      ⟨u'⁻¹ * u, mul_mem (inv_mem hu') hu, (u * p.2)⁻¹ * (u' * p'.2), h_mem, by group⟩
  exact Prod.ext h_class (by rw [← hp_rep, h_coset, h_class, hp'_rep])

end New.Filling

end MiddleRelation

/-!
## Uniform independence of frames at boxed points

At a boxed point `y` the coefficients of a combination of the vectors `y⁻¹ f_l` are bounded by a
power of `b` times its length.
-/

namespace New.Filling

open NumberField Matrix Finset Norms.L2Operator

/-- If the entries of `A` have norm at most `B`, those of its adjugate have norm at most
`(n ^ 2 * B) ^ n`, as they are minors of order `n` up to sign. -/
lemma norm_adjugate_le {n : ℕ} {B : ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : ∀ i j : Fin (n + 1), ‖A i j‖ ≤ B) (i j : Fin (n + 1)) :
    ‖A.adjugate i j‖ ≤ (n ^ 2 * B) ^ n := by
  have h_fact : (n.factorial : ℝ) ≤ ((n : ℝ) ^ 2) ^ n := by
    exact_mod_cast (Nat.factorial_le_pow n).trans
      (Nat.pow_le_pow_left (by simpa only [pow_two] using Nat.le_mul_self n) n)
  rw [mul_pow]
  exact (Matrix.norm_adjugate_apply_le hA i j).trans
    (mul_le_mul_of_nonneg_right h_fact (pow_nonneg ((norm_nonneg _).trans (hA i j)) _))

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- If the entries of a complex matrix of order `ϱ + 1` have norm at most `b ^ e`, where `b = S.b`
is the size parameter of the data `S`, those of its adjugate have norm at most `b ^ ((2 + e) ϱ)`. -/
lemma norm_adjugate_le_pow {e : ℕ} {A : 𝔰.FrameMatrix}
    (hA : ∀ i j : Fin (𝔰.ϱ + 1), ‖A i j‖ ≤ S.b ^ e) (i j : Fin (𝔰.ϱ + 1)) :
    ‖A.adjugate i j‖ ≤ S.b ^ ((2 + e) * 𝔰.ϱ) := by
  have hb : 0 ≤ S.b := b_pos.le
  have hϱ : (𝔰.ϱ : ℝ) ≤ S.b := (Nat.cast_le.2 𝔰.ϱ.le_succ).trans S.succ_le_b
  calc ‖A.adjugate i j‖ ≤ (𝔰.ϱ ^ 2 * S.b ^ e) ^ 𝔰.ϱ := norm_adjugate_le hA i j
    _ ≤ (S.b ^ 2 * S.b ^ e) ^ 𝔰.ϱ := by gcongr
    _ = S.b ^ ((2 + e) * 𝔰.ϱ) := by ring

/-- Let `y` be a point of the real unitary group `𝔰.G₁`. Let the vectors `y⁻¹ f_l = frameVector y l`
of the frame `f = (e₁, …, e_ϱ, z)` have length at most `S.frameBoxRadius = b ^ (37 n)`. Let `y` also
have length at most `b ^ (7 n)`. Here `b = S.b`, `ϱ` is the number of hyperbolic planes, and
`n = ϱ + 1`. The length `besselLength y` is the infimum of the operator norm `‖s y‖ + 1` over `s` in
the Bessel subgroup. Then each coefficient `x a` of the combination `∑ x l • frameVector y l` is at
most `b ^ (46 n²)` times the length of the combination. -/
lemma norm_coeff_le_norm_sum_frameVector {y : 𝔰.G₁} (h_box : y ∈ frameBox S.frameBoxRadius)
    (h_size : besselLength y ≤ S.b ^ (7 * 𝔰.n)) (x : Fin (𝔰.ϱ + 1) → ℂ) (a : Fin (𝔰.ϱ + 1)) :
    ‖x a‖ ≤ S.b ^ (46 * 𝔰.n ^ 2) * ‖∑ l : Fin (𝔰.ϱ + 1), x l • frameVector y l‖ := by
  -- Take `u` unipotent with `u y` small, and let `T` be its unitriangular matrix on the frame. As
  -- `u f = (u y) (y⁻¹ f)`, both `T` and `T x` are small, and `x = adj T (T x)`.
  have hb : 0 ≤ S.b := b_pos.le
  obtain ⟨u, hu, h_small⟩ : ∃ u ∈ besselU, ‖(u * y).val.val‖ ≤ S.b ^ (7 * 𝔰.n) :=
    RealPlace.exists_norm_le_of_besselLength_le h_size
  set T : 𝔰.FrameMatrix := frameMatrix u
  have h_image (x : Fin (𝔰.ϱ + 1) → ℂ) (i : Fin (𝔰.ϱ + 1)) :
      ‖(T *ᵥ x) i‖ ≤ S.b ^ (7 * 𝔰.n) * ‖∑ l, x l • frameVector y l‖ :=
    calc ‖(T *ᵥ x) i‖ = ‖∑ l, x l * u.val (𝔰.besselFrame i) (𝔰.besselFrame l)‖ := by
          rw [mulVec, dotProduct_comm]
          rfl
      _ ≤ ‖(u * y).val.val‖ * ‖∑ l, x l • frameVector y l‖ :=
        norm_sum_le_mul_norm_sum_frameVector id x _
      _ ≤ _ := by gcongr
  have h_entry (i k : Fin (𝔰.ϱ + 1)) : ‖T i k‖ ≤ S.b ^ (7 * 𝔰.n + 37 * 𝔰.n) :=
    calc ‖T i k‖ ≤ S.b ^ (7 * 𝔰.n) * ‖frameVector y k‖ := by
          simpa [Pi.single_apply] using h_image (Pi.single k 1) i
      _ ≤ _ := by
        grw [pow_add, h_box k]
        rfl
  have h_cramer : x a = ∑ i, T.adjugate a i * (T *ᵥ x) i := by
    change x a = (T.adjugate *ᵥ T *ᵥ x) a
    rw [mulVec_mulVec, adjugate_mul, det_eq_one_of_unitriangular (frameMatrix_unitriangular hu),
      one_smul, one_mulVec]
  have h_exponent : 1 + ((2 + (7 * 𝔰.n + 37 * 𝔰.n)) * 𝔰.ϱ + 7 * 𝔰.n) ≤ 46 * 𝔰.n ^ 2 := by
    nlinarith only [S.ten_pow_five_le_varrho, (rfl : 𝔰.n = 𝔰.ϱ + 1)]
  calc ‖x a‖ ≤ ∑ i, ‖T.adjugate a i‖ * ‖(T *ᵥ x) i‖ := by
        rw [h_cramer]
        exact norm_sum_le_of_le _ fun _ _ ↦ norm_mul_le _ _
    _ ≤ ∑ _ : Fin (𝔰.ϱ + 1), S.b ^ ((2 + (7 * 𝔰.n + 37 * 𝔰.n)) * 𝔰.ϱ) *
          (S.b ^ (7 * 𝔰.n) * ‖∑ l, x l • frameVector y l‖) := by
      gcongr with i
      · exact norm_adjugate_le_pow h_entry a i
      · exact h_image x i
    _ ≤ S.b ^ (1 + ((2 + (7 * 𝔰.n + 37 * 𝔰.n)) * 𝔰.ϱ + 7 * 𝔰.n)) *
          ‖∑ l, x l • frameVector y l‖ := by
      grw [Fin.sum_const, nsmul_eq_mul, S.succ_le_b]
      exact le_of_eq (by ring)
    _ ≤ _ := by grw [pow_le_pow_right₀ S.one_le_b h_exponent]

/-- At the infinite place `v`, for `y` giving a point of `𝔰.G₁` at each infinite place and a column
`x` over `E`: take `frameImage γ *ᵥ x`, embed each coordinate `i` by `Φ v`, divide it by
`S.basisScale v i`, and apply `(y v)⁻¹`. The result is the sum over `k` of
`Φ v (x k) / S.basisScale v (𝔰.besselFrame k)` times `frameVector (((S.ratToInf γ)⁻¹ * y) v) k`. -/
lemma sum_smul_frameVector_eq (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) (v : InfinitePlace E)
    (x : Fin (𝔰.ϱ + 1) → E) :
    ∑ k : Fin (𝔰.ϱ + 1), (Φ v (x k) / S.basisScale v (𝔰.besselFrame k)) •
        frameVector (((S.ratToInf γ)⁻¹ * y) v) k =
      .toLp 2 ((((y v)⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
        fun i : 𝔰.BesselIndex ↦ Φ v ((frameImage γ *ᵥ x) i) / S.basisScale v i) := by
  rw [← frameImage_ratToInf_mulVec_div γ v x, mulVec_mulVec]
  ext i
  simp [frameVector, mulVec, dotProduct, Matrix.mul_apply, mul_comm, -Fintype.sum_sum_type]

/-- Bound the norm of a single summand `(x k / S.basisScale v (𝔰.besselFrame k)) • frameVector z k`
for `z ∈ frameBox S.frameBoxRadius` and `‖x k‖ ≤ B`. -/
private lemma norm_div_basisScale_smul_frameVector_le [S.IsAdmissible] {z : 𝔰.G₁}
    (h_box : z ∈ frameBox S.frameBoxRadius) (v : InfinitePlace E) (x : Fin (𝔰.ϱ + 1) → ℂ)
    (B : ℝ) (hx : ∀ k : Fin (𝔰.ϱ + 1), ‖x k‖ ≤ B) (a k : Fin (𝔰.ϱ + 1)) :
    ‖(x k / S.basisScale v (𝔰.besselFrame k)) • frameVector z k‖ ≤
      B * (S.b ^ (23 * 𝔰.ϱ) / ‖S.basisScale v (𝔰.besselFrame a)‖) * S.b ^ (37 * 𝔰.n) := by
  have hb : 0 ≤ S.b := b_pos.le
  have hB : 0 ≤ B := (norm_nonneg _).trans (hx a)
  have h_scale : ‖S.basisScale v (𝔰.besselFrame k)‖⁻¹ ≤
      S.b ^ (23 * 𝔰.ϱ) / ‖S.basisScale v (𝔰.besselFrame a)‖ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (norm_pos_iff.2 (S.basisScale_ne_zero v _))
      (norm_pos_iff.2 (S.basisScale_ne_zero v _)), one_mul]
    exact S.norm_basisScale_besselFrame_le v a k
  have h_frame : ‖frameVector z k‖ ≤ S.b ^ (37 * 𝔰.n) := h_box k
  grw [norm_smul, norm_div, div_eq_mul_inv, hx k, h_scale, h_frame]

/-- Let `S` satisfy the standing hypotheses `S.IsAdmissible` on the level and the sizes, and let `v`
be an infinite place of the CM field `E`. Let the frame vectors `z⁻¹ f_k` at `z` have length at most
`S.frameBoxRadius = b ^ (37 n)`. Take their combination whose coefficients are numbers `x k` of norm
at most `B` divided by the scale factors `S.basisScale v` of the normalised basis. Its length is at
most `B b ^ (1 + 23 ϱ + 37 n)` divided by the norm of the scale factor of any frame vector `a`,
where `b = S.b` and `n = ϱ + 1`. -/
lemma norm_sum_div_basisScale_smul_frameVector_le [S.IsAdmissible] {z : 𝔰.G₁}
    (h_box : z ∈ frameBox S.frameBoxRadius) (v : InfinitePlace E) {x : Fin (𝔰.ϱ + 1) → ℂ} {B : ℝ}
    (hx : ∀ k : Fin (𝔰.ϱ + 1), ‖x k‖ ≤ B) (a : Fin (𝔰.ϱ + 1)) :
    ‖∑ k : Fin (𝔰.ϱ + 1), (x k / S.basisScale v (𝔰.besselFrame k)) • frameVector z k‖ ≤
      B * S.b ^ (1 + 23 * 𝔰.ϱ + 37 * 𝔰.n) / ‖S.basisScale v (𝔰.besselFrame a)‖ := by
  have hb : 0 ≤ S.b := b_pos.le
  have hB : 0 ≤ B := (norm_nonneg _).trans (hx a)
  have h_term (k : Fin (𝔰.ϱ + 1)) :
      ‖(x k / S.basisScale v (𝔰.besselFrame k)) • frameVector z k‖ ≤
        B * (S.b ^ (23 * 𝔰.ϱ) / ‖S.basisScale v (𝔰.besselFrame a)‖) * S.b ^ (37 * 𝔰.n) :=
    norm_div_basisScale_smul_frameVector_le h_box v x B hx a k
  grw [norm_sum_le_of_le _ fun k _ ↦ h_term k, Fin.sum_const, nsmul_eq_mul, S.succ_le_b]
  exact le_of_eq (by ring)

/-- Assume `S.IsAdmissible`, the standing hypotheses on the level and the sizes. Let `γ` be near
(`S.IsNear γ`): for some point `y` of `𝔰.G₁` at each infinite place, both `y` and `γ⁻¹ y` lie in
`boxedPoints`. Let `Y` be the first `j` rows of the matrix `S.frameProducts γ` of products
`h(f_i, γ f_l)`, completed by rows of the identity matrix. At every infinite place `v`, with
embedding `Φ v`, the entries of the adjugate of `Y` have norm at most
`S.b ^ ((2 + 134 𝔰.n) 𝔰.ϱ)`. -/
lemma IsNear.norm_adjugate_paddedLeading_le [S.IsAdmissible] {γ : S.G E} (h_near : S.IsNear γ)
    (j : Fin (𝔰.ϱ + 2)) (v : InfinitePlace E) (k l : Fin (𝔰.ϱ + 1)) :
    ‖Φ v ((paddedLeading j (S.frameProducts γ)).adjugate k l)‖ ≤ S.b ^ ((2 + 134 * 𝔰.n) * 𝔰.ϱ) := by
  have h_entry (i m : Fin (𝔰.ϱ + 1)) :
      ‖(Φ v).mapMatrix (paddedLeading j (S.frameProducts γ)) i m‖ ≤ S.b ^ (134 * 𝔰.n) := by
    rw [RingHom.mapMatrix_apply, map_apply, paddedLeading, of_apply]
    split_ifs
    · exact h_near.norm_frameProducts_le v i m
    · simpa using one_le_pow₀ S.one_le_b
    · simpa using pow_nonneg (zero_le_one.trans S.one_le_b) _
  have h_adj := norm_adjugate_le_pow h_entry k l
  rwa [← RingHom.map_adjugate] at h_adj

/-- The coordinates in the isotropic space `A` spanned by `e₁, …, e_ϱ` of the columns `k ≥ j` of
`γ f · adj Y`, where `f` is the frame, `γ f = frameImage γ`, and `Y` consists of the first `j` rows
of the matrix of products completed by rows of `1`; the columns `k < j` are set to `0`. For `γ` of
cell rank `j` these columns lie both in the span of `f` and in the span of `γ f`. There are none
when `j = ϱ + 1`. -/
noncomputable def sharedVectors (S : Filling E 𝔰) (j : Fin (𝔰.ϱ + 2)) (γ : S.G E) :
    Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E :=
  of fun (a : Fin 𝔰.ϱ) (k : Fin (𝔰.ϱ + 1)) ↦
    if j.val ≤ k.val then
      (frameImage γ.val.val * (paddedLeading j (S.frameProducts γ)).adjugate) (.inl a) k
    else 0

/-- Let `γ` have cell rank `j` (`S.HasCellRank j γ`). Let `k ≥ j`. Then column `k` of `γ f · adj Y`
lies in the span of the frame `f = frameImage 1`. Here `γ f = frameImage γ`, and `Y` is the first
`j` rows of the matrix of products `S.frameProducts γ`, completed by rows of the identity matrix. -/
lemma HasCellRank.exists_frameImage_one_mulVec_eq
    {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} (h : S.HasCellRank j γ) {k : Fin (𝔰.ϱ + 1)}
    (hk : j.val ≤ k.val) :
    ∃ w : Fin (𝔰.ϱ + 1) → E,
      frameImage 1 *ᵥ w = frameImage γ *ᵥ (paddedLeading j (S.frameProducts γ)).adjugate.col k := by
  set Y : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := paddedLeading j (S.frameProducts γ)
  obtain ⟨w, hw⟩ : ∃ w : Fin (𝔰.ϱ + 1) → E, frameImage 1 *ᵥ w = frameImage γ *ᵥ Y⁻¹.col k :=
    h.exists_shared_frame_vector hk
  obtain ⟨-, h_minor, -⟩ := h
  have h_det : Y.det ≠ 0 := by rwa [det_paddedLeading]
  have h_adj : Y.det • Y⁻¹.col k = Y.adjugate.col k := by simp [Matrix.inv_def, h_det]
  exact ⟨Y.det • w, by rw [← h_adj, mulVec_smul, mulVec_smul, hw]⟩

/-- Left multiplication by an element `u` of `besselU0`, the unipotent elements that fix each vector
of the frame `f`, does not change the matrix of products `h(f_i, γ f_l)`. -/
lemma frameProducts_mul_of_mem_besselU0 {u : S.G E} (hu : u ∈ besselU0)
    (γ : S.G E) : S.frameProducts (u * γ) = S.frameProducts γ := by
  obtain ⟨h_unip, h_fix⟩ : u⁻¹ ∈ besselU ∧ frameMatrix u⁻¹ = 1 := mem_besselU0_iff.1 (inv_mem hu)
  simpa [h_fix] using! frameGram_inv_mul (γ := γ) h_unip
