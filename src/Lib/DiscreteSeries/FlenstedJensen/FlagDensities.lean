module

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
public import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Lib.DiscreteSeries.FlenstedJensen.RightDerivatives
import Lib.General.LinearAlgebra.PolarDecomposition

/-!
# Integrals of densities over unitary groups

We study integrals over unitary groups `G = U(diag ε)` (`New.USign ε`) of functions that are
continuous on invertible matrices and transform under triangular matrices by the modulus character.
Here `New.IsBorelMatrix o b` says that `b` is invertible and upper triangular for the order `o`, `B`
denotes these triangular matrices, `New.diagChar (New.twoRho o _) b = ∏ i, b i i ^ (2ρ) i`, and `o`
is assumed injective. Integrals of such functions over `G` become integrals over an open part of
`U(n)`. The analogous densities for the maximal compact subgroup `K` of `G` are treated in
`New.integral_haarK_mul_left_of_density`.

## Main definitions and results

* `New.openOrbit`: the set `G B` of products of an element of `G` and a triangular matrix.
* `New.IsFlagDensity`: the transformation rule under triangular matrices.
* `New.integral_mul_left_eq_setIntegral_openOrbit`: the integral over `G` of a translate
  `F (x * g)` equals the integral over the part of `U(n)` in `x G B`.

Notions from other files:
* `New.USign ε`: the unitary group `U(J)` of the diagonal matrix of signs `J = New.signMatrix ε`.
* `New.twoRho l r`: the sum of the roots selected by `r` that are positive for `l`; its `i`-th entry
  is `#{j | r i j ∧ l j < l i} - #{j | r i j ∧ l i < l j}`.
* `New.lowerLiePart ε 1 o 2⁻¹`: the projection `X ↦ N - J Nᴴ J` to the Lie algebra of `U(J)`, where
  `N` is the part of `X` below the diagonal plus half its diagonal. `New.skewOfReal y` is the
  skew-Hermitian matrix with real coordinates `y`; `New.skewCoords` reads them back (real plus
  imaginary part over `√2` off the diagonal).

## Relation to the literature

Known; see `Lib.DiscreteSeries.Character.FormalDegree` and
`Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` for sources.
-/

@[expose] public section

namespace New

/-!
## The open orbit of U(p,q) on flags and change of variables

* `New.lintegral_openOrbit_le`: an inequality between integrals over two unitary groups, each
  restricted to a translate of an open orbit.

The inequality holds for any two signatures, so using it both ways gives an equality.
-/

section OpenFlagOrbit

open Matrix MeasureTheory Complex ComplexOrder Norms.L2Operator LinearMap Finset U

variable {n : Type} [Fintype n] [DecidableEq n] {o : n → ℤ} {b c : Matrix n n ℂ}

/-- The set `G B` of matrices `g * b` with `g` in `U(diag ε)` and `b` invertible and upper
triangular for the order `o`: the preimage of an open orbit of `G` on flags. -/
def openOrbit (ε : n → ℤˣ) (o : n → ℤ) : Set (Matrix n n ℂ) :=
  {y : Matrix n n ℂ | ∃ g : USign ε, ∃ b : Matrix n n ℂ, IsBorelMatrix o b ∧ y = g * b}

/-- The function `F` on matrices is a density on the flags of the order `o`:
`F (y * b) = |∏ i, b i i ^ (2ρ) i| ^ 2 • F y` for `y` invertible and `b` invertible and upper
triangular for `o`, where `2ρ = twoRho o ⊤`. The matrices `b` are upper triangular in the order of
increasing `o`, so this `2ρ` is minus the sum of the roots of the triangular group. -/
def IsFlagDensity {E : Type*} [SMul ℝ E] (o : n → ℤ) (F : Matrix n n ℂ → E) : Prop :=
  ∀ (y : GL n ℂ) (b : Matrix n n ℂ), IsBorelMatrix o b →
    F (y * b) = ‖diagChar (twoRho o ⊤) b‖ ^ 2 • F y

/-- Uniqueness of the factorisation. Let `o` be injective. If `g * b = g' * c` with `g`, `g'` in
`U(diag ε)`, `b`, `c` triangular and all ratios `c i i / b i i` positive reals, then `g = g'`. -/
lemma IsBorelMatrix.unitary_eq_of_mul_eq (ho : o.Injective) (ε : n → ℤˣ) {g g' : USign ε}
    (hb : IsBorelMatrix o b) (hc : IsBorelMatrix o c) (h_eq : g * b = g' * c)
    (h_pos : ∀ i : n, 0 < c i i / b i i) : g = g' := by
  -- Write `g = g' * t`. Then `t = c * b⁻¹` is triangular and in the group, hence diagonal with
  -- entries `exp (θ i * I)` of norm one; these are the positive numbers `c i i / b i i`.
  obtain ⟨t, rfl⟩ : ∃ t : USign ε, g' * t = g := mul_left_surjective g' g
  obtain rfl : t * b = c := by simpa [mul_assoc] using h_eq
  have ht : IsBorelMatrix o t := by simpa [hb.right] using hc.mul hb.inv
  obtain ⟨θ, hθ⟩ : ∃ θ : n → ℝ, (t : Matrix n n ℂ) = diagonal fun i : n ↦ cexp (θ i * I) :=
    ht.exists_eq_diagonal_exp ho
  have h_one (i : n) : cexp (θ i * I) = 1 := by
    simpa [hθ, hb.diag_ne_zero ho] using eq_coe_norm_of_nonneg (h_pos i).le
  exact Subtype.ext (Units.ext (by simp [hθ, h_one]))

/-- Let `o` be injective and `b` triangular. If `y` vanishes at all entries further below the
diagonal than `(i, j)`, then conjugation by `b` multiplies the entry `(i, j)` of `y` by
`b i i * b⁻¹ j j`. -/
lemma IsBorelMatrix.mul_mul_inv_apply (ho : o.Injective) (hb : IsBorelMatrix o b)
    {y : Matrix n n ℂ} {i j : n} (hy : ∀ k l : n, o i - o j < o k - o l → y k l = 0) :
    (b * y * b⁻¹) i j = b i i * y i j * b⁻¹ j j := by
  simp_rw [Matrix.mul_apply, sum_mul, ← sum_product']
  refine sum_eq_single_of_mem (j, i) (by simp) fun ⟨l, k⟩ _ _ ↦ ?_
  -- An outer factor vanishes unless `o i ≤ o k` and `o l ≤ o j`; in that case `y k l` vanishes.
  have b_tri : o k < o i → b i k = 0 := fun h ↦ hb.left h
  have inv_tri : o j < o l → b⁻¹ l j = 0 := fun h ↦ hb.inv.left h
  have h_further : o i ≤ o k → o l ≤ o j → o i - o j < o k - o l := by grind [Function.Injective]
  change b i k * y k l * b⁻¹ l j = 0
  grind

/-- Let `o` be injective and `J = diag ε`. The real coordinates (`skewCoords`: real plus imaginary
part, divided by `√2` off the diagonal) of `J * (N - J Nᴴ J)`, where `N` is the part of `Z` below
the diagonal plus half its diagonal, in terms of the entries of `Z` on and below the diagonal. -/
lemma skewCoords_signMatrix_mul_lowerLiePart_apply (ho : o.Injective) (ε : n → ℤˣ)
    (Z : Matrix n n ℂ) (i j : n) :
    skewCoords (signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i j =
      if o j < o i then ε i * ((Z i j).re + (Z i j).im) / √2
      else if o i < o j then ε j * ((Z j i).im - (Z j i).re) / √2
      else ε i * (Z i i).im := by
  -- With `N` the part of `Z` below the diagonal plus half its diagonal, the matrix is
  -- `J * (N - J * Nᴴ * J) = J * N - Nᴴ * J`. In each case we compute its entry `(i, j)`.
  have h_sign : (ε i * ε i : ℂ) = 1 := by exact_mod_cast Int.units_coe_mul_self (ε i)
  rcases lt_trichotomy (o i) (o j) with h_lt | h_eq | h_gt
  · have h_ne : i ≠ j := ne_of_apply_ne o h_lt.ne
    have h_entry : (signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i j = -(star (Z j i) * ε j) := by
      simp [lowerLiePart, signMatrix, h_lt, h_lt.not_gt, h_ne.symm, h_ne, ← mul_assoc, h_sign]
    simp [skewCoords, h_entry, h_lt, h_lt.not_gt, h_ne, field, neg_add_eq_sub]
  · obtain rfl : i = j := ho h_eq
    have h_entry : (signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i i = ε i * (Z i i).im * I := by
      simp [lowerLiePart, signMatrix, mul_sub, ← mul_assoc, h_sign, im_eq_sub_conj, field]
    simp [skewCoords, h_entry]
  · have h_ne : i ≠ j := ne_of_apply_ne o h_gt.ne'
    have h_entry : (signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i j = ε i * Z i j := by
      simp [lowerLiePart, signMatrix, h_gt, h_gt.not_gt, h_ne.symm, h_ne]
    simp [skewCoords, h_entry, h_gt, h_ne, mul_add]

section

omit [Fintype n]

/-- Off the diagonal, the coordinate `y i j` is read off from the entry `(i, j)` of
`skewOfReal y`. -/
lemma re_add_im_skewOfReal_div (y : Matrix n n ℝ) {i j : n} (h_ne : i ≠ j) :
    ((skewOfReal y i j).re + (skewOfReal y i j).im) / √2 = y i j := by
  simp [skewOfReal, h_ne, ← add_div, div_div]

/-- Off the diagonal, the coordinate `y i j` is read off from the entry `(j, i)` of
`skewOfReal y`. -/
lemma im_sub_re_skewOfReal_swap_div (y : Matrix n n ℝ) {i j : n} (h_ne : i ≠ j) :
    ((skewOfReal y j i).im - (skewOfReal y j i).re) / √2 = y i j := by
  simp [skewOfReal, h_ne.symm, ← sub_div, div_div]

/-- The imaginary part of a diagonal entry of `skewOfReal y` equals `y i i`. -/
lemma im_skewOfReal_diag (y : Matrix n n ℝ) (i : n) : (skewOfReal y i i).im = y i i := by
  simp [skewOfReal]

end

omit [DecidableEq n] in
/-- Let `o` be injective and `d` a vector with nonzero entries. The product over all pairs
`(i, j)` of the ratio of `d` at the later index to `d` at the earlier index is
`(∏ i, d i ^ (2ρ) i) ^ 2`, where `2ρ = twoRho o ⊤`. -/
lemma prod_prod_ite_div_eq_prod_zpow_twoRho_sq (ho : o.Injective) {d : n → ℝ}
    (hd : ∀ i : n, d i ≠ 0) :
    (∏ i : n, ∏ j : n, if o i < o j then d j / d i else d i / d j) =
      (∏ i : n, d i ^ twoRho o ⊤ i) ^ 2 := by
  let r (i j : n) : ℝ := (if o j < o i then d i else 1) / if o i < o j then d i else 1
  have h_row (i : n) : d i ^ twoRho o ⊤ i = ∏ j : n, r i j := by
    simp [r, twoRho, zpow_sub₀ (hd i), prod_div_distrib, ← prod_filter]
  have h_pair (i j : n) : (if o i < o j then d j / d i else d i / d j) = r i j * r j i := by
    rcases lt_trichotomy (o i) (o j) with h_lt | h_eq | h_gt
    · simp [r, h_lt, h_lt.not_gt, div_eq_inv_mul]
    · simp [r, hd, ho h_eq]
    · simp [r, h_gt, h_gt.not_gt, div_eq_mul_inv]
  calc _ = (∏ i : n, ∏ j : n, r i j) * ∏ i : n, ∏ j : n, r j i := by
        simp only [h_pair, prod_mul_distrib]
    _ = (∏ i : n, ∏ j : n, r i j) ^ 2 := by rw [sq, prod_comm (f := fun i j : n ↦ r j i)]
    _ = (∏ i : n, d i ^ twoRho o ⊤ i) ^ 2 := by simp only [h_row]

/-- Entry formula for the Jacobian matrix in `abs_det_lowerLiePart`: for an injective ordering `o`,
a Borel matrix `b` with diagonal `d : n → ℝ`, signs `ε`, `ε'`, and pairs `(i, j)` and `q` with
`|o q.1 - o q.2| ≤ |o i - o j|`, the `(i, j)` coordinate of the image of `Matrix.single q.1 q.2 1`
vanishes unless `q = (i, j)`, and equals `ε j * (ε' j * d j / d i)` if `o i < o j` and
`ε i * (ε' i * d i / d j)` otherwise. -/
private lemma skewCoords_lowerLiePart_conj_single (ho : o.Injective) (ε : n → ℤˣ)
    (hb : IsBorelMatrix o b) {d : n → ℝ} (hd : ∀ i : n, (d i : ℂ) = b i i) (ε' : n → ℤˣ)
    (i j : n) (q : n × n) (h_dist : |o q.1 - o q.2| ≤ |o i - o j|) :
    skewCoords (signMatrix ε * lowerLiePart ε 1 o 2⁻¹
      (b * (signMatrix ε' * skewOfReal (Matrix.single q.1 q.2 1)) * b⁻¹)) i j =
      (if o i < o j then (ε j : ℝ) * (ε' j * d j / d i) else ε i * (ε' i * d i / d j)) *
        Matrix.single q.1 q.2 1 i j := by
  set Y : Matrix n n ℂ := skewOfReal (Matrix.single q.1 q.2 1)
  set Z : Matrix n n ℂ := b * (signMatrix ε' * Y) * b⁻¹
  have Z_apply (a c : n) (h_ac : |o q.1 - o q.2| ≤ o a - o c) :
      Z a c = (ε' a * d a / d c : ℝ) * Y a c := by
    have h_zero (k l : n) (h_further : o a - o c < o k - o l) : (signMatrix ε' * Y) k l = 0 := by
      have h_ne : ¬(q.1 = k ∧ q.2 = l) ∧ ¬(q.1 = l ∧ q.2 = k) := by grind
      simp [Y, signMatrix, skewOfReal, Matrix.single_apply, h_ne]
    calc Z a c = b a a * (signMatrix ε' * Y) a c * b⁻¹ c c := hb.mul_mul_inv_apply ho h_zero
      _ = _ := by simp [signMatrix, hb.inv_apply_diag ho, hd, field]
  rw [skewCoords_signMatrix_mul_lowerLiePart_apply ho]
  rcases lt_trichotomy (o i) (o j) with h_lt | h_eq | h_gt
  · rw [ite_eq_right h_lt.not_gt, ite_eq_left h_lt, ite_eq_left h_lt, Z_apply j i (by grind),
      re_ofReal_mul, im_ofReal_mul,
      ← im_sub_re_skewOfReal_swap_div (Matrix.single q.1 q.2 1) (ne_of_apply_ne o h_lt.ne)]
    ring
  · obtain rfl : i = j := ho h_eq
    simp [Z_apply i i (by simpa using h_dist), Y, im_skewOfReal_diag, mul_assoc]
  · rw [ite_eq_left h_gt, ite_eq_right h_gt.not_gt, Z_apply i j (by grind), re_ofReal_mul,
      im_ofReal_mul, ← re_add_im_skewOfReal_div (Matrix.single q.1 q.2 1)
        (ne_of_apply_ne o h_gt.ne')]
    ring

/-- The Jacobian. Let `o` be injective, `b` triangular with positive diagonal, `J = diag ε`,
`J' = diag ε'`. Take a skew-Hermitian `Y` (real coordinates `New.skewOfReal`), conjugate `J' * Y` by
`b`, and project to the Lie algebra of `U(J)` by `New.lowerLiePart ε 1 o 2⁻¹`, the map
`X ↦ N - J Nᴴ J` with `N = lowerMask 1 o X` plus half the diagonal of `X`. Then multiply by `J` and
read off coordinates by `New.skewCoords`. The determinant of this real linear map has absolute value
`|∏ i, b i i ^ (2ρ) i| ^ 2`, where `(2ρ) i = #{j | o j < o i} - #{j | o i < o j}`. -/
lemma abs_det_lowerLiePart (ho : o.Injective) (ε : n → ℤˣ) (hb : IsBorelMatrix o b)
    (h_pos : ∀ i : n, 0 < b i i) (ε' : n → ℤˣ) :
    |(skewCoords ∘ₗ mulLeft ℝ (signMatrix ε) ∘ₗ lowerLiePart ε 1 o 2⁻¹ ∘ₗ
        mulLeftRight ℝ (b, b⁻¹) ∘ₗ mulLeft ℝ (signMatrix ε') ∘ₗ skewOfReal).det| =
      ‖diagChar (twoRho o ⊤) b‖ ^ 2 := by
  -- Order the pairs `(i, j)` first by their distance `|o i - o j|` from the diagonal. Conjugation
  -- by `b` multiplies an entry by `b i i / b j j` and adds only entries further below the diagonal,
  -- so the matrix `T` of the map is triangular, and we multiply its diagonal entries.
  let key (p : n × n) : ℤ ×ₗ ℤ ×ₗ ℤ := toLex (|o p.1 - o p.2|, toLex (o p.1, o p.2))
  have key_inj : key.Injective := fun p q _ ↦ by simp_all [key, ho.eq_iff, Prod.ext_iff]
  let pairOrder : LinearOrder (n × n) := .lift' key key_inj
  have h_real (i : n) : ∃ d : ℝ, 0 < d ∧ (d : ℂ) = b i i := RCLike.pos_iff_exists_ofReal.1 (h_pos i)
  choose d hd_pos hd using h_real
  rw [← det_toMatrix (stdBasis ℝ n n)]
  set T : Matrix (n × n) (n × n) ℝ := toMatrix (stdBasis ℝ n n) (stdBasis ℝ n n) _ with hT_def
  -- Column `q` of `T` holds the coordinates of the image of `Matrix.single q.1 q.2 1`.
  have T_apply (p q : n × n) :
      T p q = skewCoords (signMatrix ε * lowerLiePart ε 1 o 2⁻¹
        (b * (signMatrix ε' * skewOfReal (Matrix.single q.1 q.2 1)) * b⁻¹)) p.1 p.2 := by
    simp [hT_def, toMatrix_apply, stdBasis, single_eq_of_single_single]
  -- The entries of `T` on and below its diagonal follow from `skewCoords_lowerLiePart_conj_single`.
  have hT (i j : n) (q : n × n) (hq : q ≤ (i, j)) :
      T (i, j) q =
        (if o i < o j then (ε j : ℝ) * (ε' j * d j / d i) else ε i * (ε' i * d i / d j)) *
          Matrix.single q.1 q.2 1 i j :=
    (T_apply (i, j) q).trans
      (skewCoords_lowerLiePart_conj_single ho ε hb hd ε' i j q (Prod.Lex.monotone_fst _ _ hq))
  have h_tri : T.IsUpperTriangular := fun p q (hq : q < p) ↦ by
    rw [hT p.1 p.2 q hq.le, single_apply_of_ne _ _ _ _ _ (Prod.ext_iff.not.1 hq.ne), mul_zero]
  have h_abs (i j : n) : |T (i, j) (i, j)| = if o i < o j then d j / d i else d i / d j := by
    simp [hT, apply_ite abs, abs_div, abs_mul, abs_unit_intCast, abs_of_pos (hd_pos _)]
  calc |T.det| = ∏ i : n, ∏ j : n, if o i < o j then d j / d i else d i / d j := by
        simp only [det_of_isUpperTriangular h_tri, abs_prod, Fintype.prod_prod_type, h_abs]
    _ = (∏ i : n, d i ^ twoRho o ⊤ i) ^ 2 :=
        prod_prod_ite_div_eq_prod_zpow_twoRho_sq ho fun i ↦ (hd_pos i).ne'
    _ = ‖diagChar (twoRho o ⊤) b‖ ^ 2 := by simp [diagChar, ← hd, abs_of_pos (hd_pos _)]

/-- For injective `o`, a point of the open orbit is `g * b` with `g` in `U(diag ε)` and `b`
triangular with positive diagonal. -/
lemma exists_mul_isBorelMatrix_of_mem_openOrbit (ho : o.Injective) (ε : n → ℤˣ) {y : Matrix n n ℂ}
    (hy : y ∈ openOrbit ε o) :
    ∃ g : USign ε, ∃ b : Matrix n n ℂ, IsBorelMatrix o b ∧ (∀ i : n, 0 < b i i) ∧ g * b = y := by
  obtain ⟨g, b, hb, rfl⟩ := hy
  -- Move the phases of the diagonal of `b` into `g`.
  let t : USign ε := diagTorus ε fun i : n ↦
    ⟨‖b i i‖ / b i i, by simp [Submonoid.unitSphere, hb.diag_ne_zero ho]⟩
  have ht : IsBorelMatrix o t := ⟨blockTriangular_diagonal _, GeneralLinearGroup.det_ne_zero t.val⟩
  refine ⟨g * t⁻¹, t * b, ht.mul hb, fun i ↦ ?_, by simp [mul_assoc]⟩
  simp [t, diagTorus, hb.diag_ne_zero ho]

/-- A chart at `1` for the factorisation. There is `ψ` with `ψ 1 = 0` and derivative the identity
at `1` such that each matrix `x` near `1` is `exp (L (ψ x)) * b`, where
`L = lowerLiePart ε 1 o 2⁻¹` takes values in the Lie algebra of `U(diag ε)` and `b` is triangular
with positive diagonal. -/
lemma exists_chart_exp_lowerLiePart_mul_borel (ε : n → ℤˣ) (o : n → ℤ) :
    ∃ ψ : Matrix n n ℂ → Matrix n n ℂ,
      HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 1 ∧ ψ 1 = 0 ∧
      ∀ᶠ x : Matrix n n ℂ in nhds 1, ∃ b : Matrix n n ℂ, IsBorelMatrix o b ∧
        (∀ i : n, 0 < b i i) ∧ x = NormedSpace.exp (lowerLiePart ε 1 o 2⁻¹ (ψ x)) * b := by
  set L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := lowerLiePart ε 1 o 2⁻¹
  have L_lower (Z : Matrix n n ℂ) : lowerMask 1 o (L Z) = lowerMask 1 o Z := by
    simp [L, lowerLiePart, signMatrix]
    grind
  obtain ⟨ψ, ⟨ψ_deriv, ψ_one⟩, chart⟩ :=
    exists_borel_chart 1 o L hasStrictFDerivAt_exp_zero NormedSpace.exp_zero (by simp) L_lower
  have accretive : ∀ᶠ x : Matrix n n ℂ in nhds 1, (1 + ψ x).IsAccretive :=
    ψ_deriv.continuousAt.const_add 1
      (IsAccretive.setOf_mem_nhds (by simp [ψ_one, PosDef.one.isAccretive]))
  refine ⟨ψ, ψ_deriv, ψ_one, (chart.and accretive).mono fun x ⟨hx, x_accretive⟩ ↦ ?_⟩
  obtain ⟨tri, -, x_eq⟩ := hx (by simp)
  refine ⟨1 + (1 - L) (ψ x), tri, fun i ↦ ?_, x_eq⟩
  -- The diagonal of `1 + (1 - L) (ψ x)` is the real part of that of `1 + ψ x`.
  simpa [L, lowerLiePart, lt_def, ← two_mul, signMatrix, mul_right_comm, ← Int.cast_mul]
    using x_accretive.diag_pos

/-- The set `openOrbit ε o = G B` is a neighbourhood of each of its points. -/
lemma openOrbit_mem_nhds (ε : n → ℤˣ) {y : Matrix n n ℂ} (hy : y ∈ openOrbit ε o) :
    openOrbit ε o ∈ nhds y := by
  obtain ⟨g, c, hc, rfl⟩ := hy
  obtain ⟨ψ, -, -, chart⟩ := exists_chart_exp_lowerLiePart_mul_borel ε o
  -- Carry the chart at `1` to `g * c` by the map `A` that takes `g * c` to `1`.
  let A : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := .mulLeftRight ℝ _ (g : Matrix n n ℂ)⁻¹ c⁻¹
  have A_tendsto : Filter.Tendsto A (nhds (g * c)) (nhds 1) :=
    A.cont.tendsto' (g * c) 1 (by simp [A, hc.2])
  filter_upwards [A_tendsto.eventually chart] with x ⟨b, hb, _, A_x⟩
  let u : USign ε := expU ⟨_, lowerLiePart_mem_unitaryLie ε 1 o 2⁻¹ (ψ (A x))⟩
  refine ⟨g * u, b * c, hb.mul hc, ?_⟩
  calc x = g * A x * c := by simp [A, mul_assoc, hc.2]
    _ = (g * u : USign ε) * (b * c) := by
      rw [A_x]
      simp [u, mul_assoc]

/-- Let `o` be injective and `y = Φ y * B y` for `y` in the open orbit, with `Φ y` in `U(diag ε)`
and `B y` triangular with positive diagonal. Then at each point `y` of the orbit `Φ` has the
derivative `Z ↦ Φ y * L ((Φ y)⁻¹ * Z * (B y)⁻¹)`, where `L = lowerLiePart ε 1 o 2⁻¹`. -/
lemma hasFDerivAt_unitary_factor_of_mem_openOrbit (ho : o.Injective) (ε : n → ℤˣ)
    {Φ : Matrix n n ℂ → USign ε} {B : Matrix n n ℂ → Matrix n n ℂ}
    (tri : ∀ y ∈ openOrbit ε o, IsBorelMatrix o (B y))
    (pos : ∀ y ∈ openOrbit ε o, ∀ i : n, 0 < B y i i) (factor : ∀ y ∈ openOrbit ε o, Φ y * B y = y)
    {y : Matrix n n ℂ} (hy : y ∈ openOrbit ε o) :
    HasFDerivAt (fun x : Matrix n n ℂ ↦ (Φ x : Matrix n n ℂ))
      ((Φ y : Matrix n n ℂ) • lowerLiePart ε 1 o 2⁻¹ ∘L
        ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) (Φ y : Matrix n n ℂ)⁻¹ (B y)⁻¹) y := by
  obtain ⟨ψ, ψ_deriv, ψ_one, chart⟩ := exists_chart_exp_lowerLiePart_mul_borel ε o
  set L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := lowerLiePart ε 1 o 2⁻¹
  -- Carry the chart at `1` to `y` by the map `A` that takes `y` to `1`.
  let A : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := .mulLeftRight ℝ _ (Φ y : Matrix n n ℂ)⁻¹ (B y)⁻¹
  have A_y : A y = 1 := by simpa [A, (tri y hy).2] using (congrArg A (factor y hy)).symm
  have near : ∀ᶠ x : Matrix n n ℂ in nhds y,
      (Φ x : Matrix n n ℂ) = Φ y * NormedSpace.exp (L (ψ (A x))) := by
    filter_upwards [(A.cont.tendsto' y 1 A_y).eventually chart, openOrbit_mem_nhds ε hy]
      with x ⟨b, tri_b, pos_b, (A_x : A x = NormedSpace.exp (L (ψ (A x))) * b)⟩ hx
    let u : USign ε := expU ⟨L (ψ (A x)), lowerLiePart_mem_unitaryLie ε 1 o 2⁻¹ (ψ (A x))⟩
    have x_eq : Φ x * B x = (Φ y * u : USign ε) * (b * B y) := by
      simpa [factor x hx, A, u, mul_assoc, (tri y hy).2]
        using congrArg ((Φ y : Matrix n n ℂ) * · * B y) A_x
    -- Both factorisations of `x` have positive diagonal, so they agree.
    rw [(tri x hx).unitary_eq_of_mul_eq ho ε (tri_b.mul (tri y hy)) x_eq fun i ↦ ?_]
    · simp [u]
    · simp [tri_b.mul_apply_diag ho (tri y hy), pos_b, pos y hy, pos x hx]
  -- So near `y` the map `Φ` is `Φ y * exp (L (ψ (A x)))`; differentiate.
  have exp_deriv : HasFDerivAt (fun x : Matrix n n ℂ ↦ NormedSpace.exp (L (ψ x))) L (A y) := by
    rw [A_y]
    exact HasFDerivAt.comp 1 (g' := 1) (by simpa [ψ_one] using hasFDerivAt_exp_zero)
      (L.hasFDerivAt.comp 1 ψ_deriv)
  exact ((exp_deriv.comp y A.hasFDerivAt).const_mul (Φ y)).congr_of_eventuallyEq near

/-- The set `openOrbit ε o` of products `g * b` is open in the space of complex matrices. -/
lemma isOpen_openOrbit (ε : n → ℤˣ) (o : n → ℤ) : IsOpen (openOrbit ε o) :=
  isOpen_iff_mem_nhds.2 fun _ hy ↦ openOrbit_mem_nhds ε hy

/-- Let `o` be injective and `y = Φ y * B y` for `y` in the open orbit, with `Φ y` in `U(diag ε)`
and `B y` triangular with positive diagonal. Let `c` map real matrices to `U(diag ε')`, be
differentiable at `y`, and let `x * c y` lie in the orbit. Then the Jacobian of `z ↦ Φ (x * c z)` at
`y` (the absolute value of the determinant of the logarithmic derivative
`logDerivU f y v = (f y)ᴴ * J * f' v` (`J` the sign matrix of the group of `f`, `f'` the derivative
of `f` at `y`) in the real coordinates `skewCoords`) is `|∏ i, b i i ^ (2ρ) i| ^ 2` times that of
`c`, where `b = B (x * c y)` and `2ρ = twoRho o ⊤`. -/
lemma abs_det_logDerivU_unitary_factor (ho : o.Injective) {ε ε' : n → ℤˣ}
    {Φ : Matrix n n ℂ → USign ε} {B : Matrix n n ℂ → Matrix n n ℂ}
    (tri : ∀ y ∈ openOrbit ε o, IsBorelMatrix o (B y))
    (pos : ∀ y ∈ openOrbit ε o, ∀ i : n, 0 < B y i i) (factor : ∀ y ∈ openOrbit ε o, Φ y * B y = y)
    (x : GL n ℂ) {c : Matrix n n ℝ → USign ε'} {y : Matrix n n ℝ} (c_diff : DifferentiableAtU c y)
    (hy : (x : Matrix n n ℂ) * c y ∈ openOrbit ε o) :
    |(skewCoords ∘ₗ logDerivU (fun z : Matrix n n ℝ ↦ Φ (x * c z)) y).det| =
      ‖diagChar (twoRho o ⊤) (B (x * c y))‖ ^ 2 * |(skewCoords ∘ₗ logDerivU c y).det| := by
  -- Write `x * c y = u * b`, `J = signMatrix ε`, `J' = signMatrix ε'` and `dc` for the derivative
  -- of `c`. The derivative of `Φ (x * c z)` is `u * L (u⁻¹ * x * dc * b⁻¹)`, and
  -- `u⁻¹ * x * dc = b * J' * logDerivU c y` with `logDerivU c y` skew-Hermitian.
  set L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := lowerLiePart ε 1 o 2⁻¹
  let u : USign ε := Φ (x * c y)
  let b : Matrix n n ℂ := B (x * c y)
  let dc : Matrix n n ℝ →L[ℝ] Matrix n n ℂ := fderiv ℝ (fun z ↦ (c z : Matrix n n ℂ)) y
  have deriv : HasFDerivAt (fun z : Matrix n n ℝ ↦ (Φ (x * c z) : Matrix n n ℂ))
      (((u : Matrix n n ℂ) • L ∘L .mulLeftRight ℝ _ (u : Matrix n n ℂ)⁻¹ b⁻¹) ∘L
        ((x : Matrix n n ℂ) • dc)) y :=
    (hasFDerivAt_unitary_factor_of_mem_openOrbit ho ε tri pos factor hy).comp y
      (f := fun z ↦ (x : Matrix n n ℂ) * c z) (c_diff.hasFDerivAt.const_mul _)
  have x_eq : (x : Matrix n n ℂ) = u * b * (c y : Matrix n n ℂ)⁻¹ := by simp [u, b, factor _ hy]
  have h_log (v : Matrix n n ℝ) : logDerivU (fun z : Matrix n n ℝ ↦ Φ (x * c z)) y v =
      signMatrix ε * L (b * (signMatrix ε' * logDerivU c y v) * b⁻¹) :=
    calc _ = (u : Matrix n n ℂ)ᴴ * signMatrix ε * u * L ((u : Matrix n n ℂ)⁻¹ * (x * dc v) * b⁻¹) :=
        by simp [logDerivU, deriv.fderiv, u, mul_assoc]
      _ = _ := by simp [show (u : Matrix n n ℂ)ᴴ * _ * _ = _ from mem_unitaryGroupOf_iff.1 u.prop,
          x_eq, dc, logDerivU, inv_coe_eq_mul_conjTranspose_mul (c y),
        ← mul_assoc]
  have h_comp : skewCoords ∘ₗ logDerivU (fun z : Matrix n n ℝ ↦ Φ (x * c z)) y =
      (skewCoords ∘ₗ mulLeft ℝ (signMatrix ε) ∘ₗ L ∘ₗ mulLeftRight ℝ (b, b⁻¹) ∘ₗ
        mulLeft ℝ (signMatrix ε') ∘ₗ skewOfReal) ∘ₗ skewCoords ∘ₗ logDerivU c y :=
    LinearMap.ext fun v ↦ by simp [h_log, conjTranspose_logDerivU c_diff]
  rw [h_comp, det_comp, abs_mul, abs_det_lowerLiePart ho ε (tri _ hy) (pos _ hy) ε']

/-- Change of variables in Cayley's chart along the unitary factor `y ↦ Φ (x * cayleyChart y)`:
for any choice of unitary-Borel factorisation `Φ y * B y = y` on `openOrbit ε o`, there is a
scalar rotation `u ∈ USign ε` bounding the pulled-back integral on `S ∩ D` by the Haar integral
over `USign ε`. -/
private lemma exists_lintegral_cayleyChart_unitary_factor_le (ho : o.Injective) (ε ε' : n → ℤˣ)
    (x : GL n ℂ) {Φ : Matrix n n ℂ → USign ε} {B : Matrix n n ℂ → Matrix n n ℂ}
    (tri : ∀ y ∈ openOrbit ε o, IsBorelMatrix o (B y))
    (pos : ∀ y ∈ openOrbit ε o, ∀ i : n, 0 < B y i i)
    (factor : ∀ y ∈ openOrbit ε o, Φ y * B y = y)
    (Φ_eq : ∀ y ∈ openOrbit ε o, y * (B y)⁻¹ = Φ y)
    (hS : MeasurableSet
      {y : Matrix n n ℝ | (x : Matrix n n ℂ) * cayleyChart (signMatrix ε') y ∈ openOrbit ε o}) :
    let c : Matrix n n ℝ → USign ε' := cayleyChart (signMatrix ε')
    let D : Set (Matrix n n ℝ) := {y | (cayleyDenom (signMatrix ε') y).det ≠ 0}
    let S : Set (Matrix n n ℝ) := {y | (x : Matrix n n ℂ) * c y ∈ openOrbit ε o}
    ∃ u : USign ε, ∀ F : USign ε → ENNReal,
      ∫⁻ y in S ∩ D,
        .ofReal (‖diagChar (twoRho o ⊤) (B (x * c y))‖ ^ 2 *
          cayleyDensity (signMatrix ε') y / volU (Fintype.card n)) * F (u * Φ (x * c y)) ≤
        ∫⁻ g, F g := by
  intro c D S
  -- `c y * (B (x * c y))⁻¹ = x⁻¹ * Φ (x * c y)` is a factorisation for `U(ε')`, which is unique.
  have inj : (S ∩ D).InjOn fun y ↦ Φ (x * c y) := by
    rintro z ⟨hzS, hzD⟩ y ⟨hyS, hyD⟩ (hΦ : Φ (x * c z) = Φ (x * c y))
    have h_eq : c z * (B (x * c z))⁻¹ = c y * (B (x * c y))⁻¹ :=
      x.isUnit.mul_left_cancel (by simp only [← mul_assoc, Φ_eq _ hzS, Φ_eq _ hyS, hΦ])
    have h_pos (i : n) : 0 < (B (x * c y))⁻¹ i i / (B (x * c z))⁻¹ i i := by
      simp [(tri _ hzS).inv_apply_diag ho, (tri _ hyS).inv_apply_diag ho, pos _ hzS, pos _ hyS]
    exact cayleyChart_injOn hzD hyD
      ((tri _ hzS).inv.unitary_eq_of_mul_eq ho ε' (tri _ hyS).inv h_eq h_pos)
  -- The Jacobian is the density of `c` times the modulus character of `B (x * c y)`.
  have jac (y : Matrix n n ℝ) (hy : y ∈ S ∩ D) : DifferentiableAtU (fun z ↦ Φ (x * c z)) y ∧
      |(skewCoords ∘ₗ logDerivU (fun z ↦ Φ (x * c z)) y).det| =
        ‖diagChar (twoRho o ⊤) (B (x * c y))‖ ^ 2 * cayleyDensity (signMatrix ε') y := by
    obtain ⟨hyS, hyD⟩ := hy
    obtain ⟨c_diff : DifferentiableAtU c y, c_jac⟩ := abs_det_logDerivU_cayleyChart hyD
    have Φ_diff : DifferentiableAt ℝ (fun v : Matrix n n ℂ ↦ (Φ v : Matrix n n ℂ)) (x * c y) :=
      (hasFDerivAt_unitary_factor_of_mem_openOrbit ho ε tri pos factor hyS).differentiableAt
    refine ⟨Φ_diff.comp (f := fun z ↦ (x : Matrix n n ℂ) * c z) y (c_diff.const_mul _), ?_⟩
    rw [abs_det_logDerivU_unitary_factor ho tri pos factor x c_diff hyS, c_jac]
  exact (Haar.lintegral_chart_rotate_le (.refl ℝ (Matrix n n ℝ)) (.id volume)
    (hS.inter (by measurability)) inj (fun y hy ↦ (jac y hy).1)
    fun y hy ↦ (jac y hy).2).exists.elim fun t ht ↦ ⟨circleScalar t, ht⟩

/-- Change of variables on flags. Let `o` be injective, `B` its triangular group, `x` invertible and
`f` a real density on flags (it scales under `B` by the modulus character). Then the integral of the
positive part of `f` over `x U(ε') ∩ U(ε) B`, for the Haar measure `volume` of `U(ε')` (in Cayley's
chart `cayleyChart`, the density `cayleyDensity / volU (card n)`, as for every signature) moved by
`x`, is at most that over `U(ε) ∩ x U(ε') B`. -/
lemma lintegral_openOrbit_le (ho : o.Injective) (ε ε' : n → ℤˣ) (x : GL n ℂ) (f : Matrix n n ℂ → ℝ)
    (hf : IsFlagDensity o f) :
    ∫⁻ g : USign ε', (openOrbit ε o).indicator (ENNReal.ofReal ∘ f) (x * g) ≤
      ∫⁻ g : USign ε, {y : Matrix n n ℂ | (x : Matrix n n ℂ)⁻¹ * y ∈ openOrbit ε' o}.indicator
        (ENNReal.ofReal ∘ f) g := by
  -- Factor each `y` of the orbit as `Φ y * B y`, with `B y` triangular with positive diagonal.
  choose! Φ B tri pos factor using fun y : Matrix n n ℂ ↦
    exists_mul_isBorelMatrix_of_mem_openOrbit ho ε (y := y)
  have Φ_eq (y : Matrix n n ℂ) (hy : y ∈ openOrbit ε o) : y * (B y)⁻¹ = Φ y := by
    simpa [(tri y hy).2] using congrArg (· * (B y)⁻¹) (factor y hy).symm
  -- Change variables by `g ↦ Φ (x * g)` from `U(ε')`, in Cayley's chart `c` on `D`, to `U(ε)`.
  let c : Matrix n n ℝ → USign ε' := cayleyChart (signMatrix ε')
  let D : Set (Matrix n n ℝ) := {y | (cayleyDenom (signMatrix ε') y).det ≠ 0}
  let S : Set (Matrix n n ℝ) := {y | (x : Matrix n n ℂ) * c y ∈ openOrbit ε o}
  have h_open : IsOpen {g : USign ε' | (x : Matrix n n ℂ) * g ∈ openOrbit ε o} :=
    (isOpen_openOrbit ε o).preimage (by fun_prop)
  have hS : MeasurableSet S := measurable_cayleyChart h_open.measurableSet
  let w (y : Matrix n n ℝ) : ℝ := cayleyDensity (signMatrix ε') y
  let m (y : Matrix n n ℝ) : ℝ := ‖diagChar (twoRho o ⊤) (B (x * c y))‖ ^ 2
  let vol : ℝ := volU (Fintype.card n)
  -- Change of variables, up to a scalar `u = exp (i t)` that left invariance removes again.
  obtain ⟨u, change⟩ :=
    exists_lintegral_cayleyChart_unitary_factor_le ho ε ε' x tri pos factor Φ_eq hS
  let F (g : USign ε) : ENNReal :=
    {y : Matrix n n ℂ | (x : Matrix n n ℂ)⁻¹ * y ∈ openOrbit ε' o}.indicator (.ofReal ∘ f) g
  have pointwise (y : Matrix n n ℝ) :
      .ofReal (w y / vol) * (openOrbit ε o).indicator (ENNReal.ofReal ∘ f) (x * c y) =
        S.indicator (fun y ↦ .ofReal (m y * w y / vol) * F (Φ (x * c y))) y := by
    -- For `g = c y`: `x⁻¹ Φ (x g) = g (B (x g))⁻¹` lies in `U(ε') B`, and `x g = Φ (x g) B (x g)`.
    by_cases mem : (x : Matrix n n ℂ) * c y ∈ openOrbit ε o
    · have mem_inv : (x : Matrix n n ℂ)⁻¹ * Φ (x * c y) ∈ openOrbit ε' o :=
        ⟨c y, (B (x * c y))⁻¹, (tri _ mem).inv, by simp [← Φ_eq _ mem, mul_assoc]⟩
      have f_eq : f (x * c y) = m y * f (Φ (x * c y)) := by
        simpa only [factor _ mem, smul_eq_mul] using hf (Φ (x * c y)) (B (x * c y)) (tri _ mem)
      have hm : 0 ≤ m y := sq_nonneg _
      simp only [S, F, Set.indicator_of_mem mem, Function.comp_apply,
        Set.indicator_of_mem (s := {y : Matrix n n ℝ | (x : Matrix n n ℂ) * c y ∈ openOrbit ε o})
          mem,
        Set.indicator_of_mem
          (s := {z : Matrix n n ℂ | (x : Matrix n n ℂ)⁻¹ * z ∈ openOrbit ε' o}) mem_inv]
      rw [f_eq, ENNReal.ofReal_mul hm, ← mul_assoc, mul_comm (ENNReal.ofReal (w y / vol)),
        ← ENNReal.ofReal_mul hm, mul_div_assoc]
    · simp [S, mem]
  calc _ = ∫⁻ y in D, .ofReal (w y / vol) * (openOrbit ε o).indicator (.ofReal ∘ f) (x * c y) :=
        lintegral_eq_cayleyChart _
    _ = ∫⁻ y in S ∩ D, .ofReal (m y * w y / vol) * F (Φ (x * c y)) := by
        rw [lintegral_congr pointwise, setLIntegral_indicator hS]
    _ ≤ ∫⁻ g, F (u⁻¹ * g) := by simpa only [inv_mul_cancel_left] using change fun g ↦ F (u⁻¹ * g)
    _ = ∫⁻ g, F g := lintegral_mul_left_eq_self F u⁻¹

/-- By Gram-Schmidt every invertible matrix is a unitary times a triangular matrix. -/
lemma mem_openOrbit_one (o : n → ℤ) (y : GL n ℂ) : (y : Matrix n n ℂ) ∈ openOrbit 1 o := by
  obtain ⟨b, b_tri, b_unit⟩ := exists_orthonormal_mul o ⟨y.inv, y.inv_val⟩
  exact ⟨⟨y * b, by simpa [mem_unitaryGroupOf_iff, star_eq_conjTranspose] using b_unit⟩,
      (b : Matrix n n ℂ)⁻¹,
    IsBorelMatrix.inv ⟨b_tri, GeneralLinearGroup.det_ne_zero b⟩, by simp⟩
end OpenFlagOrbit

/-!
## Integrals of densities over unitary groups

Both directions of the inequality `New.lintegral_openOrbit_le` give an integral formula for complex
valued densities on the flags of `GL n ℂ`.
-/

section UnitaryIntegrals

open Matrix MeasureTheory Complex ComplexOrder Norms.L2Operator LinearMap Finset U

variable {n : Type} [Fintype n] [DecidableEq n] {o : n → ℤ} (ho : o.Injective) (ε : n → ℤˣ)

include ho

/-- Let `o` be injective, `B` its triangular group, `f` a real density on flags and `x`
invertible. Then the integral of the positive part of `g ↦ f (x * g)` over `U(ε)` is that of the
positive part of `f` over `U(n) ∩ x U(ε) B`. -/
lemma lintegral_mul_left_eq_setLIntegral_openOrbit {f : Matrix n n ℂ → ℝ}
    (hf : IsFlagDensity o f) (x : GL n ℂ) :
    ∫⁻ g : USign ε, ENNReal.ofReal (f (x * g)) =
      ∫⁻ k in {k : USign (1 : n → ℤˣ) | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit ε o},
        ENNReal.ofReal (f k) := by
  classical
  have h_meas : MeasurableSet {k : USign (1 : n → ℤˣ) | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit ε o} :=
    ((isOpen_openOrbit ε o).preimage (by fun_prop)).measurableSet
  have h_mem (g : USign ε) : (x : Matrix n n ℂ) * g ∈ openOrbit 1 o := mem_openOrbit_one o (x * g)
  have hf_translate : IsFlagDensity o fun y : Matrix n n ℂ ↦ f (x * y) :=
    fun y b hb ↦ by simpa [mul_assoc] using hf (x * y) b hb
  rw [← lintegral_indicator h_meas]
  apply le_antisymm
  · simpa [h_mem, Set.indicator] using lintegral_openOrbit_le ho 1 ε x f hf
  · simpa [h_mem, Set.indicator, ← mul_assoc] using lintegral_openOrbit_le ho ε 1 x⁻¹ _ hf_translate

variable {F : Matrix n n ℂ → ℂ} (hF_density : IsFlagDensity o F)
  (hF_cont : Continuous fun y : GL n ℂ ↦ F y)
include hF_density hF_cont

/-- Let `o` be injective, `F` a density on flags that is continuous on `GL n ℂ`, and `x`
invertible. Then `g ↦ F (x * g)` is integrable on `U(ε)`. -/
lemma integrable_mul_left_of_isFlagDensity (x : GL n ℂ) :
    Integrable fun g : USign ε ↦ F (x * g) := by
  -- The integral of `‖F (x * g)‖` equals an integral over a part of the compact group `U(n)`.
  have h_norm : IsFlagDensity o fun y : Matrix n n ℂ ↦ ‖F y‖ :=
    fun y b hb ↦ by simp [hF_density y b hb]
  have int_K : Integrable fun k : USign (1 : n → ℤˣ) ↦ F k :=
    DiscreteSeries.integrable_of_compactSpace (hF_cont.comp' continuous_subtypeVal)
  refine ⟨(hF_cont.comp' (f := fun g : USign ε ↦ x * g) (by fun_prop)).aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, ← ofReal_norm, lintegral_mul_left_eq_setLIntegral_openOrbit ho ε h_norm]
    using int_K.restrict.hasFiniteIntegral

/-- Let `o` be injective, `B` its triangular group, `F` a density on flags that is continuous on
`GL n ℂ`, and `x` invertible. Then the integral of `g ↦ F (x * g)` over `U(ε)` is that of `F` over
`U(n) ∩ x U(ε) B`. -/
lemma integral_mul_left_eq_setIntegral_openOrbit (x : GL n ℂ) :
    ∫ g : USign ε, F (x * g) =
      ∫ k in {k : USign (1 : n → ℤˣ) | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit ε o}, F k := by
  have int_K : Integrable fun k : USign (1 : n → ℤˣ) ↦ F k :=
    DiscreteSeries.integrable_of_compactSpace (hF_cont.comp' continuous_subtypeVal)
  have int_G := integrable_mul_left_of_isFlagDensity ho ε hF_density hF_cont x
  -- Test against real linear forms `φ`, and split `φ ∘ F` into its positive and negative parts.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_
  have hφ (ψ : ℂ →L[ℝ] ℝ) : IsFlagDensity o fun y : Matrix n n ℂ ↦ ψ (F y) :=
    fun y b hb ↦ by simp only [hF_density y b hb, map_smul]
  rw [← φ.integral_comp_comm int_G, ← φ.integral_comp_comm int_K.restrict,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (φ.integrable_comp int_G),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (φ.integrable_comp int_K.restrict),
    lintegral_mul_left_eq_setLIntegral_openOrbit ho ε (hφ φ),
    lintegral_mul_left_eq_setLIntegral_openOrbit ho ε (f := fun y ↦ -φ (F y)) (hφ (-φ))]

/-- Let `o` be injective and `F` a density on flags that is continuous on `GL n ℂ`. Then `F` is
integrable on `U(diag ε)`. -/
lemma integrable_haar_of_isFlagDensity : Integrable fun g : USign ε ↦ F g := by
  simpa using integrable_mul_left_of_isFlagDensity ho ε hF_density hF_cont 1

/-- Let `G = U(diag ε)`, let `o` be injective, `B` its triangular group and `F` a density on flags
that is continuous on `GL n ℂ`. Then the integral of `F` over `G` is its integral over the part of
`U(n)` in `openOrbit ε o = G B`. Both groups carry their Haar measure `volume`, which in Cayley's
chart has density `cayleyDensity (signMatrix ε) / volU (card n)`, the same rule for every `ε`. -/
lemma integral_haar_eq_setIntegral_openOrbit :
    ∫ g : USign ε, F g =
      ∫ k in {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε o}, F k := by
  simpa using integral_mul_left_eq_setIntegral_openOrbit ho ε hF_density hF_cont 1

/-- Let `o` be injective and `F` a density on flags that is continuous on `GL n ℂ`. Then `F` is
integrable on `U(diag ε)`, and its integral is the integral over `U(n)` less the integral over the
part of `U(n)` outside `openOrbit ε o`. -/
lemma integral_eq_sub_setIntegral_compl_openOrbit :
    Integrable (fun g : USign ε ↦ F g) ∧
    ∫ g : USign ε, F g = (∫ k : USign (1 : n → ℤˣ), F k) -
      ∫ k in {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε o}ᶜ, F k := by
  have h_meas : MeasurableSet {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε o} :=
    ((isOpen_openOrbit ε o).preimage (by fun_prop)).measurableSet
  refine ⟨integrable_haar_of_isFlagDensity ho ε hF_density hF_cont, ?_⟩
  rw [integral_haar_eq_setIntegral_openOrbit ho ε hF_density hF_cont, eq_sub_iff_add_eq,
    integral_add_compl h_meas (integrable_haar_of_isFlagDensity ho 1 hF_density hF_cont)]

end UnitaryIntegrals

end New
