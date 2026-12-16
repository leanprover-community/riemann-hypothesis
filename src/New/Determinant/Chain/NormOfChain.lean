module

public import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Algebra.Order.Star.Real
public import TauCeti.Analysis.InnerProductSpace.ArrowTriangle.Basic
public import New.Spanning.Multiplicities.EqualMultiplicities
public import New.Determinant.Chain.Moduli
public import New.Determinant.Chain.TriangleLifts
public import New.Determinant.Chain.TriangleNorms
public import New.UpperBound.Objects.RowChain
import Lib.PadicComparison.Descent.TestCategory
import New.Determinant.Chain.ChainNorms
import TauCeti.Analysis.InnerProductSpace.Gram.TwistRatio

/-!
# The volume of ι on the target forms as a product of volumes of theta lifts

The volume of a linear map `u` between finite-dimensional Hilbert spaces is
`det (u* u) = u.normDet ^ 2`. For data `D`, the good forms (`New.Data.goodForms`) are the image of
the idempotent `New.Data.e₀`, and the target forms are the good forms on `Y₀`. `D.goodLift ϑ j` is
the restriction of the lift `D.singleLift ϑ j` to the good forms on `W_j`; its range is the space of
lifts.

* `New.Data.liftDeterminant`, `New.Data.chainDeterminant`: the volumes of the lift on the good forms
  and of `ι` on the target forms.
* `New.Data.exists_inner_chain_eq`: on the target forms the Gram pairing of `ι` is that of the
  product `New.Data.rallisProduct` of the Rallis series times `c_Q ^ m`, up to a factor `c ϑ`
  whose absolute value is a product of ratios of Hecke values, a power of the norm of the modulus
  of `ϑ` and a constant.
* `New.Data.exists_div_chainDeterminant_one_eq`: the resulting formula for
  `chainDeterminant ϑ / chainDeterminant 1`;
  `New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq` joins it with the
  positivity of the volumes.
* `New.Data.range_goodLift_le`: the space of lifts is spanned by lifts of good eigenforms.

Notions from other files:
* `New.Data.MFoldTwist`: a twist `ϑ` whose first `m` powers are twists.
* `New.Data.principalForms`: the forms of the fixed parameter on a space that are fixed by the
  principal level at the chosen places.
* `New.Data.singleLift`: the lift from principal forms on `W_j` to algebraic forms on `V_j`.
* `New.DescentPair.twistFactor`: the constant `c_Q` in the norm of one lift.
* `New.Data.lowerChainAtLevel`: the map `ι` from forms of principal level on `Y₀` to algebraic forms
  on `Y_m` of the last level of the twist.
* `New.Data.HasAbsUpToNormPower`: `D.HasAbsUpToNormPower c f` says that `‖c ϑ‖²` is `(f ϑ)²` times a
  constant, possibly zero, and a fixed integral power of the norm of the modulus of `ϑ`.
* `New.Data.quotientRatio`: `D.quotientRatio i j ϑ` is the product of the ratios of Hecke values of
  `D.untwistedLiftChar j / D.untwistedLiftChar i` at the twist `ϑ ^ (j - i)`.

## Relation to the literature

See `New.Determinant.Chain.ChainNorms` for related work.
-/

@[expose] public section

noncomputable section

namespace New.Data

open TauCeti.ArrowTriangle

open Finset LinearMap Module

section

variable {P : Parameters} (D : Data P)

/-- The volume `liftDeterminant ϑ j` = det(u* u) = `u.normDet ^ 2` of the lift u = `singleLift` at
`j` for the twist ϑ^j, restricted to the good forms on U(W_j) (`New.Data.goodLift`). -/
def liftDeterminant (ϑ : D.MFoldTwist) (j : ℕ) : ℂ := ((D.goodLift (ϑ.pow j) j).normDet : ℂ) ^ 2

/-- For `1 ≤ j ≤ m` and every tame character `ϑ`, the volume `det(u* u) = u.normDet ^ 2` is
positive, where `u` is the lift from `W_j` for `ϑ`, restricted to the good forms: the lift is
injective. -/
theorem normDet_goodLift_sq_pos (ϑ : D.TameChar) (j : D.LiftIndex) :
    0 < (D.goodLift ϑ j).normDet ^ 2 := by
  rw [sq_pos_iff, Ne, normDet_eq_zero_iff_ker_ne_bot, not_not, ker_eq_bot]
  exact (D.singleLift_injective ϑ).comp (Submodule.injective_subtype _)

open scoped ComplexOrder in
/-- For `1 ≤ j ≤ m` the volume of the lift from `W_j` for the twist `ϑ ^ j`, restricted to the good
forms, is a positive real number. -/
theorem liftDeterminant_pos (ϑ : D.MFoldTwist) (j : D.LiftIndex) : 0 < D.liftDeterminant ϑ j := by
  rw [liftDeterminant]
  exact_mod_cast D.normDet_goodLift_sq_pos (ϑ.pow j) j

/-- The map ι_ϑ (`New.Data.lowerChainAtLevel`) restricted to the target forms, that is to the good
forms on Y₀. It takes values in the algebraic forms on Y_m whose weight has `columnsY` columns of
each height and last entry `lastEntry m`, and whose level is given by `lastResidueLevel` (trivial at
the chosen places, block upper triangular at the places of the twist) with the character
`lastLevelChar` made of the tame characters of the lifts on the diagonal blocks. -/
abbrev Θ (ϑ : D.MFoldTwist) :
    D.targetForms →ₗ[ℂ] (D.levelPlaces ϑ.toTameChar).LevelForm (lastResidueLevel ϑ.toTameChar)
      (lastLevelChar ϑ.toTameChar) D.columnsY (D.lastEntry D.m) :=
        D.lowerChainAtLevel ϑ ∘ₗ D.targetForms.subtype

/-- The volume `chainDeterminant ϑ` = det(u*u) of u = ι_ϑ (`New.Data.lowerChainAtLevel`), the map
from forms of principal level on Y₀ to forms on Y_m, restricted to the target forms (the good forms
on Y₀). -/
def chainDeterminant (ϑ : D.MFoldTwist) : ℂ := ((D.Θ ϑ).normDet : ℂ) ^ 2

open scoped ComplexOrder in
/-- For every m-fold twist `ϑ : D.MFoldTwist`, `D.chainDeterminant ϑ` is a positive real number.
This is the volume det(u* u) of the map u = ι_ϑ from forms on Y₀ to forms on Y_m, restricted to the
target forms. So this map is injective. -/
theorem chainDeterminant_pos (ϑ : D.MFoldTwist) : 0 < D.chainDeterminant ϑ := by
  rw [chainDeterminant, ← Complex.ofReal_pow, Complex.zero_lt_real, sq_pos_iff, Ne,
    normDet_eq_zero_iff_ker_ne_bot, not_not, ker_eq_bot]
  exact (D.lowerChainAtLevel_injective ϑ).comp D.targetForms.injective_subtype

/-- The product, in the order `j = 1, …, m`, of the operators `rallisOnGood` on the target forms for
the twists `ϑ ^ j` and the indices `j`. The `j`-th one is the series of Rallis' formula for the
`j`-th lift at `ϑ ^ j`, which acts as a spherical Hecke operator. -/
def rallisProduct (ϑ : D.MFoldTwist) : End ℂ D.targetForms :=
  ((List.range D.m).map fun i : ℕ ↦ D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)).prod

/-- The `i`-th Rallis operator on `D.targetForms` for the twist `ϑ ^ (i + 1)`, divided by the number
of matrices modulo `D.twistModulus ϑ 1` indexed by `D.Y 1 × D.RowIndex`. -/
private def scaledRallisFactor (ϑ : D.MFoldTwist) (i : ℕ) : End ℂ D.targetForms :=
  (D.matrixCount ϑ : ℂ)⁻¹ • D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)

/-- By Rallis' formula, the Gram form of the first lift in place `i < D.m` of the triangle, times
`triangleGLCard false ϑ 0`, is a constant `C i` times the Gram form of
`D.scaledRallisFactor ϑ i`. -/
private lemma exists_inner_triangleFirstLift_eq :
    ∃ C : ℕ → ℂ, ∀ (i : ℕ), i < D.m → ∀ (ϑ : D.MFoldTwist)
      (x : D.principalForms (D.spaceY 0)) (y : D.targetForms),
      triangleGLCard false ϑ 0 *
          inner ℂ (D.triangleLift false ϑ i 0 (D.triangleNegEquiv false i x.val))
            (D.triangleLift false ϑ i 0 (D.triangleNegEquiv false i y.val.val)) =
        C i * inner ℂ x (D.scaledRallisFactor ϑ i y).val := by
  choose! C _ hC_sum using D.exists_hasSum_inner_triangleFirstLift false
  refine ⟨C, fun i hi ϑ x y ↦ ?_⟩
  have h_series := D.hasSum_inner_rallisOperator (ϑ.pow (i + 1)) (i + 1) (D.spaceY 0) x y.val
  rw [(hC_sum i hi ϑ y.val x.val).unique
      ((h_series.div_const _).mul_left (C i)),
    div_eq_inv_mul, ← inner_smul_right]
  rfl

/-- The product of `D.scaledRallisFactor ϑ i` over `0 ≤ i < D.m` is `D.rallisProduct ϑ` scaled by
the `(-m)`-th power of the matrix count modulo `D.twistModulus ϑ 1`. -/
private lemma prod_scaledRallisFactor_eq (ϑ : D.MFoldTwist) :
    ((List.range' 0 D.m).map (D.scaledRallisFactor ϑ)).prod =
      (D.matrixCount ϑ : ℂ)⁻¹ ^ D.m • D.rallisProduct ϑ := by
  unfold scaledRallisFactor
  simpa [rallisProduct, Function.comp_def, ← List.range_eq_range'] using
    (List.smul_prod ((List.range D.m).map fun i ↦
      D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1))
      (D.matrixCount ϑ : ℂ)⁻¹).symm

/-- The squared norm of the weighted chain of lifts. The triangle of lifts is a triangular array of
spaces of forms, with theta lifts `triangleLift` from position `(i, n)` to position `(i, n + 1)`;
the flag `false` picks one of the two triangles, the one whose characters are twisted by powers of
`ϑ`. The chain of its first `m` lifts from `Y₀`, each times its weight `triangleGLCard`
(`TauCeti.ArrowTriangle.weightedChain`), is taken on the target forms. Its Gram form is `κ ϑ`
times a ratio of group orders, divided by the `m`-th power of the number of matrices modulo
`D.twistModulus ϑ 1` indexed by `D.Y 1 × D.RowIndex`, times the form of `New.Data.rallisProduct`.
Here `triangleGLCard false ϑ n` is the order of the general linear group in the `n`-th place of the
triangle over the residue ring of its modulus, and `D.twistModulus ϑ 1` is the product of the chosen
places and the places of the twist. The statement `HasAbsUpToNormPower κ f` says
`‖κ ϑ‖² = C (normQ ϑ)^k (f ϑ)²` with `C` and `k` independent of `ϑ`; here `f` is the product over
`1 ≤ i < j ≤ m` of `quotientRatio i j`, the ratios of Hecke values of the quotient of the `j`-th and
`i`-th lift characters at `ϑ ^ (j - i)`. -/
lemma exists_inner_weightedChain_eq :
    ∃ κ : D.MFoldTwist → ℂ,
      D.HasAbsUpToNormPower κ (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j) ∧
      ∀ (ϑ : D.MFoldTwist) (x y : D.targetForms),
        let u := weightedChain (fun ϑ n ↦ (D.triangleGLCard false ϑ n : ℝ))
          (D.triangleLift false) ϑ 0 D.m
        inner ℂ (u x.val.val) (u y.val.val) =
          κ ϑ * (triangleGLCard false ϑ 0 * triangleGLCard false ϑ 1 ^ D.m /
            triangleGLCard false ϑ D.m) /
            D.matrixCount ϑ ^ D.m * inner ℂ x (D.rallisProduct ϑ y) := by
  -- The triangle multiplies the Gram forms of the first lifts from
  -- `exists_inner_triangleFirstLift_eq`.
  obtain ⟨C, h_first⟩ := D.exists_inner_triangleFirstLift_eq
  obtain ⟨d, h_triangle, h_moduli⟩ := D.exists_isTriangle false
  obtain ⟨κ, hκ, h_inner⟩ := h_triangle.exists_inner_weightedChain_eq
    (s := fun y : D.targetForms ↦ y.val) (h_moduli rfl)
    D.scaledRallisFactor (fun i ↦ HasAbsUpToNormPower.const (C i))
    (by simpa only [RCLike.ofReal_natCast] using! h_first) D.m 0 (zero_add D.m)
  refine ⟨κ, hκ, fun ϑ x y ↦ ?_⟩
  rw [div_eq_mul_inv _ ((D.matrixCount ϑ : ℂ) ^ D.m), mul_assoc _ ((D.matrixCount ϑ : ℂ) ^ D.m)⁻¹,
    ← inv_pow, ← inner_smul_right, ← LinearMap.smul_apply, ← D.prod_scaledRallisFactor_eq ϑ]
  simpa using! h_inner ϑ x.val y

/-- The Gram form of the chain. For an `m`-fold twist `ϑ` let `Θ = D.Θ ϑ` be the chain of lifts from
forms on `Y₀` to forms on `Y_m`, restricted to the target forms. There are numbers `c ϑ`, a real `C`
(possibly `0`) and an integer `k` such that for all `ϑ`
* `‖c ϑ‖ ^ 2 = C (Nm Q) ^ k (∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ) ^ 2` (`HasAbsUpToNormPower`),
* `⟪Θ x, Θ y⟫ = c ϑ * c_Q ^ m * ⟪x, R y⟫` for all target forms `x` and `y`.

Here `Q` is the set of places of `ϑ` and `Nm Q = ϑ.normQ` the product of their norms `q_w`. The
operator `R = D.rallisProduct ϑ` is the product over `1 ≤ j ≤ m` of the series of Rallis' formula
for the `j`-th lift at `ϑ ^ j`. The number `c_Q = (D.descentPair ϑ 1).twistFactor` is
`(Nm Q) ^ (r t) ∏_{w ∈ Q} ∏_{t < i ≤ t + r} (1 - q_w ^ (-i))`, and `quotientRatio i j ϑ` is the
product of the ratios of Hecke values of the quotient of the `j`-th and `i`-th lift characters at
`ϑ ^ (j - i)`. -/
theorem exists_inner_chain_eq :
    ∃ c : D.MFoldTwist → ℂ,
      D.HasAbsUpToNormPower c (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j) ∧
      ∀ (ϑ : D.MFoldTwist) (x y : D.targetForms), inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) =
        c ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m * inner ℂ x (D.rallisProduct ϑ y) := by
  obtain ⟨κ, hκ, h_weighted⟩ := D.exists_inner_weightedChain_eq
  -- The index of the last level is `γ * N ^ l * gramFactor ^ m * N_m / (N_0 * N_1 ^ m)`, with `N`
  -- the norm of the modulus and `N_n` the orders `triangleGLCard`.
  obtain ⟨γ, l, h_index⟩ := D.exists_stdLevelIndex_lastLevel_eq
  simp only [Fintype.card_eq_nat_card] at h_index
  -- The constant is `κ * indexFactor`; as `indexFactor` is a fixed number times a power of the norm
  -- of the modulus, `HasAbsUpToNormPower indexFactor 1` holds.
  let indexConst : ℂ :=
    Fintype.card (WeylIndex (D.Y D.m) D.columnsY) * γ * (D.descentPair .one 1).chosenFactor ^ D.m
  let indexFactor (ϑ : D.MFoldTwist) : ℂ :=
    indexConst * Nat.card (D.twistModulus ϑ 0).ResidueRing ^ l
  have h_index_factor : D.HasAbsUpToNormPower indexFactor 1 :=
    .of_norm_sq_eq_mul_card_zpow 0 (‖indexConst‖ ^ 2) (l * 2) fun ϑ ↦ by
      simp [indexFactor, mul_pow, zpow_mul]
  refine ⟨κ * indexFactor, by simpa using hκ.mul h_index_factor, fun ϑ x y ↦ ?_⟩
  let matrixCard : ℂ := D.matrixCount ϑ
  -- On the target the inner product is the index times a dimension times the Petersson product.
  have h_chain : inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) =
      stdLevelIndex (lastLevel ϑ.toTameChar) * Fintype.card (WeylIndex (D.Y D.m) D.columnsY) *
        (κ ϑ * (triangleGLCard false ϑ 0 * triangleGLCard false ϑ 1 ^ D.m /
          triangleGLCard false ϑ D.m) / matrixCard ^ D.m * inner ℂ x (D.rallisProduct ϑ y)) := by
    rw [← h_weighted ϑ x y]
    exact D.inner_lowerChainAtLevel ϑ x.val y.val
  -- The chosen places and the ranks do not depend on `ϑ`.
  have h_factor : (D.descentPair ϑ 1).gramFactor / matrixCard =
      (D.descentPair .one 1).chosenFactor * (D.descentPair ϑ 1).twistFactor :=
    (D.descentPair ϑ 1).gramFactor_div_card
  -- The orders `triangleGLCard` cancel.
  rw [h_chain, h_index, (div_eq_iff (NeZero.out : matrixCard ≠ 0)).1 h_factor]
  simp [indexFactor, matrixCard, mul_pow, field]

/-- Let `ij = (i, j)` be a pair with `1 ≤ i < j ≤ m` and `χ_j = D.untwistedLiftChar j` the character
of the `j`-th lift without twist. Then `quotientRatio i j`, the product of the ratios of Hecke
values of `χ_j / χ_i`, is a ramified ratio: for some fixed `1 ≤ n ≤ m` and some ramified pair (a
character ramified at the chosen places and an integer `z`, the ratios taken at `1, …, z`), its
value at a twist `ϑ` is the product of the ratios of Hecke values of that pair at `ϑ ^ n`. -/
lemma isRamifiedRatio_of_mem_sigma {ij : Σ _ : ℕ, ℕ}
    (hij : ij ∈ (Ioc 0 D.m).sigma fun i : ℕ ↦ Ioc i D.m) :
    D.IsRamifiedRatio (D.quotientRatio ij.1 ij.2) := by
  obtain ⟨h_lt, h_le⟩ : ij.1 < ij.2 ∧ ij.2 ≤ D.m := mem_Ioc.1 (mem_sigma.1 hij).2
  exact isRamifiedRatio_quotientRatio h_lt h_le

/-- There are at most `m²` pairs `1 ≤ i < j ≤ m`. -/
lemma card_sigma_Ioc_le (m : ℕ) : #((Ioc 0 m).sigma fun i : ℕ ↦ Ioc i m) ≤ m * m := by
  simpa using sum_le_card_nsmul (Ioc 0 m) (fun i ↦ #(Ioc i m)) m (by simp)

/-- At the trivial twist the product of the ratios `quotientRatio i j` over `1 ≤ i < j ≤ m` is
`1`. -/
lemma prod_quotientRatio_one :
    ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j 1 = 1 := by
  rw [prod_sigma']
  exact prod_eq_one fun x hx ↦ (D.isRamifiedRatio_of_mem_sigma hx).apply_one

/-- At every m-fold twist `ϑ : D.MFoldTwist`, the product of the ratios `D.quotientRatio i j ϑ` over
`1 ≤ i < j ≤ m` is nonnegative. -/
lemma prod_quotientRatio_nonneg (ϑ : D.MFoldTwist) :
    0 ≤ ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ := by
  rw [prod_sigma']
  exact prod_nonneg fun x hx ↦ (D.isRamifiedRatio_of_mem_sigma hx).nonneg ϑ

/-- There is an integer `e` such that, for every twist `ϑ` whose first `m` powers are twists, the
ratio `chainDeterminant ϑ / chainDeterminant 1` is `(normQ ϑ ^ (e / 2) * ∏_{1 ≤ i < j ≤ m}
quotientRatio i j ϑ) ^ targetDim` times the product over `1 ≤ j ≤ m` of the ratios
`liftDeterminant ϑ j / liftDeterminant 1 j`. -/
theorem exists_div_chainDeterminant_one_eq :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      D.chainDeterminant ϑ / D.chainDeterminant 1 =
        (((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ) ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j / D.liftDeterminant 1 j := by
  -- Compare the factored Gram pairing of the chain with those of the single lifts: the shared
  -- modulus factor `c_Q`, Rallis determinants, and twist-independent scales cancel in the ratio.
  obtain ⟨c, h_modulus, h_chain⟩ := D.exists_inner_chain_eq
  choose A hA h_single using fun j : Fin D.m ↦
    D.exists_adjoint_singleLift_comp_eq ⟨j + 1, by simp⟩
  let N (ϑ : D.MFoldTwist) : ℕ+ :=
    ⟨ϑ.normQ, by simp [Nat.pos_iff_ne_zero, IsDedekindDomain.HeightOneSpectrum.ne_bot]⟩
  have h_rallis (ϑ : D.MFoldTwist) :
      ((List.finRange D.m).map fun j : Fin D.m ↦
        D.rallisOnGood (D.spaceY 0) (ϑ.pow (j + 1)) (j + 1)).prod = D.rallisProduct ϑ :=
    congrArg List.prod (List.ext_getElem (by simp) (by simp))
  -- Each power `ϑ ^ (j + 1)` has the same modulus `Q` as `ϑ`, hence the same `twistFactor`.
  have h_lift (ϑ : D.MFoldTwist) (j : Fin D.m) (x y : D.goodForms (D.spaceW (j + 1))) :
      inner ℂ (D.goodLift (ϑ.pow (j + 1)) (j + 1) x)
        (D.goodLift (ϑ.pow (j + 1)) (j + 1) y) =
        (A j * (D.descentPair ϑ 1).twistFactor) *
          inner ℂ x (D.rallisOnGood (D.spaceW (j + 1)) (ϑ.pow (j + 1)) (j + 1) y) := by
    let u := D.singleLift (ϑ.pow (j + 1)) (j + 1)
    calc inner ℂ (D.goodLift (ϑ.pow (j + 1)) (j + 1) x)
            (D.goodLift (ϑ.pow (j + 1)) (j + 1) y)
        = inner ℂ x.val ((u.adjoint ∘ₗ u) y.val) :=
          (adjoint_inner_right u x.val (u y.val)).symm
      _ = (A j * (D.descentPair ϑ 1).twistFactor) *
            inner ℂ x (D.rallisOnGood (D.spaceW (j + 1)) (ϑ.pow (j + 1)) (j + 1) y) := by
          rw [h_single j (ϑ.pow (j + 1)), LinearMap.smul_apply, inner_smul_right]
          rfl
  obtain ⟨e, h_ratio⟩ := TauCeti.exists_normDet_sq_div_eq_pow_mul_prod_of_hasNormUpToPower
    (N := N) (R := ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j) (i₀ := (1 : D.MFoldTwist))
    D.Θ (fun ϑ (j : Fin D.m) ↦ D.goodLift (ϑ.pow (j + 1)) (j + 1))
    (fun j ↦ (D.targetDim_eq_finrank_goodForms_spaceW ⟨j + 1, by simp⟩).symm)
    (fun ϑ j ↦ congrArg norm
      (D.det_rallisOnGood_eq (D.spaceW (j + 1)) (D.spaceY 0) (ϑ.pow (j + 1)) (j + 1)))
    (fun ϑ x y ↦ by rw [h_rallis ϑ, h_chain ϑ x y])
    h_lift hA ((D.lowerChainAtLevel_injective 1).comp D.targetForms.injective_subtype)
    (TauCeti.hasNormUpToPower_iff.2 h_modulus)
    (Subtype.ext (by
      change (1 : D.MFoldTwist).normQ = 1
      simp [toAutChar_one_and_toTwist_one_and_Q_one]))
    (by simp only [Finset.prod_apply, D.prod_quotientRatio_one, abs_one])
  refine ⟨e, fun ϑ ↦ ?_⟩
  have h_reindex :
      ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j / D.liftDeterminant 1 j =
        ∏ j : Fin D.m, D.liftDeterminant ϑ (j + 1) / D.liftDeterminant 1 (j + 1) := by
    rw [← prod_range fun i ↦ D.liftDeterminant ϑ (i + 1) / D.liftDeterminant 1 (i + 1),
      range_eq_Ico, prod_Ico_add' (fun x ↦ D.liftDeterminant ϑ x / D.liftDeterminant 1 x),
      zero_add, Ico_add_one_right_eq_Icc]
  have h_real := h_ratio ϑ
  simp only [Finset.prod_apply, abs_of_nonneg (D.prod_quotientRatio_nonneg ϑ)] at h_real
  rw [h_reindex, chainDeterminant, chainDeterminant]
  simp only [liftDeterminant, ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_prod,
    ← Complex.ofReal_mul]
  exact congrArg ((↑) : ℝ → ℂ) h_real

open scoped ComplexOrder in
/-- **Factorization of the determinant.** For the data `D`, let `ϑ` be an `m`-fold twist
(`MFoldTwist`): a twist whose tame part has `ψ_wⁿ` nontrivial for all `w` in `Q` and `1 ≤ n ≤ m`.
Let `Θ = D.Θ ϑ` be the chain of lifts restricted to the target forms, and `u = goodLift` the lift at
`1 ≤ j ≤ m` for `ϑ ^ j`, restricted to the good forms on W_j. Then the volumes
`chainDeterminant ϑ` = det(Θ* Θ) and `liftDeterminant ϑ j` = det(u* u), with * the adjoint, are
positive. The ratio `chainDeterminant ϑ / chainDeterminant 1` is `(normQ ϑ ^ (e / 2) * ∏_{i < j}
quotientRatio i j ϑ) ^ targetDim` times the product of the ratios
`liftDeterminant ϑ j / liftDeterminant 1 j`, with an integer `e` independent of `ϑ`. -/
theorem exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      0 < D.chainDeterminant ϑ ∧
      (∀ j : D.LiftIndex, 0 < D.liftDeterminant ϑ j) ∧
      D.chainDeterminant ϑ / D.chainDeterminant 1 =
        (((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ) ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j / D.liftDeterminant 1 j := by
  obtain ⟨e, h_factor⟩ := D.exists_div_chainDeterminant_one_eq
  exact ⟨e, fun ϑ ↦ ⟨D.chainDeterminant_pos ϑ, D.liftDeterminant_pos ϑ, h_factor ϑ⟩⟩

/-- Let `θ` be a family of twists indexed by the isomorphisms `ι : ℂ ≃ ℚ̄_l` for primes `l`, with
small ratios: `normQ (θ ι)`, the product of the norms of the places of the twist, is prime to `l`,
and for every ramified pair the inverse ratios of L-values at the powers `(θ ι) ^ (±j)`,
`1 ≤ j ≤ m`, have height at most `D.x₁`, the second cut-off of the data. Then the inverses of `normQ
^ (e / 2) * ∏_{1 ≤ i < j ≤ m} quotientRatio i j` at the `θ ι` form a family of height at most
`m² * D.t * D.x₁`. -/
lemma HasSmallRatios.heightLe_inv_rpow_mul_prod_quotientRatio {D : Data P}
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ) (e : ℤ) :
    HeightLe (fun ι : PrimePadicIso ↦
      ((((θ ι).normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j (θ ι) : ℝ) : ℂ)⁻¹)
      (D.m * D.m * (D.t * D.x₁)) := by
  have h_height := hθ.heightLe_inv_rpow_mul_prod e
    (s := (Ioc 0 D.m).sigma fun i : ℕ ↦ Ioc i D.m) fun x hx ↦ D.isRamifiedRatio_of_mem_sigma hx
  simp only [prod_sigma']
  -- There are at most `m²` pairs, and a height bound may be increased.
  refine h_height.mono ?_ fun ι ↦ le_rfl
  grw [card_sigma_Ioc_le, Nat.cast_mul]

open scoped Classical in
/-- Let `f` be a representation of the group algebra of `D.chosenGL`, the product of the finite
general linear groups at the chosen places, on a `ℂ`-module `U`. Let `c` be a good tuple family:
one of the finitely many admissible labellings of the chosen places by polynomials over their
residue fields. Then the range of the idempotent `tupleIdem D.RowIndex c` under `f` lies in the
range of `New.Data.e₀`, the sum of these idempotents over all good tuple families. -/
lemma range_tupleIdem_le {U : Type*} [AddCommMonoid U] [Module ℂ U]
    {f : MonoidAlgebra ℂ D.chosenGL →ₐ[ℂ] End ℂ U}
    {c : (x : Σ i : Fin 2, D.ChosenPlace i) → Polynomial (ResField (D.chosenPlace x))}
    (hc : c ∈ D.goodTupleFamilies) :
    (f (tupleIdem D.RowIndex c)).range ≤ (f D.e₀).range := by
  -- the idempotent of `c` is its product with the central idempotent `e₀`
  have h_mul : D.e₀ * tupleIdem D.RowIndex c = tupleIdem D.RowIndex c := by
    rw [← (D.isCentralProj_e₀.2 : IsClassFunction D.e₀.coeff).commute]
    exact tupleIdem_orthogonal.mul_sum_of_mem hc
  rw [← h_mul, map_mul]
  exact range_comp_le_range _ _

open scoped Classical in
/-- Let `ϑ` be a tame character and `1 ≤ j ≤ m`. The range of `D.goodLift ϑ j`, the lift
`singleLift` restricted to the good forms on `W_j = D.spaceW j`, is spanned by the lifts of good
eigenforms whose lifts lie in the range of the idempotent of a good tuple family. A good tuple
family `c` is one of the finitely many admissible labellings of the chosen places by polynomials
over their residue fields. `tupleIdem D.RowIndex c` is the tensor product of the idempotents
labelled by these polynomials in the group algebra of the finite groups at the chosen places, which
acts on forms by `groupAlgAction`. A good form is a form of principal level at the chosen places
that lies in the image of `e₀`, the sum of these idempotents over all good tuple families.
Precisely, let a subspace `N` of the forms `FormV` on the larger space of the pair
`D.descentPair ϑ j` contain the lift `singleLift ϑ j y` for every good form `y` in `eigenPart p`
whose lift lies in the range of some `tupleIdem D.RowIndex c`. Here `eigenPart p` is the joint
eigenspace of the Hecke operators for a system `p`. Then `N` contains the range of
`goodLift ϑ j`. -/
lemma range_goodLift_le {ϑ : D.TameChar} {j : D.LiftIndex}
    {N : Submodule ℂ (D.descentPair ϑ j).FormV}
    (h_eigen : ∀ p : FinPlace D.E × ℕ → ℂ,
      ∀ y ∈ D.goodForms (D.spaceW j) ⊓ D.eigenPart (D.spaceW j) p, ∀ c ∈ D.goodTupleFamilies,
      D.singleLift ϑ j y ∈ (DescentPair.groupAlgAction (D.descentPair ϑ j)
        (tupleIdem D.RowIndex c)).range →
      D.singleLift ϑ j y ∈ N) :
    (D.goodLift ϑ j).range ≤ N := by
  -- Good forms are the values of `e₀`, and Hecke eigenforms span; so it suffices to lift `e₀ y`
  -- with `y` an eigenform. Split `e₀` into the idempotents of the good tuples `c`: each piece of
  -- `y` is a good eigenform, and its lift lies in the range of the same idempotent
  -- (`singleLift_asAlgebraHom`).
  rw [goodLift, range_comp, Submodule.range_subtype, goodForms, ← range_comp,
    range_le_iff_comap, eq_top_iff, ← D.iSup_eigenPart_eq_top]
  refine iSup_le fun p y hy ↦ ?_
  change D.singleLift ϑ j ((D.principalRep (D.spaceW j)).asAlgebraHom D.e₀ y) ∈ N
  simp only [e₀, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine sum_mem fun c hc ↦ ?_
  -- The piece of `y` at `c` is a good eigenform.
  refine h_eigen p _ ⟨D.range_tupleIdem_le hc ⟨y, rfl⟩, principalRep_mem_eigenPart _ _ hy _⟩ c hc ?_
  exact ⟨D.singleLift ϑ j y, (D.singleLift_asAlgebraHom y).symm⟩

end

end New.Data

end
