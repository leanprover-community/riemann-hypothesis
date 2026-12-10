module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.CastCard
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.PicardGroup
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.UniformSpace.Uniformizable
import TauCeti.Analysis.Fourier.Torus.FiniteCharacter
public import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
public import Lib.GLn.SchurModule.SchurMatrix
public import Lib.General.Groups.BesselGroups
import Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction
import Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Lib.DiscreteSeries.Haar.TotalMass
import Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
import Lib.GLn.SchurModule.SchurOrthogonality
import Lib.GLn.SchurModule.WeylKernel
import Lib.General.LinearAlgebra.Eigenvalues

/-!
# Laurent polynomials on the torus and Weyl's character and dimension formulas

Let `ε : n → ℤˣ` be a family of signs and `K = New.maxCompactU ε` the group of unitary matrices in
the unitary group of `New.signMatrix ε`. Its Weyl group consists of the permutations `w` with
`ε ∘ w = ε`. Laurent polynomials are the elements of `ℂ[n → ℤ]`; they are evaluated on the diagonal
torus by `New.Orbital.torusEval`.

## Main definitions and results

* `New.HCParam.rootProd l r`: the product `∏ (x_a - x_b)` over the pairs with `r (ε a) (ε b)` and
  `l b < l a`, where `r` is `Eq` for the compact roots and `Ne` for the noncompact roots.
  `New.Orbital.rootProd_mem_leadingMonomials` finds its top monomial, whose exponent
  `New.HCParam.lowerCount l r a` counts such `b`.
* `New.Orbital.alternant`, `New.Orbital.IsWeylAntisymm`: the alternants `∑ sgn(w) x ^ (μ ∘ w)` over
  the Weyl group, and functions of the exponent that are antisymmetric.
* `New.HCParam.kTypeChar`: the average over conjugation of the matrix coefficient
  `New.weightMinors ν` (a product of principal minors), divided by `New.HCParam.kTypeNormSq ν`.
* `New.Orbital.weyl_character_kTypeChar`, `New.Orbital.weyl_denominator`: Weyl's character and
  denominator formulas for `K`. The first joins
  `New.Orbital.exists_kTypeChar_diagTorusK_eq_torusEval` (the character is a Laurent polynomial) and
  `New.Orbital.torusEval_rootProd_mul_kTypeChar_eq_alternant` (the formula).
* `New.weyl_dimension_formula`: Weyl's dimension formula for `U(n)`.
* `New.Variety.trace_weylRep`: Weyl's character formula at a tuple `g` of invertible matrices with
  distinct eigenvalues, reduced to the diagonal case `New.weyl_character` by conjugation.

Notions from other files:
* `New.HCParam ε`: integer vectors `n → ℤ`, used as weights and as doubled parameters `l = 2λ`.
* `New.HCParam.lowestKType`: the integer vector `Λ = λ + ρ - 2ρ_c` for a parameter `l = 2λ`, the
  highest weight of the lowest `K`-type. With all signs `1` one has `ρ_c = ρ`.
* `New.weylRep κ e`: the representation of `∏_τ GL(n_τ)` sending `g` to `∏_τ det(g_τ) ^ e_τ` times
  the Schur matrix `New.schur κ g`.

## Relation to the literature

Known result: Weyl character formula for U(n) and products of unitary groups. Here the formula for
`K` is deduced from the one for Schur modules at diagonal matrices (`New.weyl_character`): by
Schur's lemma, normalised means over conjugation of products of principal minors are traces of
twisted Schur modules. The dimension formula is obtained by a limit at 1, and the formula for
`∏_τ GL_a(ℂ)` at elements with distinct eigenvalues by diagonalisation. Source: H. Weyl, The
Classical Groups (1939), ch. VII; Fulton and Harris, Representation Theory (1991), Lectures 24-25.

See also `Lib.DiscreteSeries.Character.FormalDegree`.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace New.Orbital

/-!
## Laurent polynomials on the torus, Weyl denominators and alternants

`New.IsKDominant ε (-l) ν` says `ν j ≤ ν i` if `ε i = ε j` and `l j < l i`. `δ` is
`New.HCParam.lowerCount l Eq`, the top exponent of the product over the compact roots.
-/

section LaurentAlternants

open Int AddMonoidAlgebra UnitAddTorus AddCircle Equiv Function HCParam

variable {n : Type} [Fintype n] [DecidableEq n]

/-- For a tuple `x` of unit complex numbers, the algebra homomorphism from Laurent polynomials to
`ℂ` sending the monomial of exponent `γ` to `∏ x_a ^ γ_a`. -/
def torusEval (x : n → Circle) : ℂ[n → ℤ] →ₐ[ℂ] ℂ :=
  lift ℂ ℂ (n → ℤ)
    { toFun (γ : Multiplicative (n → ℤ)) := ∏ a : n, (x a : ℂ) ^ γ.toAdd a
      map_one' := by simp
      map_mul' := by simp [zpow_add₀, prod_mul_distrib] }

omit [DecidableEq n] in
/-- The value of a Laurent polynomial `P` at `x` is the sum over the exponents `γ` of the
coefficient at `γ` times the monomial `∏ x_a ^ γ_a`. -/
lemma torusEval_eq_sum (x : n → Circle) (P : ℂ[n → ℤ]) :
    torusEval x P = P.coeff.sum fun (γ : n → ℤ) (c : ℂ) ↦ c * ∏ a : n, (x a : ℂ) ^ γ a := by
  simp [torusEval, lift_apply']

/-- The finite set of pairs of indices `(a, b)` with `ε a = 1` and `ε b = -1`. -/
def oppositePairs (ε : n → ℤˣ) : Finset (n × n) := univ.filter (ε · = 1) ×ˢ univ.filter (ε · ≠ 1)

omit [DecidableEq n] in
/-- Characterization of opposite sign pairs in root systems. A pair `p = (a, b)` belongs to
`oppositePairs ε` if and only if `ε a = 1` and `ε b ≠ 1`. -/
lemma mem_oppositePairs {ε : n → ℤˣ} {p : n × n} :
    p ∈ oppositePairs ε ↔ ε p.1 = 1 ∧ ε p.2 ≠ 1 := by
  simp [oppositePairs]

/-- The Laurent polynomial `∑ sgn(w) x ^ (l ∘ w)`, summed over the permutations `w` that preserve
the signs `ε` (the Weyl group of `K`). -/
def alternant (ε : n → ℤˣ) (l : n → ℤ) : ℂ[n → ℤ] :=
  ∑ w : Perm n, if ε ∘ w = ε then AddMonoidAlgebra.single (l ∘ w) w.sign else 0

/-- The function `t` on `ℤⁿ` is antisymmetric under the Weyl group of `K`:
`t (γ ∘ w) = sgn(w) t γ` for the permutations `w` preserving the signs `ε`. -/
def IsWeylAntisymm (ε : n → ℤˣ) (t : (n → ℤ) → ℂ) : Prop :=
  ∀ w : Perm n, ε ∘ w = ε → ∀ γ : n → ℤ, t (γ ∘ w) = w.sign * t γ

/-- The monoid of pairs `(a, P)`, where `P` is a Laurent polynomial with coefficient `1` at `x ^ a`,
all exponents `γ` of `P` are nonnegative, and every `γ` other than `a` has a lower level:
`l ⬝ᵥ γ < l ⬝ᵥ a`. -/
def leadingMonomials (l : n → ℤ) : Submonoid (Multiplicative (n → ℤ) × ℂ[n → ℤ]) where
  carrier :=
    {p : Multiplicative (n → ℤ) × ℂ[n → ℤ] |
      p.2.coeff p.1.toAdd = 1 ∧
      ∀ γ : n → ℤ, p.2.coeff γ ≠ 0 → 0 ≤ γ ∧ (γ = p.1.toAdd ∨ l ⬝ᵥ γ < l ⬝ᵥ p.1.toAdd)}
  mul_mem' {a b} := by
    -- An exponent of the product is a sum of exponents of the factors. Levels add, so the sum of
    -- the two top exponents arises in one way only and every other sum has a lower level.
    have h_supp (γ : n → ℤ) (hγ : (a.2 * b.2).coeff γ ≠ 0) :
        ∃ y : n → ℤ, a.2.coeff y ≠ 0 ∧ ∃ z : n → ℤ, b.2.coeff z ≠ 0 ∧ y + z = γ := by
      simpa [mem_add] using a.2.support_coeff_mul_subset b.2 (Finsupp.mem_support_iff.2 hγ)
    simp
    grind [UniqueAdd, add_nonneg, coeff_mul_add_of_uniqueAdd, dotProduct_add,
      dotProduct_add l a.1.toAdd b.1.toAdd]
  one_mem' := by simp [← Finsupp.mem_support_iff]

omit [DecidableEq n] in
/-- `(a, P)` lies in `leadingMonomials l` iff the coefficient of `P` at `a` is `1` and
every `γ` with nonzero coefficient satisfies `0 ≤ γ` and either `γ = a` or `l ⬝ᵥ γ < l ⬝ᵥ a`. -/
lemma mem_leadingMonomials_iff (l : n → ℤ) {a : n → ℤ} {P : ℂ[n → ℤ]} :
    (Multiplicative.ofAdd a, P) ∈ leadingMonomials l ↔
      P.coeff a = 1 ∧ ∀ γ : n → ℤ, P.coeff γ ≠ 0 → 0 ≤ γ ∧ (γ = a ∨ l ⬝ᵥ γ < l ⬝ᵥ a) :=
  Iff.rfl

/-- If `l b < l a`, then `x_a` is the monomial of highest level `l ⬝ᵥ γ` of the binomial
`x_a - x_b`. -/
lemma single_sub_single_mem_leadingMonomials (l : n → ℤ) {a b : n} (h_lt : l b < l a) :
    (Multiplicative.ofAdd (Pi.single a 1),
      (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1 : ℂ[n → ℤ])) ∈ leadingMonomials l := by
  have h_level : l ⬝ᵥ Pi.single b 1 < l ⬝ᵥ Pi.single a 1 := by simpa using h_lt
  refine (mem_leadingMonomials_iff l).2
    ⟨by simp [ne_of_apply_ne (l ⬝ᵥ ·) h_level.ne], fun γ hγ ↦ ?_⟩
  obtain rfl | rfl : γ = Pi.single a 1 ∨ γ = Pi.single b 1 := by
    contrapose! hγ
    simp [hγ.1.symm, hγ.2.symm]
  · exact ⟨Pi.single_nonneg.2 zero_le_one, .inl rfl⟩
  · exact ⟨Pi.single_nonneg.2 zero_le_one, .inr h_level⟩

variable {ε : n → ℤˣ} (l : HCParam ε) (r : ℤˣ → ℤˣ → Prop) [DecidableRel r]
  {ν : n → ℤ} {P Q : ℂ[n → ℤ]} (w : Perm n)

/-- The Laurent polynomial `∏ (x_a - x_b)` over the pairs `(a, b)` with `r (ε a) (ε b)` and
`l b < l a`. It is a partial Weyl denominator (Vandermonde product) for the order given by `l`. -/
def _root_.New.HCParam.rootProd : ℂ[n → ℤ] :=
  ∏ a : n, ∏ b : n with r (ε a) (ε b) ∧ l b < l a,
    (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1)

/-- The number of `b` with `r (ε a) (ε b)` and `l b < l a`. As a function of `a`, it is the exponent
of the product of the first terms `x_a` of the factors of `New.HCParam.rootProd l r`. -/
def _root_.New.HCParam.lowerCount (a : n) : ℤ := (#{b : n | r (ε a) (ε b) ∧ l b < l a} : ℤ)

omit [DecidableEq n] in
/-- Non-negativity of Harish-Chandra parameter lower counts. -/
lemma _root_.New.HCParam.lowerCount_nonneg (a : n) : 0 ≤ l.lowerCount r a :=
  Nat.cast_nonneg _

omit [DecidableEq n] in
/-- Cardinality bound on Harish-Chandra parameter lower counts. The number of strictly lower
parameters is bounded by the total dimension `Fintype.card n`. -/
lemma _root_.New.HCParam.lowerCount_le_card (a : n) : l.lowerCount r a ≤ Fintype.card n :=
  Nat.cast_le.2 (card_le_univ _)

/-! ### Top monomials, alternants and class functions -/

/-- Let the level `o` keep the strict order of `l`. Then `l.rootProd r`, the product of
`x_a - x_b` over `r (ε a) (ε b)` and `l b < l a`, is a polynomial whose only monomial of highest
level `o ⬝ᵥ γ` has exponent `l.lowerCount r` (the number of such `b`) and coefficient `1`. -/
lemma rootProd_mem_leadingMonomials (o : n → ℤ) (h_order : ∀ a b : n, l b < l a → o b < o a) :
    (Multiplicative.ofAdd (l.lowerCount r), l.rootProd r) ∈ leadingMonomials o := by
  -- `l.rootProd r` is a product of binomials `x_a - x_b` with `o b < o a`, each with top monomial
  -- `x_a`. The exponents of the `x_a` add up to `l.lowerCount r`, and `leadingMonomials o` is
  -- closed under products.
  have h_exponent : l.lowerCount r =
      ∑ a : n, ∑ b : n with r (ε a) (ε b) ∧ l b < l a, (Pi.single a 1 : n → ℤ) := by
    simp [pi_eq_sum_univ' (l.lowerCount r), lowerCount]
  rw [h_exponent, rootProd]
  simp_rw [ofAdd_sum, prod_mk_prod]
  refine prod_mem fun a _ ↦ prod_mem fun b hb ↦ ?_
  obtain ⟨-, -, h_lt⟩ := mem_filter.1 hb
  exact single_sub_single_mem_leadingMonomials o (h_order a b h_lt)

/-- The value at `x` of `l.rootProd r` is the product of `x a - x b` over the pairs with
`r (ε a) (ε b)` and `l b < l a`. -/
lemma torusEval_rootProd (x : n → Circle) :
    torusEval x (l.rootProd r) =
      ∏ a : n, ∏ b : n with r (ε a) (ε b) ∧ l b < l a, (x a - x b : ℂ) := by
  simp [torusEval, rootProd, Pi.single_apply]

/-- The product `l.rootProd r` of binomials `x_a - x_b` with `l b < l a` does not vanish at a point
of the torus with distinct coordinates. -/
lemma torusEval_rootProd_ne_zero {x : n → Circle} (hx : Injective x) :
    torusEval x (l.rootProd r) ≠ 0 := by
  -- The value is a product of differences `x a - x b` with `l b < l a`, so `a ≠ b`.
  rw [torusEval_rootProd]
  exact prod_ne_zero_iff.2 fun a _ ↦ prod_ne_zero_iff.2 fun b _ ↦
    sub_ne_zero.2 (Circle.coe_injective.ne (hx.ne (by grind)))

/-- The coefficient of `x ^ γ` in the alternant of `ν` is the sum of the signs of the permutations
`w` that preserve `ε` and satisfy `ν ∘ w = γ`. -/
lemma alternant_apply (γ : n → ℤ) :
    (alternant ε ν).coeff γ = ∑ w : Perm n, if ε ∘ w = ε ∧ ν ∘ w = γ then (w.sign : ℂ) else 0 := by
  simp [alternant, ite_and, Finsupp.single_apply, sum_ite, eq_comm]

/-- At a point `x` of the torus, the alternant of `ν` is the determinant of the matrix with
`(a, b)` entry `x a ^ ν b` if `ε a = ε b` and `0` otherwise. -/
lemma torusEval_alternant (x : n → Circle) :
    torusEval x (alternant ε ν) =
      det (Matrix.of fun a b : n ↦ if ε a = ε b then (x a : ℂ) ^ ν b else 0) := by
  calc torusEval x (alternant ε ν)
    _ = ∑ w : Perm n, if ε ∘ w = ε then (w.sign : ℂ) * ∏ a : n, (x a : ℂ) ^ ν (w a) else 0 := by
      simp [alternant, torusEval, apply_ite (lift ℂ ℂ (n → ℤ) _)]
    _ = ∑ w : Perm n, (w.sign : ℂ) * ∏ a : n, if ε a = ε (w a) then (x a : ℂ) ^ ν (w a) else 0 := by
      simp [prod_ite_zero, funext_iff, eq_comm]
    _ = _ := by simp [← det_transpose (Matrix.of _), -transpose_of, det_apply']

section

omit [DecidableEq n]

/-- Evaluation of a Laurent polynomial on the torus is continuous. -/
@[fun_prop]
lemma continuous_torusEval : Continuous fun x : n → Circle ↦ torusEval x P := by
  simp_rw [torusEval_eq_sum]
  refine continuous_finsetSum _ fun γ _ ↦ continuous_const.mul <|
    continuous_finsetProd _ fun i _ ↦ ?_
  exact (continuous_subtypeVal.comp (continuous_apply i)).zpow₀ _
    fun x ↦ .inl (Circle.coe_ne_zero _)

/-- A Laurent polynomial is determined by its values on the torus. -/
lemma eq_of_torusEval_eq (h_eval : ∀ x : n → Circle, torusEval x P = torusEval x Q) : P = Q := by
  -- On the unit torus the monomials are the characters `mFourier`.
  have h_value (R : ℂ[n → ℤ]) (t : UnitAddTorus n) :
