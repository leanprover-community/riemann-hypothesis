module

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.LinearAlgebra.Matrix.Polynomial
public import Lib.Adelic.Reduction.FirstMinimumShortBases
import TauCeti.LinearAlgebra.Matrix.Charpoly.Inverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.InvariantSubmodule

/-!
# The stabiliser of an isotropic subspace

Let `J` be a nondegenerate hermitian form and `A` an isotropic subspace, spanned by the columns of
a matrix `X`. An isometry that keeps `A ≠ 0` has a reducible characteristic polynomial. If an
isometry keeps `A`, its characteristic polynomial does not change under left multiplication by the
unipotent radical of the stabiliser of `A`.

Notions from other files:
* `U J` is the unitary group of `J`: the invertible matrices `g` with `gᴴ * J * g = J`.
* `dilationGroup X` consists of the pairs `(g, c)` of an isometry and a unit such that
  `g * X = c • X` and `g` is the identity on `A^⊥` modulo its radical. Its members with `c = 1`
  form the unipotent radical.
-/

@[expose] public section

open Matrix Polynomial

namespace New

variable {n : Type*} [Fintype n] [DecidableEq n]

section

variable {E : Type*} [CommRing E]

/-- If `A + B * D = 1`, then `A` acts as the identity on the kernel of `D`. -/
private lemma mul_eq_self_of_add_mul_eq_one {A B D v : Matrix n n E}
    (h_one : A + B * D = 1) (hv : D * v = 0) : A * v = v := by
  calc A * v = (A + B * D) * v := by rw [add_mul, mul_assoc B D, hv, mul_zero, add_zero]
    _ = v := by rw [h_one, one_mul]

/-- If `γ * A = A * r` and `s * A = 0`, then `γ + A * s` has the characteristic polynomial of
`γ`. In words: `γ` keeps the span of the columns of `A`, and the added matrix has values in this
span and maps it to `0`. -/
lemma charpoly_add_mul_of_mul_eq_zero {γ A r s : Matrix n n E} (h_keeps : γ * A = A * r)
    (h_zero : s * A = 0) : (γ + A * s).charpoly = γ.charpoly := by
  -- The two products of the same two block matrices are block triangular, with the diagonal
  -- blocks `r`, `γ + A * s` and `r`, `γ`.
  have h_left : fromBlocks 1 0 A 1 * fromBlocks r s (-(A * r)) γ
      = fromBlocks r s 0 (γ + A * s) := by simp [fromBlocks_multiply, add_comm]
  have h_right : fromBlocks r s (-(A * r)) γ * fromBlocks 1 0 A 1 = fromBlocks r s 0 γ := by
    simp [fromBlocks_multiply, h_keeps, h_zero]
  have h_eq : r.charpoly * (γ + A * s).charpoly = r.charpoly * γ.charpoly := by
    rw [← charpoly_fromBlocks_zero₂₁ r s, ← charpoly_fromBlocks_zero₂₁ r s, ← h_left, ← h_right,
      charpoly_mul_comm]
  exact r.charpoly_monic.isRegular.left h_eq

variable [StarRing E]

/-- The stabiliser in the unitary group `U J` of the span of the columns of `X`: the isometries
`γ` of `J` with `γ * X = X * r` for some matrix `r`. -/
def spanStabilizer (J X : Matrix n n E) : Subgroup (U J) where
  carrier := {γ : U J | ∃ r : Matrix n n E, γ * X = X * r}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro γ δ ⟨r, hr⟩ ⟨t, ht⟩
    exact ⟨r * t, by
      rw [Subgroup.coe_mul, Units.val_mul, mul_assoc, ht, ← mul_assoc, hr, mul_assoc]⟩
  inv_mem' {γ} hγ := by
    obtain ⟨r, hr⟩ := hγ
    -- The inverse of γ is a polynomial in γ, and the same polynomial in r acts on the columns.
    obtain ⟨p, hp⟩ : (γ : Matrix n n E)⁻¹ ∈ (aeval (R := E) (γ : Matrix n n E)).range :=
      nonsing_inv_mem ⟨Polynomial.X, aeval_X _⟩
    refine ⟨aeval r p, ?_⟩
    rw [Subgroup.coe_inv, ← Matrix.inv_eq_left_inv γ.val.inv_mul, ← hp]
    exact Matrix.aeval_mul_eq_mul_aeval hr p

variable {J X Y : Matrix n n E}

/-- An isometry `γ : U J` lies in `spanStabilizer J X` if and only if
`γ * X = X * r` for some matrix `r`. -/
lemma mem_spanStabilizer {γ : U J} :
    γ ∈ spanStabilizer J X ↔ ∃ r : Matrix n n E, γ * X = X * r := .rfl

/-- If `(ν, 1)` lies in the dilation group of `X`, whose members `(g, c)` satisfy `g * X = c • X`,
then `ν` fixes the columns of `X`. -/
lemma mul_eq_self_of_mem_dilationGroup {ν : U J} (hν : (ν, 1) ∈ dilationGroup X) :
    ν * X = X := by
  obtain ⟨h_dilates, -⟩ := hν
  simpa using h_dilates

/-- If `(ν, 1)` lies in the dilation group of `X`, whose members act as the identity on the
orthogonal of `X` modulo its radical, then `wᴴ J (ν v) = wᴴ J v` for all `v` and `w` orthogonal to
the columns of `X`. -/
lemma gram_mul_eq_of_mem_dilationGroup {ν : U J} (hν : (ν, 1) ∈ dilationGroup X)
    {v w : Matrix n n E} (hv : Xᴴ * (J * v) = 0) (hw : Xᴴ * (J * w) = 0) :
    wᴴ * (J * (ν * v)) = wᴴ * (J * v) := by
  obtain ⟨-, h_gram⟩ := hν
  exact h_gram v w hv hw

/-- An isometry `ν` with `(ν, 1)` in the dilation group of `X` fixes the columns of `X`, so it lies
in the stabiliser of their span. -/
lemma mem_spanStabilizer_of_mem_dilationGroup {ν : U J} (hν : (ν, 1) ∈ dilationGroup X) :
    ν ∈ spanStabilizer J X :=
  mem_spanStabilizer.2 ⟨1, by rw [mul_eq_self_of_mem_dilationGroup hν, mul_one]⟩

/-- For a nondegenerate hermitian form `J`, the columns of `X` span an isotropic subspace `A` and
the columns of `Y` span its orthogonal `A^⊥`. -/
structure IsIsotropicFrame (J X Y : Matrix n n E) : Prop where
  /-- The form is hermitian. -/
  isHermitian : J.IsHermitian
  /-- The form is nondegenerate. -/
  isUnit : IsUnit J
  /-- The subspace `A` is isotropic. -/
  isotropic : Xᴴ * (J * X) = 0
  /-- The columns of `Y` lie in `A^⊥`. -/
  orthogonal : Xᴴ * (J * Y) = 0
  /-- There are matrices `e` and `b` with `Y * e + b * (Xᴴ * J) = 1`. So every `v` in `A^⊥` is
  `Y * (e * v)`, that is, the columns of `Y` span `A^⊥`. -/
  spans : ∃ e b : Matrix n n E, Y * e + b * (Xᴴ * J) = 1

namespace IsIsotropicFrame

variable (h : IsIsotropicFrame J X Y)

include h

/-- In an isotropic frame `(J, X, Y)`, every vector orthogonal to the columns of `X` is a
combination of those of `Y`, with coefficients given by one matrix `e`: `Xᴴ J v = 0` implies
`Y * (e * v) = v`. -/
lemma exists_mul_mul_eq_of_orthogonal_left :
    ∃ e : Matrix n n E, ∀ v : Matrix n n E, Xᴴ * (J * v) = 0 → Y * (e * v) = v := by
  obtain ⟨e, b, h_one⟩ := h.spans
  refine ⟨e, fun v hv ↦ ?_⟩
  have hv' : (Xᴴ * J) * v = 0 := by rw [mul_assoc, hv]
  simpa only [mul_assoc] using mul_eq_self_of_add_mul_eq_one h_one hv'
