module

import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.DeterminantPolarization
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.HaarAverage
public import Lib.GLn.SchurModule.GramMatrix
public import Lib.General.LinearAlgebra.MatrixPolynomials

/-!
# Polarisation and averaging of determinant polynomials over `U(n)^Φ`

This file wraps two unitary representation-theoretic identities from Tau Ceti for the compact group
`U(n)^Φ` (`Φ → USign (1 : n → ℤˣ)`).

## Main results

* `New.exists_pairedDetProd_eq_sum_unitary`: a product of determinants `det (η τ k * Y τ)` is a
  finite combination of unitary translates of one product of powers of minors, with coefficients
  independent of `Y`.
* `New.exists_forall_eq_mul_map_det_pow`: a linear form `M` that takes the unitary translates of a
  polynomial `q` in square matrices to `t * ∏ τ, det (u τ) ^ c τ` has
  `t = a * M (∏ τ, det (z τ) ^ c τ)`, with `a` depending only on `q` and `c`.

Notions from other files:
* `New.USign (1 : n → ℤˣ)`: the unitary group `U(n)`.
* `New.pairedDetProd`: the element `∏_τ ∏_k det(η_{τk} Y_τ)` of a `ℂ`-algebra `S`, for `n × p`
  matrices `Y_τ` over `S` and complex `p × n` matrices `η_{τk}`.
* `New.Rows.variableMinor`: the minor `det(x_{τ,i(a),j(b)})` of the matrix of variables at `τ`, in
  rows `i` and columns `j`.
-/

@[expose] public section

noncomputable section

open Matrix MvPolynomial Fintype New.GL New.Rows

namespace New

/-- View an element of Mathlib's `Matrix.unitaryGroup n ℂ` as an element of `USign (1 : n → ℤˣ)`. -/
private def unitaryGroupToUSign {n : Type} [Fintype n] [DecidableEq n] (u : unitaryGroup n ℂ) :
    USign (1 : n → ℤˣ) :=
  U.of (by simp) (u : Matrix n n ℂ)
    (by simp [← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').mp u.2])

/-! ## Polarisation of products of determinants -/

section Polarisation

variable {Φ n p : Type} [Fintype Φ] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  {ι : Φ → Type} [∀ τ : Φ, Fintype (ι τ)]

/-- Polarisation. Let `card p < card n`, and let `η₀` be the `p × n` matrix whose row `k` is the
standard basis vector at `r k`, for an injective `r`. For all complex `p × n` matrices `η τ k`, the
product `pairedDetProd Y η` of the `det (η τ k * Y τ)` is a finite combination of the products
`∏ τ, det (η₀ * (u τ)ᵀ * Y τ) ^ card (ι τ)` with `u τ` unitary (`USign 1` is U(n)). The
coefficients do not depend on the matrices `Y τ` or on the algebra `S` that holds their entries. -/
theorem exists_pairedDetProd_eq_sum_unitary (_hp : card p < card n) {r : p → n}
    (hr : r.Injective) (η : (τ : Φ) → ι τ → Matrix p n ℂ) :
    ∃ c : (Φ → USign (1 : n → ℤˣ)) →₀ ℂ,
      ∀ (S : Type) [CommRing S] [Algebra ℂ S] (Y : Φ → n → p → S),
        pairedDetProd Y η =
          c.sum fun (u : Φ → USign (1 : n → ℤˣ)) (z : ℂ) ↦ z • pairedDetProd Y
            fun (τ : Φ) (_ : ι τ) ↦ (1 : Matrix n n ℂ).submatrix r id * (u τ).val.valᵀ := by
  classical
  obtain ⟨c, hc⟩ := TauCeti.exists_prod_det_mul_eq_sum_unitary ⟨r, hr⟩ η
  refine ⟨c.mapDomain (fun u τ ↦ unitaryGroupToUSign (u τ)), fun S _ _ Y ↦ ?_⟩
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul])]
  have h_frame (u : unitaryGroup n ℂ) :
      ((u : Matrix n n ℂ).submatrix id r)ᵀ =
        (1 : Matrix n n ℂ).submatrix r id * (unitaryGroupToUSign u).val.valᵀ := by
    simpa [unitaryGroupToUSign] using (one_submatrix_mul r (.refl n) (u : Matrix n n ℂ)ᵀ).symm
  simpa only [pairedDetProd, Finset.prod_const, Finset.card_univ, Algebra.smul_def,
    Function.Embedding.coeFn_mk, h_frame] using hc (S := S) (fun τ ↦ of (Y τ))

end Polarisation

/-!
## Averaging polynomials in square matrices

A tuple `u` of unitary matrices carries a polynomial `q (z)` to `q (uᵀ z)`.
-/

section Averaging

variable {Φ n : Type} [Fintype Φ] [Fintype n] [DecidableEq n]

/-- Averaging over U(n)^Φ = `Φ → USign 1`. Let `q` be a polynomial in square matrices `z τ`. There
is a number `a` such that every linear form `M` with `M (q (uᵀ z)) = t * ∏ τ, det (u τ) ^ c τ` for
all unitary `u` has `t = a * M (∏ τ, det (z τ) ^ c τ)`. Here `t = M q`, by `u = 1`, and `det (z τ)`
is `variableMinor τ id id`. -/
lemma exists_forall_eq_mul_map_det_pow (c : Φ → ℕ) (q : MvPolynomial (Φ × n × n) ℂ) :
    ∃ a : ℂ, ∀ (M : MvPolynomial (Φ × n × n) ℂ →ₗ[ℂ] ℂ) (t : ℂ),
      (∀ u : Φ → USign (1 : n → ℤˣ),
        M (aeval (fun ((τ, j, k) : Φ × n × n) ↦ ∑ i : n, (u τ).val.val i j • X (τ, i, k)) q) =
          t * ∏ τ : Φ, (u τ).val.val.det ^ c τ) →
      t = a * M (∏ τ : Φ, variableMinor τ id id ^ c τ) := by
  obtain ⟨a, ha⟩ := TauCeti.exists_forall_eq_mul_map_det_pow c q
  refine ⟨a, fun M t hM ↦ ha M t fun u ↦ ?_⟩
  simpa [unitaryGroupToUSign] using hM fun τ ↦ unitaryGroupToUSign (u τ)

end Averaging

end New

end
