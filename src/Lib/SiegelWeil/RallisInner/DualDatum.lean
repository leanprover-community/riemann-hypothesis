module

public import Lib.SiegelWeil.RallisInner.Doubling

/-!
# The dual datum of a vacuum

For hermitian spaces `S`, `T` of ranks `n`, `m` with `2 n ≤ m`, a finite set `A` of places and a
datum `f` on `Hom(S, T)` that is a vacuum above `A` (fixed by `New.Space.projOn A`), this file
constructs a second datum `f'` whose matrix coefficient `g ↦ ⟨f', ω(g, 1) f⟩` is that of `f` on the
points integral at `A` and zero elsewhere (`New.SiegelWeil.exists_dualDatum`).

The datum is `ϱ(e) ω(κ) f` up to a scalar: `κ = 1 + z x xᴴ` (`New.SiegelWeil.isotropicShear`) is a
unitary of `T` along an integral isotropic frame `x`
(`New.SiegelWeil.exists_integral_isotropic_frame`), with `z̄ = -z` large at `A` and its conjugate
(`New.SiegelWeil.exists_skew_adele`), and `ϱ(e)` is the finite Heisenberg operator of the rows of
`x` that form the identity. Where the coefficient at `g` is not zero, the Heisenberg operators
fixing both `ω(κ) f` and `ω(g) f` act on `f'` by characters that must be trivial, and self-duality
of `Ô` (`New.stdLattice.forall_selfDualAddChar_mul_eq_one_iff`) then forces `g⁻¹` to be integral at
`A` and its conjugate.

## Main results

* `New.SiegelWeil.exists_dualDatum`: the dual datum.
-/

@[expose] public section

open IsDedekindDomain (FiniteAdeleRing)

noncomputable section

open Matrix Kronecker

namespace New.SiegelWeil

open WeilData Fintype Space Prod G Gf stdLattice Valued

variable {E n m : Type} [Field E] [CMType E] [Fintype n] [Fintype m] [DecidableEq m]

omit [CMType E] in
/-- For a place `w` and `μ ≠ 0` in `E_w`, a finite adele `y` times the adele with component `μ⁻¹`
at `w` and `0` elsewhere is integral if and only if `v (y w) ≤ v μ`. -/
lemma mul_singleAdele_inv_mem_Ô [NumberField E] {w : FinPlace E} {μ : LocField w} (hμ : μ ≠ 0)
    (y : 𝔸f E) : y * singleAdele w μ⁻¹ ∈ Ô E ↔ v (y w) ≤ v μ := by
  rw [mul_singleAdele_mem_Ô, mul_comm μ⁻¹, map_mul, map_inv₀,
    mul_inv_le_iff₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hμ)), one_mul]

/-- Let `A` be a finite set of places. There is a finite adele `z` with `z̄ = -z`, zero outside `A`
and its conjugate, and with `v (z w) > 1` at every place `w` of `A` and its conjugate: `j / N`
there for a suitable natural number `N`, with `j` the imaginary element of the Weil data. -/
lemma exists_skew_adele [WeilData E] {A : Set (FinPlace E)} (hA : A.Finite) :
    ∃ z : 𝔸f E, star z = -z ∧ idem A.conjClosure * z = z ∧
      ∀ w ∈ A.conjClosure, 1 < v (z w) := by
  classical
  have : Finite A.conjClosure := hA.conjClosure.to_subtype
  -- `N` carries the adeles `ϖ_w⁻¹ j⁻¹`, for `w` in `A` and its conjugate, into `Ô E`; then
  -- `v (N) ≤ v (ϖ_w j) < v (j)` at `w`, so `j / N` is large there.
  obtain ⟨N, hN, h_int⟩ := exists_forall_mul_mem_Ô fun w : A.conjClosure ↦
    singleAdele w.val ((uniformizer w.val).val * algebraMap E (LocField w.val) j)⁻¹
  refine ⟨idem A.conjClosure * algebraMap E (𝔸f E) (j / N), ?_, ?_, fun w hw ↦ ?_⟩
  · rw [star_mul', star_idem_conjClosure, star_algebraMap_finAdele, star_div₀, WeilData.star_j,
      star_natCast, neg_div, map_neg, mul_neg]
  · rw [← mul_assoc, idem_mul_self]
  · -- Read everything in `E_w`, through `φ : E → E_w`.
    let φ : E →+* LocField w := algebraMap E (LocField w)
    have h_coe (y : E) : (algebraMap E (𝔸f E) y) w = φ y := rfl
    have h_w := (mul_singleAdele_inv_mem_Ô (mul_ne_zero (uniformizer w).ne_zero
      ((map_ne_zero φ).2 j_ne_zero)) (N : 𝔸f E)).1 (h_int ⟨w, hw⟩)
    rw [finAdele_natCast_apply, map_mul, v_uniformizer] at h_w
    rw [FiniteAdeleRing.mul_apply, idem_of_mem hw, one_mul, h_coe, map_div₀, map_natCast]
    have hJ : 0 < v (φ j) := (Valuation.pos_iff _).2 ((map_ne_zero φ).2 j_ne_zero)
    have hN' : 0 < v (N : LocField w) := (Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 hN)
    rw [map_div₀, lt_div_iff₀ hN', one_mul]
    exact h_w.trans_lt (mul_lt_of_lt_one_left hJ (by decide))

section IsotropicShear

variable {z : 𝔸f E} (hz : star z = -z) {x : Matrix m n (𝔸f E)} (hx : xᴴ * x = 0)
include hz hx

/-- If `z̄ = -z` and `xᴴ x = 0`, the matrix `1 + z x xᴴ` is unitary: `x xᴴ` is hermitian with
square `x (xᴴ x) xᴴ = 0`. -/
lemma conjTranspose_mul_isotropicShear :
    (1 + z • (x * xᴴ))ᴴ * 1 * (1 + z • (x * xᴴ)) = 1 := by
  have h_sq : x * xᴴ * (x * xᴴ) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc xᴴ, hx, Matrix.zero_mul, Matrix.mul_zero]
  have h_adj : (1 + z • (x * xᴴ))ᴴ = 1 - z • (x * xᴴ) := by
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul,
      conjTranspose_conjTranspose, hz, neg_smul, sub_eq_add_neg]
  have h_sq' : z • (x * xᴴ) * (z • (x * xᴴ)) = 0 := by
    rw [smul_mul_smul_comm, h_sq, smul_zero]
  rw [h_adj, Matrix.mul_one]
  rw [← (Commute.one_left _).mul_self_sub_mul_self_eq', one_mul, h_sq', sub_zero]
