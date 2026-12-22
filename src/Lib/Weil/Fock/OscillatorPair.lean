module

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Analysis.HeisenbergModel.Fock.HarmonicCoefficient
import TauCeti.Analysis.Matrix.L2OpNorm
public import Lib.Weil.Fock.PolynomialVectors
public import Lib.DiscreteSeries.Theta.FockDualPair
public import Lib.Weil.DualPair.Kronecker
import Lib.DiscreteSeries.FlenstedJensen.RightDerivatives
import Lib.General.Analysis.HolomorphicIntegrals
import Lib.General.LinearAlgebra.MatricesNearIdentity

/-!
# Harmonic matrix coefficients of the Weil representation and oscillator pairs on matrices

Let ω₀ = `New.Fock.realWeil` be the Weil representation of U(ε) on the Fock space. Let u be block
diagonal with respect to labels d, and let P, Q be harmonic: ∂_i∂_j kills them whenever d_i = d_j
and ε_i ≠ ε_j. Then the coefficient ⟨v_Q, ω₀(u) v_P⟩ is an inner product after a linear
substitution, divided by the determinant of the negative block of u. The dual pair U(ε) × U(ε′) acts
on the Fock space of R × C matrices, and the pulled-back, det-twisted Weil representations of the
two factors form an oscillator pair.

## Main definitions and results

* `New.Fock.complexLinearPart`: the matrix formed from the positive block of u and the conjugate of
  its negative block; it is invertible.
* `New.Fock.fockMatrixCoeff_eq_fockInner`: the coefficient is an inner product after a linear
  substitution (`New.linSubst`), divided by the determinant of the negative block of u.
* `New.Fock.detTwist`: the Weil representation `New.Fock.realWeil` pulled back along a homomorphism
  f and twisted by det^γ; `New.Fock.isUnitaryRep_detTwist`, `New.Fock.isDerivedAction_detTwist`,
  `New.Fock.fockInner_detTwist_pos` give unitarity with polynomial growth of the operator norm
  (`New.IsUnitaryRep`), the derivative (`New.IsDerivedAction`) and positivity at positive definite
  elements.
* `New.OscillatorRep`, `New.OscillatorPair`: these three properties as a structure, for U(ε) acting
  on the Fock space of an arbitrary dual-pair datum `T : New.FockDualPair ε ε' ι`, and for commuting
  actions of U(ε) and of U(ε′) (the latter via `T.swap`).
* `New.Fock.oscillatorPair_detTwist`: the twisted left and right actions on matrices form such a
  pair.

Notions from other files:
* `New.USign`: for a vector of signs ε, the unitary group U(ε) of the diagonal matrix diag(ε).
* `New.Fock.fockInner`: the bounded sesquilinear form (c, c′) ↦ ∫ c̄ c′ on the Fock space,
  conjugate-linear in the first variable.
* `New.Fock.polyVector`: the linear map P ↦ v_P from complex polynomials to the Fock space,
  v_P(x) = P(ζ(x))exp(−|x|²/2), where ζ(x)_i is x̄_i at positive and x_i at negative coordinates.
* `New.Fock.fockMatrixCoeff`: the coefficient ⟨v_Q, ω₀(u) v_P⟩, written `fockMatrixCoeff u Q P`.
* `New.Fock.weilDeriv`: the derivative of `New.Fock.realWeil` on polynomials, the linear map u ↦ Σ
  u_ab A_a B_b, where (A_a, B_a) is (X_a, ∂_a) if ε_a = 1 and (−∂_a, X_a) otherwise; A_a is
  `raiseOp ε a` and B_a is `lowerOp ε a`.

## Relation to the literature

Known result: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q). Here the
space is the L¹ (Feichtinger) space of vacuum coefficients rather than the Hilbert Fock space, and
weighted moments replace Schwartz seminorms. This file treats unitarity, growth, the derivative and
the coefficients between harmonic polynomials. Source: M. G. Davidson, The harmonic representation
of U(p,q) and its connection with the generalized unit disk, Pacific J. Math. 129 (1987), §1 and
Prop. 2.2; G. B. Folland, Harmonic Analysis in Phase Space (1989), ch. 1, 4; H. Reiter, Metaplectic
Groups and Segal Algebras, LNM 1382 (1989).

## References

* [Davidson, *The harmonic representation of U(p,q) and its connection with the generalized unit
  disk* (Theorem 1.12, p. 40)][davidson1987]
-/

@[expose] public section

/-!
## Matrix coefficients between harmonic polynomial vectors

We match `New.Fock.fockMatrixCoeff` and `New.Fock.fockInner` on polynomial vectors with Tau Ceti's
Fock model and deduce `New.Fock.fockMatrixCoeff_eq_fockInner` from Tau Ceti's harmonic
matrix-coefficient formula.
-/

namespace New.Fock

open Matrix MvPolynomial Heisenberg.IsVacuum

private lemma linSubst_eq_polynomialAction {ι : Type _} [Fintype ι] (A : Matrix ι ι ℂ)
    (Q : MvPolynomial ι ℂ) :
    linSubst A Q = TauCeti.polynomialAction A Q :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext fun i ↦ by simp [linSubst, smul_eq_C_mul]) Q

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (u : USign ε)

/-- For u in U(diag ε), the matrix P₊ u P₊ + P₋ ū P₋, with P₊, P₋ the projections `New.Fock.posProj`
on the positive and negative coordinates and ū the entrywise conjugate of u (written `uᴴᵀ`). -/
noncomputable def complexLinearPart : Matrix ι ι ℂ :=
  posProj ε * u * posProj ε + posProj (-ε) * (u : Matrix ι ι ℂ)ᴴᵀ * posProj (-ε)

/-- Because `posProj (-ε)` is the diagonal projection onto indices where `ε i = -1`,
`complexLinearPart u` coincides with `TauCeti.Fock.complexLinearPart ε u`. -/
private lemma complexLinearPart_eq_library :
    complexLinearPart u = TauCeti.Fock.complexLinearPart ε (u : Matrix ι ι ℂ) := by
  have neg : posProj (-ε) = diagonal (fun i ↦ if ε i = -1 then (1 : ℂ) else 0) := by
    simp [posProj, neg_eq_iff_eq_neg]
  rw [complexLinearPart, neg, TauCeti.Fock.complexLinearPart_eq]
  rfl

/-- The matrix `complexLinearPart u` is invertible, since both diagonal blocks of u are. -/
lemma isUnit_complexLinearPart : IsUnit (complexLinearPart u) := by
  rw [complexLinearPart_eq_library]
  exact TauCeti.Fock.isUnit_complexLinearPart ε (toTauCetiUnitary u)

noncomputable instance : Invertible (complexLinearPart u) := (isUnit_complexLinearPart u).invertible

private lemma det_negBlock_eq (x : Matrix ι ι ℂ) :
    (TauCeti.Fock.negBlock ε x).det = principalMinor x (ε · = -1) :=
  congrArg det (Matrix.ext fun i j ↦ TauCeti.Fock.negBlock_apply x i j)

private lemma fockInner_polyVector_eq_tauCeti (P Q : MvPolynomial ι ℂ) :
    fockInner (polyVector ε P) (polyVector ε Q) =
      TauCeti.ReproducingModel.innerSL (TauCeti.Fock.polyVector ε P)
        (TauCeti.Fock.polyVector ε Q) := by
  rw [modelInner_apply, TauCeti.ReproducingModel.innerSL_apply]
  congr 1
  · exact (measure_eq_normalizedVolume ι).symm
  · funext x
    simp only [polyVector_apply, TauCeti.Fock.polyVector_apply, tauCeti_holomorphicCoord,
      gaussian_eq_realVac]

/-- Comparing the two Weil actions only needs pointwise agreement of the input functions.
This lets matrix coefficients and dual pairs use the same comparison without identifying
the two Hilbert space structures. -/
lemma realWeil_apply_eq_tauCeti (f : fockSpace ε) (g : TauCeti.Fock.FockSpace ε)
    (hfg : ∀ y, f y = g y) (x : ι → ℂ) :
    realWeil u f x = TauCeti.Fock.weilRep ε (toTauCetiUnitary u) g x := by
  have h_beta (x y : ι → ℂ) :
      (realHeisenberg ε).β x y = TauCeti.Fock.heisenbergDatum ε x y := by
    simp only [TauCeti.Fock.heisenbergDatum_apply, TauCeti.Fock.signMatrix_eq_diagonal,
      realHeisenberg, signMatrix]
  rw [weilRep_apply_eq_integral, TauCeti.ReproducingModel.weilRep_apply]
  simp only [realAction, realMultiplier, TauCeti.Fock.multiplier_apply, ← det_negBlock_eq,
    toTauCetiUnitary]
  congr 2
  · exact (measure_eq_normalizedVolume ι).symm
  · funext y
    simp only [hfg, h_beta, gaussian_eq_realVac, TauCeti.Fock.smul_def, unitary_smul_eq_mulVec]

private lemma fockMatrixCoeff_eq_tauCeti (Q P : MvPolynomial ι ℂ) :
    fockMatrixCoeff u Q P =
      TauCeti.ReproducingModel.innerSL (TauCeti.Fock.polyVector ε Q)
        (TauCeti.Fock.weilRep ε (toTauCetiUnitary u) (TauCeti.Fock.polyVector ε P)) := by
  rw [fockMatrixCoeff, modelInner_apply, TauCeti.ReproducingModel.innerSL_apply]
  congr 1
  · exact (measure_eq_normalizedVolume ι).symm
  · funext x
    have hP (y : ι → ℂ) : polyVector ε P y = TauCeti.Fock.polyVector ε P y := by
      simp only [polyVector_apply, TauCeti.Fock.polyVector_apply, tauCeti_holomorphicCoord,
        gaussian_eq_realVac]
    rw [realWeil_apply_eq_tauCeti u _ _ hP]
    simp only [polyVector_apply, TauCeti.Fock.polyVector_apply, tauCeti_holomorphicCoord,
      gaussian_eq_realVac]

variable {κ : Sort*} {d : ι → κ} (hd : ∀ i j : ι, d i ≠ d j → (u : Matrix ι ι ℂ) i j = 0)
include hd

/-- Matrix coefficients of the Weil representation ω₀ between harmonic polynomials. Let u in U(ε) be
block diagonal for the labels d, and let P, Q be killed by ∂_i∂_j whenever d_i = d_j and ε_i ≠ ε_j.
Then ⟨v_Q, ω₀(u) v_P⟩ = (det z)⁻¹ ⟨v_Q′, v_P⟩. Here v_P = `polyVector ε P` is the Fock vector of P,
z is the block of u on the coordinates with εᵢ = −1 (its determinant is the `principalMinor`), and
Q′ = `linSubst A Q` is Q after the substitution X_j ↦ Σ_i A_ij X_i, with A = C⁻¹ for
C = `New.Fock.complexLinearPart` u = P₊uP₊ + P₋ūP₋ (P₊, P₋ the projections on the positive and
negative coordinates, ū the entrywise conjugate).

This is a special case of [Davidson, *The harmonic representation of U(p,q) and its connection
with the generalized unit disk* (Proposition 2.2, p. 41)][davidson1987]. -/
lemma fockMatrixCoeff_eq_fockInner (Q : MvPolynomial ι ℂ)
    (hQ : ∀ i j : ι, d i = d j → ε i ≠ ε j → pderiv i (pderiv j Q) = 0)
    (P : MvPolynomial ι ℂ) (hP : ∀ i j : ι, d i = d j → ε i ≠ ε j → pderiv i (pderiv j P) = 0) :
    fockMatrixCoeff u Q P =
      (principalMinor (u : Matrix ι ι ℂ) fun i : ι ↦ ε i = -1)⁻¹ *
        fockInner (polyVector ε (linSubst (complexLinearPart u)⁻¹ Q)) (polyVector ε P) := by
  rw [fockMatrixCoeff_eq_tauCeti, fockInner_polyVector_eq_tauCeti, ← det_negBlock_eq,
    complexLinearPart_eq_library, linSubst_eq_polynomialAction]
  exact TauCeti.Fock.innerSL_polyVector_weilRep_polyVector (d := PLift.up ∘ d)
    (toTauCetiUnitary u) (fun i j hij ↦ hd i j fun h ↦ hij (congrArg PLift.up h))
    Q (fun i j hij ↦ hQ i j (congrArg PLift.down hij))
    P (fun i j hij ↦ hP i j (congrArg PLift.down hij))

end New.Fock

/-!
## Oscillator pairs on the Fock space of matrices

The dual pair U(ε) × U(ε′) acts on the Fock space `New.Fock.fockSpace` of R × C matrices, with sign
ε_r ε′_c at the entry (r, c).
-/

namespace New.Fock

open MvPolynomial Matrix ComplexOrder Kronecker Fintype Norms.L2Operator Heisenberg.IsVacuum

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] (ε : R → ℤˣ)
  (ε' : C → ℤˣ)

/-! ### The twisted Weil representation -/

/-- The Kronecker homomorphism (not injective) from the dual pair U(ε′) × U(ε) to the unitary group
for the signs ε_r ε′_c on `R × C`: the pair `(g, h)` goes to `h ⊗ₖ g⁻¹ᵀ`, which is the action x ↦ h
x g⁻¹ on `R × C` matrices. -/
noncomputable def pairHom : USign ε' × USign ε →* USign (pairSign 1 ε ε') :=
  U.kroneckerHom IsHermitianInvolution.mul_self
    (by simp [signMatrix, pairSign, diagonal_kronecker_diagonal])

/-- The matrix of `pairHom ε ε' (g, h)` is `h ⊗ₖ g⁻¹ᵀ`. -/
lemma coe_pairHom (g : USign ε') (h : USign ε) :
    (pairHom ε ε' (g, h) : Matrix (R × C) (R × C) ℂ) =
      (h : Matrix R R ℂ) ⊗ₖ (g : Matrix C C ℂ)⁻¹ᵀ := by
  simp [pairHom]

/-- For `g` in U(ε′) and `h` in U(ε), the ℓ² operator norm of the matrix `h ⊗ₖ g⁻¹ᵀ` of
`pairHom ε ε' (g, h)` is at most `‖g‖ * ‖h‖`. -/
lemma norm_pairHom_le (g : USign ε') (h : USign ε) :
    ‖(pairHom ε ε' (g, h) : Matrix (R × C) (R × C) ℂ)‖ ≤
      ‖(g : Matrix C C ℂ)‖ * ‖(h : Matrix R R ℂ)‖ := by
  rw [coe_pairHom]
  refine (l2_opNorm_kronecker_le _ _).trans_eq ?_
  rw [l2_opNorm_transpose, ← Matrix.coe_units_inv, ← Subgroup.coe_inv, U.norm_inv, mul_comm]

variable {ε : R → ℤˣ} {ε' : C → ℤˣ} (f : USign ε →* USign ε') (γ : ℤ)

/-- The Weil representation `realWeil` of U(ε′) on the Fock space, pulled back along a homomorphism
`f` from U(ε) to U(ε′) and twisted by `det ^ γ`: `g` acts by `det g ^ γ • realWeil (f g)`. -/
@[simps] noncomputable def detTwist : USign ε →* fockSpace ε' →L[ℂ] fockSpace ε' where
  toFun g := (g : Matrix R R ℂ).det ^ γ • realWeil (f g)
  map_one' := by simp
  map_mul' := by simp [mul_zpow, mul_comm, smul_smul]

variable {f : USign ε →* USign ε'} {γ : ℤ}

/-- Let `f` be a continuous homomorphism from U(ε) to U(ε′) with `‖f g‖ ≤ a * ‖g‖`. Then
`detTwist f γ`, the Weil representation pulled back along `f` and twisted by `det ^ γ`, is strongly
continuous, preserves the positive definite hermitian form `fockInner`, and has operator norm
`O(‖g‖ ^ card C)`. -/
lemma isUnitaryRep_detTwist {a : ℝ}
    (h_norm : ∀ {g : USign ε}, ‖(f g : Matrix C C ℂ)‖ ≤ a * ‖(g : Matrix R R ℂ)‖)
    (hf : Continuous f := by
      rw [continuous_U_iff_matrix]
      fun_prop [kroneckerMap]) :
    IsUnitaryRep (card C) (detTwist f γ) fockInner := by
  refine ⟨fun x ↦ ?_, fun g x y ↦ ?_, conj_modelInner, fun x hx ↦ ?_,
    ‖(vacVector : fockSpace ε')‖ * a ^ card C, fun g ↦ ?_⟩
  · -- Strong continuity.
    change Continuous fun g : USign ε ↦ (g : Matrix R R ℂ).det ^ γ • realWeil (f g) x
    fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero])
  · -- `realWeil` preserves the form, and the determinant has modulus one.
    have h_det : (g : Matrix R R ℂ).det ^ γ * starRingEnd ℂ (g : Matrix R R ℂ).det ^ γ = 1 := by
      simp [← mul_zpow, RCLike.mul_conj]
    simp [← mul_assoc, h_det]
  · -- The form is a square norm, and it vanishes only at `0`.
    have h_ne : fockInner x x ≠ 0 := mt eq_zero_of_modelInner_self hx
    simp only [modelInner_self, Complex.ofReal_ne_zero, Complex.ofReal_re] at h_ne ⊢
    positivity
  · -- The determinant has modulus one, and the multiplier grows at most like `‖f g‖ ^ card C`.
    calc ‖detTwist f γ g‖ = ‖realWeil (f g)‖ := by simp [norm_smul]
      _ ≤ ‖(vacVector : fockSpace ε')‖ * ‖realMultiplier (f g)‖ :=
        norm_weilRep_le (realAction ε') (f g)
      _ ≤ ‖(vacVector : fockSpace ε')‖ * a ^ card C * ‖(g : Matrix R R ℂ)‖ ^ card C := by
        grw [mul_assoc, ← mul_pow, norm_realMultiplier_le, h_norm]

/-- Let `f` be a homomorphism from U(ε) to U(ε′) with `f (exp Y) = c • F (exp (c • Y))` for `Y` in
the Lie algebra of U(ε), where `F` is a linear map and `c` a sign. Let `ρ` be the `gl R`-module on
polynomials with action `Y ↦ weilDeriv ε' (F Y) + γ * trace Y`. Then `ρ` is the derivative of
`detTwist f γ` on the vectors `polyVector ε' P` of polynomials `P`. -/
lemma isDerivedAction_detTwist {ρ : GlModule R (MvPolynomial C ℂ)}
    (F : Matrix R R ℂ →ₗ[ℂ] Matrix C C ℂ) (c : ℤˣ)
    (hρ : ρ.ρ = weilDeriv ε' ∘ₗ F + (γ : ℂ) • (traceLinearMap R ℂ ℂ).smulRight 1)
    (h_exp : ∀ Y : unitaryLie (signMatrix ε),
      (f (expU Y) : Matrix C C ℂ) = c • F (NormedSpace.exp (c • (Y : Matrix R R ℂ)))) :
    IsDerivedAction (detTwist f γ) (polyVector ε') ρ := by
  -- Product rule for `det ^ γ` times `realWeil ∘ f` along `t ↦ expU (t • Y)`.
  intro Y P
  have h_one : expU ((0 : ℝ) • Y) = 1 := Subtype.ext (Units.ext (by simp))
  have h_det : HasDerivAt (fun t : ℝ ↦ (expU (t • Y) : Matrix R R ℂ).det) Y.val.trace 0 := by
    simpa using hasDerivAt_det_of_eq_one (by simp) (hasDerivAt_exp_smul_const Y.val (0 : ℝ))
  have h_zpow :
      HasDerivAt (fun t : ℝ ↦ (expU (t • Y) : Matrix R R ℂ).det ^ γ) (γ * Y.val.trace) 0 := by
    simpa [Function.comp_def] using (hasDerivAt_zpow γ _ (by simp)).comp 0 h_det
  -- The matrix of `f (expU (t • Y))` is `c • F (exp (t • c • Y))`, and `c * c = 1`.
  have h_f : HasDerivAt (fun t : ℝ ↦ (f (expU (t • Y)) : Matrix C C ℂ)) (F Y) 0 := by
    have h_curve : HasDerivAt (fun t : ℝ ↦ c • F (NormedSpace.exp (t • c • Y.val))) (F Y) 0 := by
      refine ((hasDerivAt_exp_smul_const (c • Y.val) 0).map_clm
        (.mk (c • F) (c • F).continuous_of_finiteDimensional)).congr_deriv ?_
      simp [smul_smul]
    simpa [h_exp, smul_comm c] using h_curve
  have h_weil : HasDerivAt (fun t : ℝ ↦ realWeil (f (expU (t • Y))) (polyVector ε' P))
      (polyVector ε' (weilDeriv ε' (F Y) P)) 0 :=
    hasDerivAt_realWeil (by rw [h_one, map_one]) h_f P
  exact (h_zpow.smul h_weil).congr_deriv (by simp [hρ, smul_smul])

/-- Let π = `detTwist f γ` be the representation of U(ε) on the Fock space in which g acts by
det(g)^γ · `realWeil` (f g), the Weil representation of U(ε′) pulled back along the homomorphism `f`
and twisted by the γ-th power of the determinant. Let `z` in U(ε) and its image `f z` in U(ε′) be
positive definite, with `f z` block diagonal for labels `d` of the variables, and let `P ≠ 0` be a
polynomial killed by ∂_i∂_j whenever `i` and `j` have the same label and opposite signs. Then the
matrix coefficient ⟨v_P, π(z) v_P⟩ at the Fock vector v_P = `polyVector ε' P` is a positive real
number. -/
lemma fockInner_detTwist_pos {κ : Sort*} (d : C → κ) {P : MvPolynomial C ℂ} {z : USign ε}
    (hP_ne : P ≠ 0) (hz_pos : (z : Matrix R R ℂ).PosDef) (hfz_pos : (f z : Matrix C C ℂ).PosDef)
    (h_block : ∀ i j : C, d i ≠ d j → (f z : Matrix C C ℂ) i j = 0)
    (h_harmonic : ∀ i j : C, d i = d j → ε' i ≠ ε' j → pderiv i (pderiv j P) = 0) :
    0 < fockInner (polyVector ε' P) (detTwist f γ z (polyVector ε' P)) := by
  -- The determinant of `z` is positive and of modulus one, so the twist `det z ^ γ` is `1`.
  have h_det : (z : Matrix R R ℂ).det = 1 := by
    simpa using Complex.eq_coe_norm_of_nonneg hz_pos.det_pos.le
  suffices h_pos : 0 < fockInner (polyVector ε' P) (realWeil (f z) (polyVector ε' P)) by
    simpa [h_det] using h_pos
  change 0 < fockMatrixCoeff (f z) P P
  rw [fockMatrixCoeff_eq_tauCeti]
  exact TauCeti.Fock.innerSL_polyVector_weilRep_polyVector_pos (d := PLift.up ∘ d)
    (toTauCetiUnitary (f z)) hfz_pos
    (fun i j hij ↦ h_block i j fun h ↦ hij (congrArg PLift.up h)) hP_ne
    (fun i j hij ↦ h_harmonic i j (congrArg PLift.down hij))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {η : ι → ℤˣ} (T : FockDualPair ε ε' ι)
  (π : USign ε →* fockSpace η →L[ℂ] fockSpace η)

/-! ### Oscillator pairs -/

/-- π is a strongly continuous representation of U(ε) on the Fock space with variables ι, which
preserves the form `New.Fock.fockInner` and has norm O(‖g‖ ^ |ι|). Its derivative on polynomials is
the row action `New.FockDualPair.oscRows` of the dual pair data `T` (a sign, two constants and a
bijection of R × C with ι), and ⟨v_P, π(z) v_P⟩ > 0 for z positive definite and P ≠ 0 satisfying
`New.FockDualPair.IsTermwiseHarmonic`. -/
structure _root_.New.OscillatorRep where
  /-- π is strongly continuous, preserves the positive definite hermitian form `fockInner`, and has
  norm O(‖g‖ ^ |ι|). -/
  unitary_rep : IsUnitaryRep (card ι) π fockInner
  /-- On the vectors v_P of polynomials P, the derivative of π is the action `oscRows` on the
  rows. -/
  derives : IsDerivedAction π (polyVector η) T.oscRows
  /-- ⟨v_P, π(z) v_P⟩ > 0 for z positive definite and P ≠ 0 satisfying `IsTermwiseHarmonic`: no
  monomial of P has two variables of one column from rows of opposite signs. -/
  inner_pos (P : MvPolynomial ι ℂ) (z : USign ε) (hP_ne : P ≠ 0)
    (hP_harmonic : T.IsTermwiseHarmonic P) (hz_pos : (z : Matrix R R ℂ).PosDef) :
    0 < fockInner (polyVector η P) (π z (polyVector η P))

/-- π of U(ε) and π′ of U(ε′) are commuting representations on one Fock space, each a
`New.OscillatorRep`. π acts on the rows, with the data `T`, whose sign is `T.globalSign` and whose
constant on the rows is `T.rowShift`, and π′ acts on the columns, with the data `T.swap`, whose
sign is `-T.globalSign` and whose constant on the rows is `T.columnShift`. -/
structure _root_.New.OscillatorPair (π' : USign ε' →* fockSpace η →L[ℂ] fockSpace η) extends
    OscillatorRep T π where
  /-- π' has the same properties for `T.swap`, the columns read as rows. -/
  column_rep : OscillatorRep T.swap π'
  /-- π and π' commute. -/
  commute (g : USign ε) (h : USign ε') : Commute (π g) (π' h)

/-! ### The left and right actions on matrices -/

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] {ε : R → ℤˣ}
  {ε' : C → ℤˣ}

/-- Let η be signs on the R × C matrix entries, and `weilDeriv η` the derivative of the Weil
representation on polynomials. It sends `E_ab ⊗ 1`, with `E_ab = single a b 1` a matrix unit in the
rows, to the sum over the columns `c` of the operators `glOp η (a, c) (b, c)`, that is, of the
images under `weilDeriv η` of the matrix units at ((a, c), (b, c)), so `glOp η i j` is A_i B_j. -/
lemma weilDeriv_single_kronecker_one (η : R × C → ℤˣ) (a b : R) :
    weilDeriv η (single a b 1 ⊗ₖ 1) = ∑ c : C, glOp η (a, c) (b, c) := by
  simp [weilDeriv, sum_prod_type, single_apply, ite_and, Matrix.one_apply]

/-- Let η be signs on the R × C matrix entries, and `weilDeriv η` the derivative of the Weil
representation on polynomials. It sends `1 ⊗ E_ab`, with `E_ab = single a b 1` a matrix unit in the
columns, to the sum over the rows `r` of the operators `glOp η (r, a) (r, b)`, that is, of the
images under `weilDeriv η` of the matrix units at ((r, a), (r, b)), so `glOp η i j` is A_i B_j. -/
lemma weilDeriv_one_kronecker_single (η : R × C → ℤˣ) (a b : C) :
    weilDeriv η (1 ⊗ₖ single a b 1) = ∑ r : R, glOp η (r, a) (r, b) := by
  simp [weilDeriv, sum_prod_type, single_apply, ite_and, Matrix.one_apply, mul_comm]

/-- For finite R, C with signs ε, ε′, let U(ε) act on R × C matrices by x ↦ hx (`pairHom ε ε'` at
(1, h)). On the Fock space with sign ε_r ε′_c at the entry (r, c), the representation π : h ↦ (det
h)^γ ω(x ↦ hx) (`detTwist`), with ω = `New.Fock.realWeil`, is a `New.OscillatorRep`, for the data
`New.FockDualPair.std` (sign 1, constants γ and γ′ + |R|): it is unitary, its derivative is the row
action of these data, and ⟨v_P, π(z) v_P⟩ > 0 for positive definite z and nonzero P satisfying
`IsTermwiseHarmonic`. -/
lemma oscillatorRep_detTwist_inr (γ γ' : ℤ) :
    OscillatorRep (FockDualPair.std ε ε' γ γ')
      (detTwist ((pairHom ε ε').comp (MonoidHom.inr (USign ε') (USign ε))) γ) := by
  refine ⟨isUnitaryRep_detTwist (fun {z} ↦ norm_pairHom_le ε ε' 1 z) (by
    simp only [continuous_U_iff_matrix, MonoidHom.comp_apply, MonoidHom.inr_apply, coe_pairHom]
    fun_prop [kroneckerMap]), ?_, ?_⟩
  · -- `Y` acts by `Y ⊗ 1`; compare the two actions on the matrix units.
    refine isDerivedAction_detTwist (kroneckerBilinear.flip 1) 1
      (ext_linearMap ℂ fun a b ↦ LinearMap.ext_ring <| LinearMap.ext fun Q ↦ ?_)
      (fun Y ↦ by simp [coe_pairHom, kroneckerBilinear])
    obtain rfl | h_ne := eq_or_ne a b <;>
      simp [kroneckerBilinear, weilDeriv_single_kronecker_one,
        oscRows, oscRowsUnit, smul_eq_C_mul, *]
  · -- `z ⊗ 1` is positive definite and keeps the columns.
    refine fun P z hP_ne hP hz_pos ↦ fockInner_detTwist_pos Prod.snd hP_ne hz_pos
      (by simpa [coe_pairHom] using hz_pos.kronecker (PosDef.one (n := C)))
      (fun i j hij ↦ by simp [coe_pairHom, one_apply_ne hij]) ?_
    rintro ⟨a, c⟩ ⟨b, -⟩ rfl h_sign
    exact hP a b c (by simpa [pairSign] using h_sign)

/-- For finite R, C with signs ε, ε′, let U(ε′) act on R × C matrices by x ↦ xg⁻¹ (`pairHom ε ε'` at
(g, 1)). On the Fock space with sign ε_r ε′_c at the entry (r, c), the representation
π : g ↦ (det g)^γ′ ω(x ↦ xg⁻¹) (`detTwist`), with ω = `New.Fock.realWeil`, is a `New.OscillatorRep`
for the data `New.FockDualPair.std` with rows and columns exchanged by `swap`: it is unitary, its
derivative is the column action with constant γ′ + |R|, and ⟨v_P, π(z) v_P⟩ > 0 for positive
definite z and nonzero P satisfying `IsTermwiseHarmonic` for the exchanged data. -/
lemma oscillatorRep_detTwist_inl (γ γ' : ℤ) :
    OscillatorRep (FockDualPair.std ε ε' γ γ').swap
      (detTwist ((pairHom ε ε').comp (MonoidHom.inl (USign ε') (USign ε))) γ') := by
  refine ⟨isUnitaryRep_detTwist (fun {z} ↦ (norm_pairHom_le ε ε' z 1).trans_eq (mul_comm _ _)) (by
    rw [continuous_U_iff_matrix]; simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, coe_pairHom,
      ← Matrix.coe_units_inv]
    fun_prop [kroneckerMap, Units.continuous_coe_inv]), ?_,
    fun P z hP_ne hP hz_pos ↦ ?_⟩
  · -- `Y` acts by `-(1 ⊗ Yᵀ)`; compare the two actions on the matrix units.
    refine isDerivedAction_detTwist
      (-kroneckerBilinear 1 ∘ₗ (transposeLinearEquiv C C ℂ ℂ).toLinearMap) (-1)
      (ext_linearMap ℂ fun a b ↦ LinearMap.ext_ring ?_) fun Y ↦ ?_
    · suffices h_unit : (FockDualPair.std ε ε' γ γ').swap.oscRows.E a b =
          -weilDeriv (pairSign 1 ε ε') (1 ⊗ₖ single b a 1) +
            (γ' : ℂ) • (single a b (1 : ℂ)).trace • 1 by
        simpa [GlModule.E, kroneckerBilinear] using h_unit
      rw [weilDeriv_one_kronecker_single, swap_oscRows_E]
      -- The commutation relations `canonical_commutation` shift `γ'` by `card R`.
      refine LinearMap.ext fun Q ↦ ?_
      obtain rfl | h_ne := eq_or_ne a b <;>
        simp [glOp, add_comm, smul_eq_C_mul, Finset.sum_add_distrib,
          canonical_commutation, *]
    · simp [coe_pairHom, exp_neg, kroneckerBilinear]
  · -- `1 ⊗ z⁻¹ᵀ` is positive definite and keeps the rows.
    refine fockInner_detTwist_pos Prod.fst hP_ne hz_pos ?_ (fun i j hij ↦ ?_) ?_
    · simpa [coe_pairHom] using (PosDef.one (n := R)).kronecker hz_pos.inv.transpose
    · simp [coe_pairHom, one_apply_ne hij]
    · rintro ⟨r, a⟩ ⟨-, b⟩ rfl h_sign
      exact hP a b r (by simpa [pairSign] using h_sign)

/-- For finite R, C with signs ε, ε′, consider the Fock space of R × C matrices, with sign ε_r ε′_c
at the entry (r, c). The representations h ↦ (det h)^γ ω(x ↦ hx) of U(ε) and g ↦ (det g)^γ′
ω(x ↦ xg⁻¹) of U(ε′) (`detTwist` along `pairHom ε ε'`), with ω = `New.Fock.realWeil`, form a
`New.OscillatorPair`. That is, they commute, and each is a `New.OscillatorRep`: the first for the
data below, the second for their `swap` (rows and columns exchanged). The data are
`New.FockDualPair.std` (sign 1, constants γ and γ′ + |R|). For this data E_ab acts on the rows by
∑_c raiseOp(a,c) lowerOp(b,c) + γ δ_ab and on the columns by −∑_r raiseOp(r,b) lowerOp(r,a) + γ′
δ_ab. -/
lemma oscillatorPair_detTwist {γ γ' : ℤ} :
    OscillatorPair (FockDualPair.std ε ε' γ γ')
      (detTwist ((pairHom ε ε').comp (MonoidHom.inr (USign ε') (USign ε))) γ)
      (detTwist ((pairHom ε ε').comp (MonoidHom.inl (USign ε') (USign ε))) γ') := by
  refine ⟨oscillatorRep_detTwist_inr γ γ', oscillatorRep_detTwist_inl γ γ', fun h g ↦ ?_⟩
  have h_comm : ((1, h) : USign ε' × USign ε) * (g, 1) = (g, 1) * (1, h) := by simp
  simp [commute_iff_eq, mul_comm, ← map_mul, smul_smul, h_comm]

/-- Let R, C be finite and g a complex R × R matrix. The `principalMinor` (determinant of the
principal submatrix) of `g ⊗ₖ 1` on the indices in R × C satisfying `p` is the product over the
columns `c` of the principal minors of `g` on the rows `r` with `p (r, c)`. -/
lemma principalMinor_kronecker_one (g : Matrix R R ℂ) (p : R × C → Prop) [DecidablePred p] :
    principalMinor (g ⊗ₖ 1) p = ∏ c : C, principalMinor g fun r : R ↦ p (r, c) := by
  -- `g ⊗ₖ 1` is block diagonal with all blocks equal to `g`; swap the two indices.
  rw [kronecker_one, ← principalMinor_submatrix (Equiv.prodComm C R)]
  exact principalMinor_blockDiagonal _ _

end New.Fock
