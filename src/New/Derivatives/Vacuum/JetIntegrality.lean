module

public import New.Derivatives.FormalGroup.Resolution
public import New.Derivatives.Vacuum.IntegralVacuum
public import Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
import Lib.CM.Integrality.IsogenyIntegrality
import New.UpperBound.Seesaw.AdmissibleCalculus
import TauCeti.RingTheory.MvPowerSeries.LogDerivJet
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Integrality of jets of theta products and stability of standard data

This file proves two facts. Let `μ_i` be linear forms that are `d` times integral forms, and let `y`
be the parameter described below. Then the derivatives at `0` of a product of series `θ(μ_i z)`,
times an integral series in the `y(μ_i z)`, are integral.
Standard data of level `δ` are stable under the Heisenberg operators of finite points that `δ`
makes integral above `p`, and under the Weil operators of finite points that are integral above
`p`. An element of `ℂ_[p]` is integral if its norm is at most `1`.

* `MvPolynomial.jetPairing`: the pairing `(Q(∂) F)(0)` of a polynomial `Q` with a power series `F`.
* `New.taylorVia ιₚ C.θ`: the Taylor series at `0` of the function `θ` of the CM lattice `C`, with
  coefficients sent to `ℂ_[p]` by `ιₚ`; and `New.linearSeries c`, the linear form `∑ c_x z_x`.
* `New.CMLattice.multiSeriesRing`: the integral power series in the `y(μ_i z)`, where the parameter
  `y` is the Taylor series of `C.translatedY`.
* `New.Parameters.integralAfter δ S`: the finite adelic vectors `x` with `δ x` integral at the
  places in `S`.
* `New.Parameters.standardData V δ`: the module over `New.embValRing` spanned by the translates of
  the integral vacuum by the points that `δ` makes integral above `p`.

## Main definitions and results

* `New.CMLattice.norm_jet_thetaProd_pow_mul_le_one`: integrality of the jets of products of copies
  of `θ(μ_i z)` times an integral series in the `y(μ_i z)`.
* `New.Parameters.finHeisenbergOp_mem_standardData`: standard data of level `δ` are stable under the
  Heisenberg operators of finite points that `δ` makes integral above `p`.
* `New.Parameters.omega_mem_standardData`: they are stable under the Weil operators of finite
  points integral above `p`.
-/

@[expose] public section

/-! ## Integrality of the derivatives of products of copies of `θ` -/

section ProductJetIntegrality

open MvPolynomial (jetPairing)
open MvPowerSeries

namespace New

namespace CMLattice

variable {p : ℕ} [Fact p.Prime] {I X : Type} [Fintype I] [Fintype X]
  {d : ℕ} (C : CMLattice d) [PadicPlace p]

/-- Let `C` be a CM lattice for a prime `d ≡ 7` modulo `8`, with `2`-torsion point `t`, and fix a
`p`-adic place `ιₚ` of `ℂ`. Let `θ` be the twisted translate of the sigma function of `C` by `t`,
normalised to `θ(0) = 1`, and let `g = -log θ` (`negLogTheta`), a power series over `ℂ_[p]`. Let `y`
be the Taylor series at `0`, read in `ℂ_[p]` through `ιₚ`, of the function `C.translatedY`. Then
`d g''` lies in `integralSeriesRing`, the ring of power series in `y` with coefficients of norm at
most `1`. -/
lemma smul_derivative_derivative_negLogTheta_mem [PrimeSevenModEight d] :
    (d : ℂ_[p]) • PowerSeries.derivative (PowerSeries.derivative C.negLogTheta) ∈
      C.integralSeriesRing := by
  -- Multiplication by `√-d` maps the lattice to itself, so `√-d` is integral.
  have h_sqrt : ‖ιₚ (.I * √d)‖ ≤ 1 :=
    C.norm_le_one_of_mapsTo_lattice (C.mul_mem_of_quadInt (I_mul_sqrt_mem_quadInt d))
  have hd : (d : ℂ_[p]) = -ιₚ (.I * √d) * ιₚ (.I * √d) := by
    rw [neg_mul, ← sq, map_I_mul_sqrt_sq, neg_neg]
  have h_const : ‖(d : ℂ_[p]) * (2 * PowerSeries.coeff 2 C.negLogTheta)‖ ≤ 1 := by
    rw [hd, mul_assoc, norm_mul, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) h_sqrt).trans
      C.norm_sqrt_mul_coeff_two_negLogTheta_le_one
  have h_eq : (d : ℂ_[p]) •
      PowerSeries.derivative (PowerSeries.derivative C.negLogTheta) =
        ((d : ℂ_[p]) * (2 * PowerSeries.coeff 2 C.negLogTheta)) • (1 : PowerSeries ℂ_[p]) +
          (d : ℂ_[p]) • taylorVia ιₚ C.translatedX := by
    simp [derivative_derivative_negLogTheta, PowerSeries.smul_eq_C_mul]
  rw [h_eq]
  exact add_mem (C.isSeriesGenerator_translatedY.smul_mem h_const (one_mem _))
    (C.isSeriesGenerator_translatedY.smul_mem (IsUltrametricDist.norm_natCast_le_one _ d)
      C.taylorVia_translatedX_mem_integralSeriesRing)

/-- Let `C` be a CM lattice for a prime `d ≡ 7` modulo `8`, with `2`-torsion point `t`. Let `θ` and
`y` be the Taylor series at `0`, read in `ℂ_[p]` through `ιₚ`, of `C.θ` and of `C.translatedY`. Let
the linear forms `μ_i = d ν_i` be `d` times forms `ν_i` with integral coefficients, and let `H` be
an integral series in the `y(μ_i z)`. If `φ : R →+* ℂ_[p]` has integral values, then the jet
`(φ(Q)(∂) F)(0)` of `F = (∏ θ(μ_i z) ^ m i) ^ N * H` is integral for every polynomial `Q` over
`R`. -/
lemma norm_jet_thetaProd_pow_mul_le_one [PrimeSevenModEight d] {ν : I → X → ℂ_[p]}
    (hν : ∀ (i : I) (x : X), ‖ν i x‖ ≤ 1) (m : I → ℕ) (N : ℕ)
    {H : MvPowerSeries X ℂ_[p]} (hH : H ∈ C.multiSeriesRing ((d : ℂ_[p]) • ν))
    {R : Type} [CommRing R] {φ : R →+* ℂ_[p]} (hφ : ∀ a : R, ‖φ a‖ ≤ 1) (Q : MvPolynomial X R) :
    ‖jetPairing (Q.map φ) (C.thetaProd ((d : ℂ_[p]) • ν) m ^ N * H)‖ ≤ 1 := by
  have hy : PowerSeries.HasSubst (taylorVia ιₚ C.translatedY) :=
    .of_constantCoeff_zero' C.isSeriesGenerator_translatedY.constantCoeff_eq_zero
  obtain ⟨Y, hY⟩ := C.mem_integralSeriesRing.1
    (C.derivative_mem_integralSeriesRing C.isSeriesGenerator_translatedY.generator_mem)
  obtain ⟨G, hG⟩ := C.mem_integralSeriesRing.1
    (neg_mem C.smul_derivative_derivative_negLogTheta_mem)
  obtain ⟨H₀, rfl⟩ := C.mem_multiSeriesRing_iff.1 hH
  have hmem := TauCeti.jetPairing_map_prod_pow_mul_subst_mem
    (R := valRingCp p) (S := ℂ_[p]) (A := (⊥ : Subalgebra (valRingCp p) ℂ_[p]))
    (b := fun i ↦ linearSeries (((d : ℂ_[p]) • ν) i))
    (y := taylorVia ιₚ C.translatedY) (f := taylorVia ιₚ C.θ)
    (g := -PowerSeries.derivative C.negLogTheta)
    (Y := Y) (G := G) (d := (d : valRingCp p)) (c := fun x i ↦ ⟨ν i x, hν i x⟩)
    hy (fun i ↦ hasSubst_linearSeries _)
    (by
      rw [hY, PowerSeries.subst_def, PowerSeries.subst_def,
        ← substAlgHom_apply (R := valRingCp p) hy.const Y,
        substAlgHom_apply_eq_subst_map (R := valRingCp p) hy.const Y]
      rfl)
    (by rw [derivative_taylorVia_theta]; ring)
    (by
      rw [show (d : valRingCp p) • PowerSeries.derivative (-PowerSeries.derivative C.negLogTheta) =
        -((d : ℂ_[p]) • PowerSeries.derivative (PowerSeries.derivative C.negLogTheta)) by
          rw [map_neg, smul_neg]; rfl,
        hG, PowerSeries.subst_def, PowerSeries.subst_def,
        ← substAlgHom_apply (R := valRingCp p) hy.const G,
        substAlgHom_apply_eq_subst_map (R := valRingCp p) hy.const G]
      rfl)
    (fun x i ↦ by
      rw [pderiv_linearSeries, IsScalarTower.algebraMap_apply (valRingCp p) ℂ_[p]]
      rfl)
    (fun i ↦ by rw [C.constantCoeff_translatedY_subst_linearSeries]; exact zero_mem _)
    (fun i ↦ by
      simp [PowerSeries.constantCoeff_subst_of_constantCoeff_zero, constantCoeff_linearSeries])
    (fun i ↦ by
      -- The constant term of `g'` is the coefficient of `z` in `g`, which vanishes.
      rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_linearSeries _),
        map_neg, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
        coeff_one_negLogTheta]
      simp)
    (Q.map (φ.codRestrict (valRingCp p) hφ)) (fun i ↦ m i * N) H₀
  obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hmem
  have hQ : (Q.map (φ.codRestrict (valRingCp p) hφ)).map (algebraMap (valRingCp p) ℂ_[p]) =
      Q.map φ := by
    rw [MvPolynomial.map_map]; rfl
  have hθ : (∏ i, (taylorVia ιₚ C.θ).subst (linearSeries (((d : ℂ_[p]) • ν) i)) ^ (m i * N)) =
      C.thetaProd ((d : ℂ_[p]) • ν) m ^ N := by
    simp [thetaProd, Finset.prod_pow, pow_mul]
  have hH₀ : H₀.subst (fun i ↦ (taylorVia ιₚ C.translatedY).subst
      (linearSeries (((d : ℂ_[p]) • ν) i))) = (seriesToCp H₀).subst
      (fun i ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (((d : ℂ_[p]) • ν) i))) := by
    rw [← substAlgHom_apply (C.hasSubst_translatedY_subst _),
      substAlgHom_apply_eq_subst_map (C.hasSubst_translatedY_subst _)]
    rfl
  rw [hQ, hθ, hH₀] at hr
  exact hr ▸ r.property

end CMLattice

end New

end ProductJetIntegrality

/-! ## Stability of standard data -/

namespace New.Parameters

open Finset Complex Matrix Space Submodule NumberField

variable {P : Parameters} {s : ℕ} {n : Type} {δ : 𝓞 P.K}

/-- The standard lattice `Ôⁿ` is contained in `integralAfter δ S`: its vectors stay integral at the
places of `S` after multiplication by the integer `δ`. -/
lemma integralAfter.stdLattice_le {S : FinPlace (P.E s) → Prop} :
    stdLattice (P.E s) n ≤ integralAfter δ S := by
  intro x hx i w _
  exact mem_Ô.1 (mul_mem (coe_mem_Ô (algebraMap (𝓞 P.K) (𝓞 (P.E s)) δ)) (hx i)) w

variable [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} {p : ℕ} {f : 𝒮 V}

/-- Let `g` be a finite unitary point in `integralAbove n p`, that is, integral at the places above
`p`. If `δ x` is integral above `p`, then so is `δ g x`. -/
lemma mulVec_mem_integralAfter {g : Gf (P.E s) n} (hg : g ∈ integralAbove n p)
    {x : n → 𝔸f (P.E s)} (hx : x ∈ integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal) :
    (g : Matrix n n (𝔸f (P.E s))) *ᵥ x ∈
      integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal := by
  -- Scalar multiplication by δ commutes with the matrix action, so apply box invariance to δ x.
  let a : 𝔸f (P.E s) := algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.K (P.E s) δ)
  have h_box (y : n → 𝔸f (P.E s)) : y ∈ integralAfter δ (fun w ↦ ↑p ∈ w.asIdeal) ↔
      a • y ∈ integralBox n {w : FinPlace (P.E s) | ↑p ∈ w.asIdeal} := by
    simp only [mem_integralBox, idem_mul_mem_Ô]
    rfl
  rw [h_box, ← mulVec_smul, Gf.mulVec_mem_integralBox g hg]
  exact (h_box x).mp hx

variable [Fact p.Prime] [PadicPlace p]

/-- Standard data are a submodule of the space `𝒮 V` of the Weil representation of the hermitian
space `V` over `embValRing`, the ring of complex numbers whose image under `ιₚ` has norm at most
`1`. So they are stable under multiplication by such numbers. -/
lemma smul_mem_standardData_of_norm_le_one {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1)
    (hf : f ∈ standardData V δ) : c • f ∈ standardData V δ :=
  smul_mem _ (⟨c, hc⟩ : embValRing) hf

/-- Let `V` be a hermitian space over the cyclotomic extension `P.E s` of the imaginary quadratic
field `P.K`, and let `δ` be an integer of `P.K`. The integral vacuum `intVacuum V` is the vacuum
vector of `𝒮 V` times the power `vacuumScale ^ card n` of a fixed nonzero scalar. Its translate by
the Heisenberg operator of a finite adelic vector `x` with `δ x` integral above `p` is one of the
generators of the standard data of level `δ`. -/
lemma finHeisenbergOp_intVacuum_mem_standardData {x : n → 𝔸f (P.E s)}
    (hx : x ∈ integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal) :
    V.finHeisenbergOp x (intVacuum V) ∈ standardData V δ :=
  subset_span ⟨x, hx, rfl⟩

/-- Continuous linear operators preserving the generators preserve standard data. -/
lemma map_mem_standardData {T : 𝒮 V →L[ℂ] 𝒮 V}
    (hT : ∀ x ∈ integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal,
      T (V.finHeisenbergOp x (intVacuum V)) ∈ standardData V δ)
    (hf : f ∈ standardData V δ) : T f ∈ standardData V δ := by
  refine (span_le (p := (standardData V δ).comap (T.toLinearMap.restrictScalars embValRing))).2
    ?_ hf
  rintro _ ⟨x, hx, rfl⟩
  exact hT x hx

/-- The standard data `standardData V δ` are the span of the translates of the integral vacuum by
the points that `δ` makes integral above `p`. The integral vacuum is the vacuum of `𝒮 V` times
`vacuumScale ^ card n`. These data are stable under the Heisenberg operator `V.finHeisenbergOp x` of
a finite adelic vector `x` such that `δ x` is integral at the places above `p`. -/
lemma finHeisenbergOp_mem_standardData {x : n → 𝔸f (P.E s)}
    (hx : x ∈ integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal)
    (hf : f ∈ standardData V δ) : V.finHeisenbergOp x f ∈ standardData V δ := by
  refine map_mem_standardData (fun y hy ↦ ?_) hf
  -- The operators of `x` and `y` compose to that of `x + y` up to a root of unity.
  rw [finHeisenbergOp_finHeisenbergOp]
  exact smul_mem_standardData_of_norm_le_one (norm_map_selfDualAddChar ιₚ _).le
    (finHeisenbergOp_intVacuum_mem_standardData (add_mem hx hy))

/-- The Weil operator `ω(1, g)` takes the translate by `x` of the integral vacuum `intVacuum V` to
`(finMultiplier g⁻¹)⁻¹` times the translate by `g x` of the sum of the translates of the integral
vacuum by the `g y`, where `y` runs over integral vectors modulo those that `g` keeps integral. Here
`finMultiplier` is the finite part of the scalar factor `weilMultiplier` in the definition of the
Weil operators. -/
lemma omega_finHeisenbergOp_intVacuum (g : Gf (P.E s) n) (x : n → 𝔸f (P.E s)) :
    let M : Matrix n n (𝔸f (P.E s)) := g
    V.ω (1, g) (V.finHeisenbergOp x (intVacuum V)) =
      (finMultiplier g⁻¹)⁻¹ • V.finHeisenbergOp (M *ᵥ x)
        (∑ᶠ y : stdLattice (P.E s) n ⧸ stdLattice.keptBy g,
          V.finHeisenbergOp (M *ᵥ y.out.val) (intVacuum V)) := by
  simp [← finMultiplier_div_norm_sq, intVacuum, omega_vacElem_sum, ← smul_finsum,
    smul_comm (P.vacuumScale s ^ Fintype.card n)]

/-- Standard data of level `δ` are stable under the Weil operator `ω(1, g)` of a finite unitary
point `g` in `integralAbove n p`. -/
lemma omega_mem_standardData {g : Gf (P.E s) n} (hg : g ∈ integralAbove n p)
    (hf : f ∈ standardData V δ) : V.ω (1, g) f ∈ standardData V δ := by
  refine map_mem_standardData (fun x hx ↦ ?_) hf
  -- The image is a multiple of the translate by `g x` of a sum of translates of the vacuum by the
  -- `g y`, with `y` integral. The factor is a unit, as `g⁻¹` is integral above `p` too.
  have h_unit : ‖ιₚ (finMultiplier g⁻¹)⁻¹‖ = 1 := by
    simp [norm_finMultiplier_eq_one (inv_mem hg)]
  rw [omega_finHeisenbergOp_intVacuum]
  refine smul_mem_standardData_of_norm_le_one h_unit.le
    (finHeisenbergOp_mem_standardData (mulVec_mem_integralAfter hg hx) ?_)
  exact finsum_induction (· ∈ standardData V δ) (zero_mem _) (fun _ _ ↦ add_mem) fun y ↦
    finHeisenbergOp_intVacuum_mem_standardData
      (mulVec_mem_integralAfter hg (integralAfter.stdLattice_le y.out.property))

end New.Parameters
