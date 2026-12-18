module

import TauCeti.NumberTheory.Padics.DerivativeGrowth
import TauCeti.RingTheory.MvPowerSeries.MonomialSelection
import TauCeti.RingTheory.PowerSeries.MaxDerivNorm
public import Lib.CM.FormalGroup.FormalParameter
import Lib.General.Algebra.SeriesBounds
import New.Derivatives.FormalGroup.ThetaProducts

/-!
# Derivatives of integral expansions

* `New.exists_monomial_max_norm_coeff`: among the integral series in the `f i`, times a fixed
  series, a monomial of degree at most `|α|` has the largest coefficient at `α`.
* `New.CMLattice.katz_divisibility_limit`: for every `n` some `g ∈ 𝒪[[y]]` has `v(g⁽ⁿ⁾(0)) ≤ γ_p n`,
  where `γ_p = 1 / (p - 1) - ρ_p`.

The least valuation of `g⁽ⁿ⁾(0)` is superadditive in `n`, by the integrality of the group law, and
the formal parameter bounds it when `n` is a power of `q_p`. We work with absolute values, so that
least valuations become greatest norms and sums become products.

## Notation

* `d` is a prime congruent to `7` mod `8` (`PrimeSevenModEight d`), and a ring homomorphism
  `ιₚ : ℂ →+* ℂ_[p]` is fixed (`PadicPlace p`).
* `C : CMLattice d` is a lattice `Λ` stable under the integers of `ℚ(√-d)`, with a point `t` of
  order two modulo `Λ` and a square root `a₁` of `12 ℘(t)`.
* `y = taylorVia ιₚ C.translatedY` is the Taylor series at `0` of
  `(℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`, carried to `ℂ_p` by the chosen map `ιₚ : ℂ →+* ℂ_[p]`.
* `C.integralSeriesRing` is `𝒪[[y]]`, the power series in `y` over the valuation ring `𝒪` of `ℂ_p`.
* `primeNorm d p` is `q_p`, the norm of a prime of `ℚ(√-d)` above `p`, and `varpiValuation d p` is
  `ρ_p = 1 / (e (q_p - 1))`, with `e` the ramification index; `gammaPrime d p` is the rate
  `γ_p = 1 / (p - 1) - ρ_p`.

## Relation to the literature

At inert primes the rate `γ_p` is that of N. M. Katz, Divisibilities, congruences, and Cartier
duality, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 28 (1981) 667–678, Main Theorem 3.11 I (p. 672),
applied in §IV (pp. 675–677). There `p` is a prime, `q = p²`, and `f` is a
function on a Lubin–Tate formal group of height two over the integers of a finite extension of ℚ_p,
with `[p](X) = pX + αX^q`, such that the sum of the translates `f(X + λ)` over the `q` roots `λ` of
`[p]` vanishes; then the expansion coefficients `c(n) = Dⁿ f(0)`, `D` the invariant derivation,
satisfy `ord_p c(n) ≥ ⌊n p / (p² - 1)⌋`. In §IV (`p ≥ 5` inert in an imaginary quadratic field) this
is applied to Weierstrass functions of a CM elliptic curve, whose coefficients are given by
Bernoulli–Hurwitz numbers. For an inert prime, `e = 1` and `q_p = p²`, so
`γ_p = 1 / (p - 1) - 1 / (p² - 1) = p / (p² - 1)` is Katz's rate. The bound here goes the other way:
`New.CMLattice.katz_divisibility_limit` gives, for each `n`, an integral series in `y` whose `n`-th
derivative has valuation at most `γ_p n`, so no better rate holds for all of `𝒪[[y]]`; no difference
equation is imposed, `d` is a prime congruent to `7` mod `8`, and `p` need not be inert.
-/

@[expose] public section

section LargestCoefficient

open Finset MvPowerSeries IsUltrametricDist Finsupp

namespace New

variable {p : ℕ} [Fact p.Prime] {I X : Type}

/-- For an integral series `G : MvPowerSeries I (valRingCp p)`, some monomial `∏ i, f i ^ e i`
with `e.degree ≤ α.degree` has at least as large an `α`-th coefficient norm after multiplying by
`s` as `(seriesToCp G).subst f * s`. -/
private lemma exists_monomial_norm_coeff_subst_seriesToCp_mul_le [Fintype I]
    {f : I → MvPowerSeries X ℂ_[p]} (hf : HasSubst f) (G : MvPowerSeries I (valRingCp p))
    (s : MvPowerSeries X ℂ_[p]) (α : X →₀ ℕ) :
    ∃ e : I →₀ ℕ, e.degree ≤ α.degree ∧
      ‖coeff α ((seriesToCp G).subst f * s)‖ ≤ ‖coeff α ((∏ i : I, f i ^ e i) * s)‖ := by
  simpa only [substAlgHom_apply, Finsupp.prod_pow] using
    MvPowerSeries.exists_monomial_norm_coeff_subst_mul_le hf
      (fun i ↦ (hf.const_coeff i).eq_zero) (seriesToCp G) s α fun d _ ↦ by
        rw [seriesToCp, MvPowerSeries.coeff_map]
        exact mem_valRingCp.1 (coeff d G).property

/-- Let the `f i` be finitely many series over `ℂ_p` without constant term (`HasSubst f`), and let
`s` be a series. There is a monomial `∏ f i ^ m i` with `|m| ≤ |α|` such that the coefficient at `α`
of `(∏ f i ^ m i) * s` is at least as large in norm as that of `G(f) * s`, for every series `G` over
the valuation ring of `ℂ_p`; `seriesToCp G` is `G` read over `ℂ_p`. -/
lemma exists_monomial_max_norm_coeff [Fintype I] {f : I → MvPowerSeries X ℂ_[p]}
    (hf : HasSubst f) (s : MvPowerSeries X ℂ_[p]) (α : X →₀ ℕ) :
    ∃ m : I →₀ ℕ, m.degree ≤ α.degree ∧ ∀ G : MvPowerSeries I (valRingCp p),
      ‖coeff α ((seriesToCp G).subst f * s)‖ ≤ ‖coeff α ((∏ i : I, f i ^ m i) * s)‖ := by
  -- Only the monomials of degree at most `|α|` contribute to the coefficient at `α`. Take the one
  -- with the largest contribution; integral combinations are no larger (ultrametric inequality).
  obtain ⟨m, hm_deg, hm_max⟩ := Set.exists_max_image {d : I →₀ ℕ | d.degree ≤ α.degree}
    (fun d ↦ ‖coeff α ((∏ i, f i ^ d i) * s)‖) (finite_of_degree_le _) ⟨0, by simp⟩
  refine ⟨m, hm_deg, fun G ↦ ?_⟩
  obtain ⟨e, he, h_bound⟩ := exists_monomial_norm_coeff_subst_seriesToCp_mul_le hf G s α
  exact h_bound.trans (hm_max e he)

end New

end LargestCoefficient

open Nat PowerSeries

namespace New

variable {p : ℕ} [Fact p.Prime]

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p] [PrimeSevenModEight d]

/-- Let `π_p` be `√-d` if `p = d` and `p` otherwise, and let `piPrimeInt d` be its image under the
map `ιₚ : ℂ →+* ℂ_[p]` of `PadicPlace p`, an integer of norm less than `1`. An integer of `ℂ_p`
that is `1` modulo `piPrimeInt d` has norm `1`. -/
lemma norm_eq_one_of_piPrimeInt_dvd_sub_one {x : valRingCp p} (hx : piPrimeInt d ∣ x - 1) :
    ‖(x : ℂ_[p])‖ = 1 :=
  TauCeti.norm_eq_one_of_norm_one_sub_lt_one <| by
    simpa [norm_sub_rev] using (valRingCp.dvd_iff_norm_le.1 hx).trans_lt (norm_piPrime_lt_one d)

/-- The maximum derivative norms of `y = taylorVia ιₚ C.translatedY` are submultiplicative,
because the formal group addition law in the coordinate `y` has integral coefficients. -/
private lemma submultiplicative_maxDerivNorm :
    Submultiplicative (PowerSeries.maxDerivNorm (taylorVia ιₚ C.translatedY : ℂ_[p]⟦X⟧)) := by
  obtain ⟨G, hadd⟩ := C.exists_translatedY_add (p := p)
  exact fun m n ↦ (taylorVia ιₚ C.translatedY).maxDerivNorm_add_le
    C.isSeriesGenerator_translatedY.constantCoeff_eq_zero _
    (fun e ↦ (G.coeff e).property) hadd m n

/-- The maximum `n`-th derivative norm `(taylorVia ιₚ C.translatedY).maxDerivNorm n` is at least
`(p ^ (-γ_p)) ^ n`, obtained from the scaled formal parameter at powers of `primeNorm d p` and
submultiplicativity. -/
private lemma pow_le_maxDerivNorm (n : ℕ) :
    ((p : ℝ) ^ (-gammaPrime d p)) ^ n ≤
      (taylorVia ιₚ C.translatedY : ℂ_[p]⟦X⟧).maxDerivNorm n := by
  let y : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedY
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  -- Take `ϖ` of valuation `ρ_p`. The series `Y(z) = C.formalParam(ϖ z) / ϖ` is integral, and its
  -- coefficient of `z ^ (q ^ j)` is `1` modulo `piPrimeInt d`, hence a unit.
  obtain ⟨ϖ, Y, hϖ, h_scale, -, h_coeff⟩ := C.exists_scaled_formalParam (p := p)
  obtain ⟨e, he, hqe⟩ := exists_primeNorm_eq_pow d p
  have hϖ₀ : ϖ ≠ 0 := norm_pos_iff.1 (hϖ.trans_gt (Real.rpow_pos_of_pos hp _))
  have hcoeff (j : ℕ) : ‖ϖ‖ ≤ ‖(C.formalParam.rescale ϖ).coeff (p ^ (e * j))‖ := by
    have h_dvd : piPrimeInt d ∣ coeff (p ^ (e * j)) Y - 1 := by
      have h := h_coeff (p ^ (e * j))
      rwa [ite_eq_left (⟨j, by rw [pow_mul, hqe]⟩ : ∃ i, p ^ (e * j) = primeNorm d p ^ i)] at h
    rw [h_scale, coeff_smul, coeff_seriesToCp, smul_eq_mul, norm_mul,
      norm_eq_one_of_piPrimeInt_dvd_sub_one h_dvd, mul_one]
  -- Since `C.formalParam ∈ C.integralSeriesRing`, its derivative norms lie below `y.maxDerivNorm`.
  obtain ⟨F, hF⟩ := C.mem_integralSeriesRing.1 C.isSeriesGenerator_formalParam.generator_mem
  have hderiv (j : ℕ) :
      ‖((p ^ (e * j))! : ℂ_[p]) * C.formalParam.coeff (p ^ (e * j))‖ ≤
        y.maxDerivNorm (p ^ (e * j)) := by
    rw [hF]
    exact y.norm_factorial_mul_coeff_subst_le_maxDerivNorm
      C.isSeriesGenerator_translatedY.constantCoeff_eq_zero _ _
      fun k _ ↦ mem_range_seriesToCp.1 ⟨F, rfl⟩ k
  have hrate : (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) / ‖ϖ‖ = (p : ℝ) ^ (-gammaPrime d p) := by
    rw [hϖ, ← Real.rpow_sub hp, gammaPrime]
    congr 1
    ring
  rw [← hrate]
  exact C.submultiplicative_maxDerivNorm.pow_le_of_padic_rescale_coeff p C.formalParam hϖ₀
    (Nat.pos_of_ne_zero he) hcoeff hderiv n

/-- The limit on Katz's divisibility of derivatives: no divisibility better than the rate `γ_p`
holds for all series.

For every `n` there is `f` in `C.integralSeriesRing`, the power series in `y` over the valuation
ring of `ℂ_p`, whose derivative `f⁽ⁿ⁾(0) = n! · coeff n f` has norm at least `p ^ (-n γ_p)`. -/
lemma katz_divisibility_limit (n : ℕ) : ∃ f ∈ C.integralSeriesRing (p := p),
    ((p : ℝ) ^ (-gammaPrime d p)) ^ n ≤ ‖n ! * coeff n f‖ := by
  obtain ⟨i, -, hi⟩ := (taylorVia ιₚ C.translatedY : ℂ_[p]⟦X⟧).exists_maxDerivNorm_eq n
  exact ⟨taylorVia ιₚ C.translatedY ^ i,
    pow_mem C.isSeriesGenerator_translatedY.generator_mem i,
    (C.pow_le_maxDerivNorm n).trans hi.le⟩

end CMLattice

end New
