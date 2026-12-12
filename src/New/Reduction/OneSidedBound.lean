module

public import Statements
public import New.Reduction.Data.AdmissibleData
import New.Reduction.Data.Existence
import New.Reduction.Data.Magnitudes
import New.Reduction.MainInequality
import New.Reduction.Zeros.Criterion
import New.Reduction.Zeros.PrimeNumberTheorem
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.ZeroReflection -- shake: keep (`New.Main` uses it)
import TauCeti.Data.Nat.ModEq
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.IntegerEstimate
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TwoCutoffs

/-!
# The one-sided bound, and the theorem in half-plane form

For `0 < δ < 1/100` and all sufficiently large integers `x`, the admissible data give
`x ^ (δ / 6) - 1 ≤ log x₁`, `log b ≤ x ^ δ + 1` and `√x ≤ m`. The term `log⁶ b / m` in the
main inequality gives the exponent `-1/2 + 6 δ`. At the second cutoff `x₁`, the prime number
theorem bounds both remainders by any inverse power of `log x₁`. Together these estimates give
`R_{q₀}(x) ≤ (64 φ(q₀) + 3) x ^ (-1/2 + 6 δ)`.

Given `ε > 0`, choose `0 < δ < 1/100` with `6 δ ≤ ε`.
For real `y ≥ 1`, compare `R_{q₀}(y)` with `R_{q₀}(⌈y⌉)`, allowing an error of `1 / y`.
Since `-1 ≤ -1/2 + 6 δ ≤ 0`, rounding up adds one to the coefficient. This gives
`R_{q₀}(y) ≤ (64 φ(q₀) + 4) y ^ (-1/2 + ε)` for all large real `y`. The one-sided criterion
then gives non-vanishing of Dirichlet `L`-functions in `re s > 1/2`, with the pole of the
principal character at `s = 1` excluded.

Notions from other files:
* `Parameters`: a multiple `q₀ = P.q₀` of `18480` and a prime `d = P.d ≡ q₀ / 2 - 1` modulo `q₀`.
* `primeRemainder d q x`: the remainder `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - c_q`.
  Here `λ(n) = Λ(n) (1 - chiK d n)` for `n ≡ 1` modulo `q` and `0` otherwise, with `chiK d` the
  Legendre symbol modulo `d`; for odd `d` prime to `q`, `c_q` is the constant with `R_q(x) → 0`.
* `Data P`: admissible data, among them the scales `x`, `x₁`, `b`, `a = x b`, the number of lifts
  `m` and two finite sets of places of a number field, `Φ_a = D.aPlaces` and `Φ_b = D.bPlaces`.
-/

@[expose] public section

open DirichletCharacter Filter Finset Real ZMod

namespace New

/-- Let `q₀ = P.q₀` and `d = P.d` be the modulus and the prime of the parameters `P`. Let
`R_q(y) = primeRemainder d q y = ∑_{n ≤ y} λ(n) (1/n - 1/y) - log y / φ(q) - c_q`. Admissible data
`D` for `P` include scales `x = D.x`, `x₁ = D.x₁` and `b` (`D.logB = log b`) with
`(log b) ^ 100 ≤ x`, `x ^ 1000 ≤ x₁`, `x₁ ^ 100 ≤ b` and `log log b ≥ 100 P.constantBound`, and an
integer `m = D.m` in `[√x, 2 √x]`. Then `R_{q₀}(x) ≤ φ(q₀) log⁶ b / m + |R_{q₀}(x₁)| + log
b · |R₁(x₁)|`. -/
lemma Data.primeRemainder_le {P : Parameters} (D : Data P) :
    primeRemainder P.d P.q₀ D.x ≤ P.q₀.totient * D.logB ^ 6 / D.m +
      |primeRemainder P.d P.q₀ D.x₁| + D.logB * |primeRemainder P.d 1 D.x₁| := by
  -- Write `R_{q₀}(x)` through the total remainder, divide the main inequality by `m a #Φ_b`, and
  -- use `f = φ(q₀) #Φ_a` and `#Φ_a ≤ #Φ_b log b`, where `Φ_a = D.aPlaces` and `Φ_b = D.bPlaces`.
  have h_log : 0 < D.logB := Data.HasLogBound.pos D
  have h_share : (#D.aPlaces : ℝ) ≤ #D.bPlaces * D.logB := by
    rw [D.card_aPlaces]
    exact D.towerDeg_le_card_bPlaces_mul
  have ha_pos : (0 : ℝ) < #D.aPlaces := by rw [D.card_aPlaces]; exact Data.HasLogBound.pos D
  have hb_pos : (0 : ℝ) < #D.bPlaces :=
    (mul_pos_iff_of_pos_right h_log).1 (ha_pos.trans_le h_share)
  have h_main : D.m * D.totalRemainder ≤ P.q₀.totient * (#D.aPlaces : ℝ) * D.a * D.logB ^ 5 := by
    refine (star_inequality D).trans_eq ?_
    rw [D.f_eq_card_aPlaces_mul, Nat.cast_mul]
    ring
  exact TauCeti.primeRemainder_le_of_two_cutoff_identity (Data.HasLogBound.pos D)
    (Data.HasLogBound.pos D) ha_pos.le hb_pos (Nat.cast_nonneg P.q₀.totient)
    h_share D.totalRemainder_eq h_main

/-- The one-sided bound at integers. Let `q₀ = P.q₀` and `d = P.d` be the modulus and the prime of
the parameters `P`, and let `0 < ε < 1/100`. Let
`R(y) = primeRemainder d q₀ y = ∑_{n ≤ y} λ(n) (1/n - 1/y) - log y / φ(q₀) - c`, where
`λ(n) = Λ(n) (1 - (n/d))` for `n ≡ 1` modulo `q₀` and `0` otherwise, `(·/d)` is the Legendre symbol,
and `c` is the constant with `R(y) → 0`. Then `R(x) ≤ (64 φ(q₀) + 3) x ^ (-1/2 + 6 ε)` for all large
integers `x`. -/
lemma eventually_primeRemainder_natCast_le (P : Parameters) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop,
      primeRemainder P.d P.q₀ x ≤ (64 * P.q₀.totient + 3) * (x : ℝ) ^ (-1 / 2 + 6 * ε) := by
  -- Choose an inverse-log power for both moduli with `24 ≤ ε * B`.
  obtain ⟨B, hB⟩ : ∃ B : ℕ, 24 / ε ≤ B := exists_nat_ge _
  have hd : P.d ≠ 2 := (lt_trans (by decide : 2 < 64) P.sixty_four_lt_d).ne'
  have decay (q : ℕ) [NeZero q] (hq : q.Coprime P.d) :
      ∀ᶠ y : ℝ in atTop, |primeRemainder P.d q y| ≤ log y ^ (-(B : ℝ)) := by
    filter_upwards [tendsto_log_atTop.eventually
      (eventually_abs_primeRemainder_exp_le_inv_pow hd hq B), eventually_gt_atTop (1 : ℝ)]
      with y hy hy_one
    simpa only [exp_log (zero_lt_one.trans hy_one), rpow_neg (log_pos hy_one).le,
      rpow_natCast, one_div] using hy
  rw [neg_div]
  refine TauCeti.eventually_le_rpow_natCast_of_two_cutoffs (Nat.cast_nonneg P.q₀.totient)
    (by simpa only [mul_comm] using (div_le_iff₀ hε).1 hB)
    (decay _ (P.coprime_q₁_d 0).coprime_mul_right) (decay 1 P.d.coprime_one_left) ?_
  -- The data give the logarithmic bounds at the second cutoff. Their lift count is at least `√x`.
  filter_upwards [eventually_exists_data P hε hε_lt]
    with x ⟨D, hx, _, _, hm, _, h_logX₁, h_logB⟩
  refine ⟨D.x₁, exp_pos _, D.logB, (Data.HasLogBound.pos D).le, D.m, ?_, h_logB.2, hm.1.2, ?_⟩
  · simpa only [Data.x₁, log_exp] using h_logX₁
  · simpa only [Data.x, D.exp_logX, hx] using D.primeRemainder_le

/-- Adding the logarithm back to the remainder leaves a nondecreasing smoothed prime sum.
Thus looking back from a later cutoff can cost at most the logarithmic drift. -/
lemma primeRemainder_sub_le_log_ratio {d q : ℕ} [Fact d.Prime] [NeZero q] {x z : ℝ}
    (hx : 0 < x) (hxz : x ≤ z) :
    primeRemainder d q x - primeRemainder d q z ≤ Real.log (z / x) / q.totient := by
  have hz := hx.trans_le hxz
  have lower (n : ℕ) : (1 / (n : ℝ) - 1 / x)⁺ ≤ (1 / n - 1 / z)⁺ := by
    simp only [posPart_def]
    gcongr
  rw [primeRemainder_eq_sum_posPart hx (Nat.floor_mono hxz),
    primeRemainder_eq_sum_posPart hz (le_refl ⌊z⌋₊), Real.log_div hz.ne' hx.ne', sub_div]
  have sums := Finset.sum_le_sum (s := Finset.Icc 1 ⌊z⌋₊) fun n _ ↦
    mul_le_mul_of_nonneg_left (lower n) (lambdaKResidueClass_nonneg d q n)
  linarith

/-- For `x > 0`, the remainder at the ceiling `⌈x⌉₊` bounds the remainder at `x` from above
up to `1 / x`. -/
lemma primeRemainder_le_ceil_add_inv {d q : ℕ} [Fact d.Prime] [NeZero q] {x : ℝ}
    (hx : 0 < x) :
    primeRemainder d q x ≤ primeRemainder d q ⌈x⌉₊ + 1 / x := by
  have hle := Nat.le_ceil x
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q))
  have lpos : 0 ≤ log ((⌈x⌉₊ : ℝ) / x) := Real.log_nonneg ((one_le_div hx).2 hle)
  apply sub_le_iff_le_add'.1
  calc primeRemainder d q x - primeRemainder d q ⌈x⌉₊
      ≤ Real.log ((⌈x⌉₊ : ℝ) / x) / q.totient := primeRemainder_sub_le_log_ratio hx hle
    _ ≤ Real.log ((⌈x⌉₊ : ℝ) / x) := div_le_self lpos hφ
    _ ≤ (⌈x⌉₊ : ℝ) / x - 1 := Real.log_le_sub_one_of_pos (div_pos (hx.trans_le hle) hx)
    _ = ((⌈x⌉₊ : ℝ) - x) / x := by field
    _ ≤ 1 / x := (div_le_div_iff_of_pos_right hx).2 (by linarith [Nat.ceil_lt_add_one hx.le])

/-- If `C ≥ 0` and `-1 ≤ t ≤ 0`, an eventual bound `C * n ^ t` at integer cutoffs gives
the eventual bound `(C + 1) * y ^ t` at real cutoffs. -/
lemma eventually_primeRemainder_le_of_natCast {d q : ℕ} [Fact d.Prime] [NeZero q] {C t : ℝ}
    (hC : 0 ≤ C) (ht₁ : -1 ≤ t) (ht₀ : t ≤ 0)
    (bound : ∀ᶠ n : ℕ in atTop, primeRemainder d q n ≤ C * (n : ℝ) ^ t) :
    ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ (C + 1) * y ^ t := by
  filter_upwards [tendsto_nat_ceil_atTop.eventually bound, eventually_ge_atTop 1] with y hceil hy
  have hy_pos := zero_lt_one.trans_le hy
  calc primeRemainder d q y
      ≤ primeRemainder d q ⌈y⌉₊ + 1 / y := primeRemainder_le_ceil_add_inv hy_pos
    _ ≤ C * y ^ t + y ^ t := add_le_add
      (hceil.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos hy_pos (Nat.le_ceil y) ht₀) hC))
      (by rw [one_div, ← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hy ht₁)
    _ = (C + 1) * y ^ t := by ring

/-- If `q₀ > 0` is even and `d ≡ q₀ / 2 - 1` modulo `q₀`, then `q₀` divides `2 (d + 1)` but not
`d + 1`. This is the form of the congruence in `Parameters`. -/
lemma dvd_two_mul_succ_and_not_dvd_succ {q₀ d : ℕ} (hq₀_pos : 0 < q₀) (hq₀_even : 2 ∣ q₀)
    (hd : d ≡ q₀ / 2 - 1 [MOD q₀]) : q₀ ∣ 2 * (d + 1) ∧ ¬q₀ ∣ d + 1 :=
  (Nat.modEq_div_two_sub_one_iff (even_iff_two_dvd.2 hq₀_even) hq₀_pos.ne').1 hd

/-- **One-sided bound.** Let `q₀ > 0` be a multiple of `18480`, let `d ≡ q₀ / 2 - 1` modulo `q₀` be
a prime, and let `ε > 0`. Then `R = primeRemainder d q₀` satisfies
`R(y) ≤ (64 φ(q₀) + 4) y ^ (-1/2 + ε)` for all large real `y`. -/
theorem eventually_primeRemainder_le_mul_rpow {q₀ : ℕ} [NeZero q₀] (hq₀ : 18480 ∣ q₀) {d : ℕ}
    [hd_prime : Fact d.Prime] (hd : d ≡ q₀ / 2 - 1 [MOD q₀]) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainder d q₀ y ≤ (64 * q₀.totient + 4) * y ^ (-1 / 2 + ε) := by
  have hq₀_even : 2 ∣ q₀ := Nat.dvd_trans (by decide) hq₀
  let P : Parameters :=
    { q₀ := q₀
      d := d
      dvd_q₀ := hq₀
      d_prime := hd_prime.out
      q₀_dvd_and_not_dvd := dvd_two_mul_succ_and_not_dvd_succ (NeZero.pos q₀) hq₀_even hd }
  -- It suffices to prove the bound with `6 δ` in place of `ε`, for `0 < δ < 1/100`.
  obtain ⟨δ, hδ, hδ_lt, hδε⟩ : ∃ δ > (0 : ℝ), δ < 1 / 100 ∧ 6 * δ ≤ ε := by
    refine ⟨min (1 / 200) (ε / 6), by positivity, ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by norm_num)
    · exact (le_div_iff₀' (by norm_num)).mp (min_le_right _ _)
  -- The integer bound has coefficient 64 φ(q₀) + 3. Passing to real cutoffs adds one.
  have h_real := eventually_primeRemainder_le_of_natCast (by positivity)
    (by linarith only [hδ] : -1 ≤ -1 / 2 + 6 * δ)
    (by linarith only [hδ_lt] : -1 / 2 + 6 * δ ≤ 0)
    (eventually_primeRemainder_natCast_le P hδ hδ_lt)
  filter_upwards [h_real, eventually_ge_atTop 1] with y hy hy_one
  calc primeRemainder d q₀ y
      ≤ (64 * q₀.totient + 4) * y ^ (-1 / 2 + 6 * δ) := by
        convert hy using 1; ring
    _ ≤ (64 * q₀.totient + 4) * y ^ (-1 / 2 + ε) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hy_one (add_le_add le_rfl hδε))
          (by positivity)

/-- **Main theorem**, in half-plane form: no Dirichlet `L`-function vanishes in `re s > 1/2`
(with `s ≠ 1` for a principal character). -/
theorem grh : DirichletLNonvanishingRightOfHalf := by
  -- Apply the one-sided criterion to the character modulo `q₀ = 18480 q` induced by `χ`, with
  -- `d₀ = q₀ / 2 - 1 = 9240 q - 1` and an exponent `β` between `1 / 2` and `re ρ`.
  intro q _ χ ρ hρ h_pole
  -- The case `ρ = 1` is Dirichlet's theorem.
  obtain rfl | hρ_ne := eq_or_ne ρ 1
  · exact χ.LFunction_ne_zero_of_one_le_re h_pole le_rfl
  obtain ⟨β, hβ, hβρ⟩ : ∃ β : ℝ, 1 / 2 < β ∧ β < ρ.re := exists_between hρ
  have hq_pos : 0 < q := NeZero.pos q
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℕ, d₀ + 1 = 9240 * q := ⟨9240 * q - 1, by omega⟩
  -- `d₀` is odd and `q₀ = 2 (d₀ + 1)`.
  have hd₀_cop : d₀.Coprime (18480 * q) := by
    have h_two : d₀.Coprime 2 := (Nat.odd_iff.2 (by omega)).coprime_two_right
    have h_eq : 18480 * q = 2 * (d₀ + 1) := by omega
    rw [h_eq]
    exact h_two.mul_right (by simp)
  -- The one-sided bound is the hypothesis of the criterion.
  have h_criterion_bound (d : Nat.Primes) (hd : (d : ℕ) ≡ d₀ [MOD 18480 * q]) :
      ∃ A : ℝ, ∀ᶠ x : ℝ in atTop, primeRemainder d (18480 * q) x ≤ A * x ^ (β - 1) := by
    refine ⟨64 * (18480 * q).totient + 4, ?_⟩
    have hd₀_eq : d₀ = 18480 * q / 2 - 1 := by omega
    have h_criterion_exponent : β - 1 = -1 / 2 + (β - 1 / 2) := by ring
    rw [hd₀_eq] at hd
    rw [h_criterion_exponent]
    exact eventually_primeRemainder_le_mul_rpow (dvd_mul_right 18480 q) hd (sub_pos.2 hβ)
  have h_induced_nonvanishing : (χ.changeLevel (dvd_mul_left q 18480)).LFunction ρ ≠ 0 :=
    LFunction_ne_zero_of_primeRemainder_le (by omega) (by omega) hd₀_cop hβ
      h_criterion_bound _ hρ_ne hβρ
  -- Inducing multiplies `L(s, χ)` by finitely many factors `1 - χ(p) p ^ (-s)`.
  rw [LFunction_changeLevel _ χ h_pole] at h_induced_nonvanishing
  exact left_ne_zero_of_mul h_induced_nonvanishing

end New
