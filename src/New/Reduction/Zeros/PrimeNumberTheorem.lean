module

public import New.Reduction.Zeros.PrimeError
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Rate

/-!
# The prime number theorem for the remainders `R_q`

Let `d` be a prime and `q ≥ 1`. The remainder `R_q(y)` varies slowly (`abs_primeRemainder_sub_le`),
and for odd `d` prime to `q` its absolute value is at most `(log y) ^ (-B)` for all large `y`, for
every natural number `B` (`eventually_abs_primeRemainder_exp_le_inv_pow`). Both bounds are deduced
from `TauCeti.OneSidedBound`.

Notions from other files:
* `lambdaKResidueClass d q n` is `λ(n) = Λ(n) (1 - (n/d))` for `n ≡ 1` mod `q`, and `0` for other
  `n`.
* `logDerivMean d q` is the function `G_q` that continues `∑ λ(n) n ^ (-s) - s / (φ(q) (s - 1))`
  when `d` is odd and prime to `q`.
* `primeRemainder d q y` is `R_q(y) = ∑_{n ≤ y} λ(n) (1/n - 1/y) - log y / φ(q) - c_q` with
  `c_q = re G_q(1)`.

## Relation to the literature

Known result: Prime number theorem in arithmetic progressions with an error term that saves every
power of the logarithm. It is a case of the Siegel–Walfisz theorem. Source: Montgomery and Vaughan,
Multiplicative Number Theory I, 2007, Cor. 11.19. Form here: the modulus is fixed, and the count is
the smoothed sum `∑_{n ≤ y} λ(n) (1/n - 1/y)` over the prime powers `n ≡ 1` mod `q`; for `d ≡ 3` mod
`4` the primes that split in `ℚ(√-d)` have weight zero.
-/

@[expose] public section

open ArithmeticFunction.vonMangoldt Filter Finset Real

namespace New

variable {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q]

/-- For `1 ≤ y ≤ z`, the change in the weighted prime remainder is at most `13 (z - y) / y`. -/
lemma abs_primeRemainder_sub_le {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    |primeRemainder d q z - primeRemainder d q y| ≤ 13 * ((z - y) / y) := by
  simpa only [primeRemainder_eq_tauCeti, mul_div_assoc] using
    TauCeti.OneSidedBound.abs_primeRemainder_sub_le d q (zero_lt_one.trans_le hy) hyz

/-- **Prime number theorem** in the class `1` mod `q`, with weights `λ(n) = Λ(n) (1 - (n/d))`. Let
`d` be an odd prime and `q` prime to `d`. For every natural number `B`, the remainder `R_q(exp v)`
satisfies `|R_q(exp v)| ≤ 1 / v ^ B` for all sufficiently large `v`. Deduced from
`TauCeti.OneSidedBound.eventually_abs_primeRemainder_le_log_rpow`. The estimate also follows from
the Siegel–Walfisz theorem. -/
theorem eventually_abs_primeRemainder_exp_le_inv_pow (hd : d ≠ 2) (h_cop : q.Coprime d) (B : ℕ) :
    ∀ᶠ v : ℝ in atTop, |primeRemainder d q (rexp v)| ≤ 1 / v ^ B := by
  have h_rate := Real.tendsto_exp_atTop.eventually
    (TauCeti.OneSidedBound.eventually_abs_primeRemainder_le_log_rpow d q hd h_cop B)
  filter_upwards [h_rate, eventually_gt_atTop (0 : ℝ)] with v hv hv_pos
  simpa only [primeRemainder_eq_tauCeti, Real.log_exp, Real.rpow_neg hv_pos.le,
    Real.rpow_natCast, one_div] using hv

end New
