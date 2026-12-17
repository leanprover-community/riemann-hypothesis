module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.SumTwoSquares
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PrincipalLevel
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Scales
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Sparsity
public import New.Reduction.Data.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AuxiliaryPrimes
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LargeScale
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LogarithmicWindow
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WindowSupply
import TauCeti.NumberTheory.ModularForms.ThetaLift.Level

/-!
# Admissible data exist at every large x

For every large integer `x`, this file constructs the data `New.Data`. It builds the ranks and the
field, the places, the scales and the primes in turn.

## Main definitions and results

* `New.Parameters.IsAdmissibleData`: admissible data, with explicit values of the ranks and scales
  and any `b`-places and primes that have the required properties.
* `New.Parameters.IsAdmissibleData.exists_hasFields`: at a large scale such data give the ranks,
  scales and tower exponent (`New.Data.HasFields`) of the data `New.Data`.
* `New.eventually_exists_data`: admissible data exist at every large `x`.

Notions from other files:
* `P : Parameters` fixes `q₀` and the prime `d` with `K = ℚ(√-d)`; at the exponent `s` it gives
  `P.q₁ s = q₀ * towerDeg s`, where `towerDeg s = 3 l₀ 2 ^ s` and `l₀ = 3 ^ (⌊log₃ s⌋ + 4)` is, for
  `s ≥ 1`, the least power of `3` above `27 s`.
* `P.Φ s` is the set of infinite places of the field `E = P.E s`, a group identified with `(ℤ/q₁)ˣ`;
  `P.placeOfInt s ν` is the place of the class of `ν`, and `P.placeClass` reduces this class modulo
  a divisor of `q₁`.
* `P.IsSparse s L T`: no places `σ, τ, ρ` in `T` have `τ / σ ≡ ± ℓ ^ i` and `ρ / σ ≡ ± ℓ ^ j` modulo
  the part of `q₁` prime to `ℓ`, for a prime `ℓ ≤ L` and `0 < i < j < l₀`.
* `P.q₂ s = (q₀ d) ^ (s + 6)`; its square, written `q₂²`, is the modulus of the primes to be found.
* `TauCeti.OneSidedBound.Parameters.eventually_exists_admissible_sparse_labels` constructs the
  ranks, rounded scales, and sparse unit labels of weight `b` using a set of Behrend's type.
* `P.logLevelMin s m κ M L` is `log N₋`, where `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`,
  `κ̄` being the geometric mean of the weights `κ`, `rd_E` the root discriminant and `L = log b`.
-/

@[expose] public section

/-!
## Existence of admissible data at every large integer x

The ranks `m`, `r`, the exponent `s`, the field and the scales `x₁`, `b` come from `x`. The places
of weight `b` are `-g ^ e` with `g = 1 + 3 l₀ q₀` and `e` in a set of Behrend's type. The primes
`p₀`, `p₁` and `N` come from windows for primes in progressions, the element of norm `p₀ p₁` from
a pigeonhole argument in the class group of `K`, and the element of norm `N` from a sum of two
squares. The prime windows are supplied by
`TauCeti.OneSidedBound.Parameters.eventually_exists_prime_log_mem_Icc_modEq_one`, together with the
upper bound for `log N₋`.
-/

open TauCeti.OneSidedBound (l₀ towerDeg)

namespace New

open Finset Real Filter NumberField ClassGroup NeZero QuadField

/-- Reduction of unit labels is compatible with identifying equal moduli. -/
private lemma unitsMap_congr_val {q q' m m' : ℕ} (hq : q = q') (hm : m = m')
    (d : m ∣ q) (a : (ZMod q)ˣ) :
    (ZMod.unitsMap (hq ▸ hm ▸ d)
      (Units.mapEquiv (ZMod.ringEquivCongr hq).toMulEquiv a) : ZMod m') =
      ZMod.ringEquivCongr hm (ZMod.unitsMap d a : ZMod m) := by
  subst q'
  subst m'
  simp [Units.mapEquiv]

/-- Transport a sparse set of unit labels in `(ℤ / q₁)ˣ` along `P.placeMulEquiv s` to a set of
infinite places of `P.E s` of the same cardinality, class `-1` modulo `q₀`, and sparsity. -/
private lemma Parameters.exists_isSparse_of_units (P : Parameters) {s L : ℕ}
    {S : Finset (ZMod (P.toTauCeti.q₁ s))ˣ}
    (h_sparse : P.toTauCeti.IsSparse s L S)
    (h_class : ∀ σ ∈ S, ZMod.unitsMap (P.toTauCeti.q₀_dvd_q₁ s) σ = -1) :
    ∃ T : Finset (P.Φ s),
      (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
      #T = #S ∧
      P.IsSparse s L T := by
  let Q := P.toTauCeti
  have hq : Q.q₁ s = P.q₁ s := P.toTauCeti_q₁ s
  let e : P.Φ s ≃* (ZMod (Q.q₁ s))ˣ :=
    (P.placeMulEquiv s).trans (Units.mapEquiv (ZMod.ringEquivCongr hq.symm).toMulEquiv)
  refine ⟨S.map e.symm.toEquiv.toEmbedding, ?_, Finset.card_map _, ?_⟩
  · intro σ hσ
    apply Units.ext
    have h := unitsMap_congr_val hq.symm (rfl : P.q₀ = P.q₀)
      (P.q₀.dvd_mul_right (towerDeg s)) (P.placeMulEquiv s σ)
    change (ZMod.unitsMap (Q.q₀_dvd_q₁ s) (e σ) : ZMod Q.q₀) = _ at h
    rw [h_class (e σ) (Finset.mem_map_equiv.1 hσ), ZMod.ringEquivCongr_refl_apply] at h
    exact h.symm
  · intro p hp hpL i j hi hij hj
    dsimp only
    rintro ⟨σ, hσ, τ, hτ, ρ, hρ, ε, ε', hτ_ratio, hρ_ratio⟩
    simp only [Finset.mem_map_equiv] at hσ hτ hρ
    let d := Nat.ordCompl_dvd (P.q₁ s) p
    let d' := Nat.ordCompl_dvd (Q.q₁ s) p
    let hm : ordCompl[p] (P.q₁ s) = ordCompl[p] (Q.q₁ s) :=
      congrArg (fun q ↦ ordCompl[p] q) hq.symm
    have h_label (ν : P.Φ s) :
        (ZMod.unitsMap d' (e ν) : ZMod (ordCompl[p] (Q.q₁ s))) =
          ZMod.ringEquivCongr hm (P.placeClass d ν : ZMod (ordCompl[p] (P.q₁ s))) :=
      unitsMap_congr_val hq.symm hm d (P.placeMulEquiv s ν)
    have h_return {ν : P.Φ s} {k : ℕ} {δ : ℤˣ}
        (h : (P.placeClass d (ν / σ) : ZMod (ordCompl[p] (P.q₁ s))) = (δ : ℤ) * p ^ k) :
        (ZMod.unitsMap d' (e ν) : ZMod (ordCompl[p] (Q.q₁ s))) =
          (δ : ℤ) * p ^ k * (ZMod.unitsMap d' (e σ) : ZMod (ordCompl[p] (Q.q₁ s))) := by
      have h_mul : (P.placeClass d ν : ZMod (ordCompl[p] (P.q₁ s))) =
          (δ : ℤ) * p ^ k * (P.placeClass d σ : ZMod (ordCompl[p] (P.q₁ s))) := by
        rw [← h, ← Units.val_mul, ← map_mul, div_mul_cancel]
      rw [h_label, h_label, h_mul, map_mul, map_mul, map_pow, map_intCast, map_natCast]
    exact (TauCeti.OneSidedBound.Parameters.isSparse_iff.1 h_sparse) hp hpL hi hij hj
      (e σ) hσ (e τ) hτ (e ρ) hρ
      ⟨ε, ε', h_return hτ_ratio, h_return hρ_ratio⟩

/-- For `1 < q` and `1 < z`, the least power of `q` that is at least `z` is some `q ^ (e + 1)` with
`q ^ e < z`. -/
lemma exists_isLeast_pow {q : ℕ} {z : ℝ} (hq : 1 < q) (hz : 1 < z) :
    ∃ e : ℕ, IsLeast {n : ℕ | (∃ j : ℕ, n = q ^ j) ∧ z ≤ n} (q ^ (e + 1)) ∧ (q : ℝ) ^ e < z := by
  have hz' : 1 < ⌈z⌉₊ := Nat.lt_ceil.mpr (by simpa using hz)
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.clog_pos hq hz').ne'
  refine ⟨e, ⟨⟨⟨_, rfl⟩, Nat.ceil_le.mp ((Nat.clog_le_iff_le_pow hq).mp he.le)⟩, ?_⟩, ?_⟩
  · rintro _ ⟨⟨j, rfl⟩, hj⟩
    exact Nat.pow_le_pow_right hq.le (he.ge.trans (Nat.clog_le_of_le_pow (Nat.ceil_le.mpr hj)))
  · rw [← Nat.cast_pow, ← Nat.lt_ceil, ← Nat.lt_clog_iff_pow_lt hq, he]; omega

/-- The ranks at `x = exp y`, `y ≥ 2`. The least power `m` of `2` with `m ≥ √x` is at most `2 √x`,
and the least power `r` of `3` with `r ≥ x⁵` is at most `3 x⁵`. Both have a positive exponent, and
for `m = 2 ^ (e + 1)` the exponent `s = 22 (e + 1)` satisfies
`2 ^ s = m ^ 22` and `s ≤ 32 log x`. -/
lemma exists_isLeast_two_pow_three_pow {y : ℝ} (hy : 2 ≤ y) :
    ∃ m r s : ℕ,
      IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ exp (y / 2) ≤ n} m ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ exp (5 * y) ≤ n} r ∧
      (m : ℝ) ∈ Set.Icc (exp (y / 2)) (2 * exp (y / 2)) ∧
      (r : ℝ) ∈ Set.Icc (exp (5 * y)) (3 * exp (5 * y)) ∧
      (∃ e : ℕ, m = 2 ^ (e + 1) ∧ s = (e + 1) * 22) ∧
      (∃ e : ℕ, r = 3 ^ (e + 1)) ∧
      2 ^ s = m ^ 22 ∧ s ≤ 32 * y := by
  obtain ⟨a, hm, hm_pred_lt : ((2 : ℕ) : ℝ) ^ a < exp (y / 2)⟩ :=
    exists_isLeast_pow (z := exp (y / 2)) one_lt_two (Real.one_lt_exp_iff.2 (by linarith))
  obtain ⟨c, hr, hr_pred_lt : ((3 : ℕ) : ℝ) ^ c < exp (5 * y)⟩ :=
    exists_isLeast_pow (q := 3) (z := exp (5 * y)) (by simp) (Real.one_lt_exp_iff.2 (by linarith))
  refine ⟨2 ^ (a + 1), 3 ^ (c + 1), (a + 1) * 22, hm, hr,
    ⟨hm.1.2, by simpa [pow_succ'] using hm_pred_lt.le⟩,
    ⟨hr.1.2, by simpa [pow_succ'] using hr_pred_lt.le⟩, ⟨a, rfl, rfl⟩, ⟨c, rfl⟩, pow_mul .., ?_⟩
  -- `a log 2 < y / 2` and `2 ≤ y`
  rw [← log_lt_iff_lt_exp (by positivity), log_pow, Nat.cast_ofNat] at hm_pred_lt
  push_cast
  nlinarith [log_two_gt_d9]

/-- The modulus `q₂² = P.q₂ s ^ 2` is at most `W ^ n` if `2 ≤ y`, `0 < W`, `s ≤ 32 y` and
`99 q₀ d y ≤ n log W`. -/
lemma Parameters.q₂_sq_le (P : Parameters) {s n : ℕ} {y W : ℝ} (hy : 2 ≤ y) (hW : 0 < W)
    (hs : s ≤ 32 * y) (hn : 99 * P.q₀ * P.d * y ≤ n * log W) : (P.q₂ s ^ 2 : ℕ) ≤ W ^ n := by
  have h_prod : (0 : ℝ) ≤ P.q₀ * P.d := by positivity
  rw [Parameters.q₂, ← pow_mul, Nat.cast_pow, Nat.cast_mul]
  refine pow_le_of_le_log hW ?_
  grw [log_pow, ← hn, log_le_self h_prod]
  push_cast
  -- The exponent of `q₀ d` in `q₂²` satisfies `2 (s + 6) ≤ 64 y + 12 ≤ 99 y`.
  nlinarith only [mul_le_mul_of_nonneg_right hs h_prod, mul_le_mul_of_nonneg_right hy h_prod]

/-- For `0 ≤ W`, the logarithm of the integer `⌊exp W⌋` lies in `[W - 1, W]`. -/
lemma log_floor_exp_mem_Icc {W : ℝ} (hW : 0 ≤ W) : log ⌊exp W⌋₊ ∈ Set.Icc (W - 1) W := by
  have h_one : (1 : ℝ) ≤ ⌊exp W⌋₊ := mod_cast Nat.floor_pos.2 (one_le_exp hW)
  rw [Set.mem_Icc, le_log_iff_exp_le (by linarith), log_le_iff_le_exp (by linarith), exp_sub,
    div_le_iff₀ (exp_pos 1)]
  -- `exp W ≤ ⌊exp W⌋ e`, since `exp W < ⌊exp W⌋ + 1 ≤ 2 ⌊exp W⌋` and `2 ≤ e`
  exact ⟨by nlinarith [Nat.lt_floor_add_one (exp W), add_one_le_exp 1], Nat.floor_le (exp_pos W).le⟩

/-- `W ^ n exp W ≤ exp (W ^ 6)` if `n + 1 ≤ W`. -/
lemma pow_mul_exp_le_exp_pow_six {n : ℕ} {W : ℝ} (hn : n + 1 ≤ W) :
    W ^ n * exp W ≤ exp (W ^ 6) := by
  have hW : 1 ≤ W := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc W ^ n * exp W ≤ exp W ^ n * exp W := by
        gcongr
        linarith only [add_one_le_exp W]
    _ = exp ((n + 1) * W) := by rw [← exp_natCast_mul, ← exp_add, add_one_mul]
    _ ≤ exp (W ^ 6) := by grw [hn, ← sq, pow_le_pow_right₀ hW (by norm_num : 2 ≤ 6)]

/-- The scale `b`, the least multiple of `q x₁` above `exp (W ^ 6)`, where `x₁ = ⌊exp W⌋` and
`q ≤ W ^ n`: `log b` lies in `[W ^ 6, W ^ 6 + 1]`, and `log log b` in `[6 log W, 6 log W + 1]`. -/
lemma exists_isLeast_dvd_log_log_mem_Icc {q n : ℕ} {W : ℝ} (hq : 0 < q)
    (hn : n + 1 ≤ W) (hq_le : q ≤ W ^ n) :
    ∃ b : ℕ, IsLeast {b : ℕ | q * ⌊exp W⌋₊ ∣ b ∧ exp (W ^ 6) < b} b ∧
      log b ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
      log (log b) ∈ Set.Icc (6 * log W) (6 * log W + 1) := by
  have hW : 1 ≤ W := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hW_pow : 1 ≤ W ^ 6 := one_le_pow₀ hW
  have h_step_le : (q : ℝ) * exp W ≤ exp (W ^ 6) :=
    (mul_le_mul_of_nonneg_right hq_le (exp_pos W).le).trans (pow_mul_exp_le_exp_pow_six hn)
  obtain ⟨b, _, _, hb, _, _, h_lower, h_upper⟩ :=
    TauCeti.OneSidedBound.exists_rounded_scales (zero_le_one.trans hW) hq h_step_le
  have h_log_pow : log (W ^ 6) = 6 * log W := by simp
  refine ⟨b, hb, ⟨h_lower, h_upper⟩, h_log_pow.ge.trans (log_le_log (by linarith) h_lower), ?_⟩
  rw [← h_log_pow, log_le_iff_le_exp (by linarith), exp_add, exp_log (by linarith)]
  nlinarith [add_one_le_exp 1]

/-- For any proposition `p`, the value `if p then b else x * b / x₁` (natural-number division) lies
in `[1, b]` if `1 ≤ x ≤ x₁ ≤ b`. -/
lemma ite_mul_div_mem_Icc {x x₁ b : ℕ} (hx : 1 ≤ x) (hx₁ : x ≤ x₁) (hb : x₁ ≤ b) (p : Prop)
    [Decidable p] : (if p then b else x * b / x₁) ∈ Set.Icc 1 b := by
  split_ifs
  exacts [⟨by omega, le_rfl⟩, ⟨Nat.div_pos (hb.trans (Nat.le_mul_of_pos_left b hx)) (by omega),
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right b hx₁)⟩]

lemma exp_five_mul_log {x : ℝ} (hx : 0 < x) : exp (5 * log x) = x ^ 5 := by
  simpa [exp_log hx] using exp_natCast_mul 5 (log x)

lemma rpow_div_six_pow_six (x : ℕ) (ε : ℝ) : ((x : ℝ) ^ (ε / 6)) ^ 6 = (x : ℝ) ^ ε := by
  simp [← rpow_mul_natCast x.cast_nonneg]

/-! ### Admissible data -/

/-- The admissible data at the integer `x` and the real `W`. The ranks `m`, `r`, the exponent `s`
and the scales `x₁ = ⌊exp W⌋` and `b` are determined by `x` and `W`; the set `T` of `b`-places (the
infinite places of `P.E s` that get the weight `b`), the
primes `p₀ = g 0`, `p₁ = g 1`, `N` and the elements `α`, `β` with `α ᾱ = p₀ p₁` and `β β̄ = N` are
any with the listed properties. -/
structure Parameters.IsAdmissibleData (P : Parameters) (x : ℕ) (W : ℝ) (m r s b : ℕ)
    (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ) (β : 𝓞 (P.E s)) : Prop where
  /-- `m` is the least power of `2` with `m ≥ √x`. -/
  isLeast_m : IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ √x ≤ n} m
  /-- `r` is the least power of `3` with `r ≥ x⁵`. -/
  isLeast_r : IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ n} r
  /-- `s = 22 log₂ m`. -/
  two_pow_eq : 2 ^ s = m ^ 22
  /-- `b` is the least multiple of `q₁ x₁` that exceeds `exp (W ^ 6)`. -/
  isLeast_b : IsLeast {c : ℕ | P.q₁ s * ⌊exp W⌋₊ ∣ c ∧ exp (W ^ 6) < c} b
  /-- The `b`-places are `≡ -1` modulo `q₀`. -/
  placeClass_eq_neg_one : ∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1
  /-- There are at least `towerDeg s / log b` of them. -/
  towerDeg_le : towerDeg s ≤ #T * log b
  /-- The `b`-places are sparse for the primes up to `k t`, where `k = r + 1 - m` and `t = 5 r`. -/
  sparse : P.IsSparse s ((r + 1 - m) * (5 * r)) T
  /-- `p₀` and `p₁` are prime. -/
  levelPrime_prime (i : Fin 2) : (g i).Prime
  /-- `p₀, p₁ ≡ 1` modulo `q₂²`. -/
  levelPrime_modEq_one (i : Fin 2) : g i ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `p₀ ≠ p₁`. -/
  levelPrime_injective : g.Injective
  /-- `p₀` and `p₁` lie in `[b¹⁰, b¹¹]`. -/
  levelPrime_mem (i : Fin 2) : (g i : ℝ) ∈ Set.Icc ((b : ℝ) ^ 10) ((b : ℝ) ^ 11)
  /-- The norm of `α` is `p₀ p₁`. -/
  α_mul_star : α * star α = g 0 * g 1
  /-- The level `N` is prime. -/
  N_prime : N.Prime
  /-- `N ≡ 1` modulo `q₂²`. -/
  N_modEq_one : N ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `log N₋ ≤ log N ≤ log N₋ + √(log b)`, for the weights `b` on `T` and `x b / x₁` elsewhere. -/
  log_N_mem :
    let κ := P.placeWeight T x ⌊exp W⌋₊ b
    log N ∈ Set.Icc (P.logLevelMin s m κ (g 0 * g 1) (log b))
      (P.logLevelMin s m κ (g 0 * g 1) (log b) + √(log b))
  /-- `β` times its complex conjugate is `N`. -/
  β_mul_star : β * star β = N

/-- The scalar fields of the admissible data `D` are the given values, with `x₁ = ⌊exp W⌋`. The
arguments are the first of those of `Parameters.IsAdmissibleData`. -/
structure Data.HasFields {P : Parameters} (D : Data P) (x : ℕ) (W : ℝ) (m r s b : ℕ) : Prop where
  /-- The length of the prime sum is `x`. -/
  natX_eq : D.natX = x
  /-- The scale `x₁` is `⌊exp W⌋`. -/
  natX₁_eq : D.natX₁ = ⌊exp W⌋₊
  /-- The scale `D.natB` is `b`. -/
  natB_eq : D.natB = b
  /-- The rank `D.m` is `m`. -/
  m_eq : D.m = m
  /-- The rank `D.r` is `r`. -/
  r_eq : D.r = r
  /-- The exponent of the tower is `s`. -/
  towerExp_eq : D.towerExp = s

/-- `W` is a large scale for `y` with exponent `n`: `W` is small against `x = exp y` and large
against the parameters, `n` and the multiples of `y` and `y ^ n` listed below; `n` is so large that
`q₂² ≤ W ^ n` for `s ≤ 32 y` (`Parameters.q₂_sq_le`). -/
structure Parameters.IsLargeScale (P : Parameters) (n : ℕ) (y W : ℝ) : Prop where
  /-- `(e W ^ 6) ^ 100 ≤ x`. -/
  log_W_le : 100 * (6 * log W + 1) ≤ y
  /-- `log W` is large against `P.constantBound`, a bound for the constants that depend on `q₀` and
  `d` only. -/
  const_le : 100 * P.constantBound ≤ log W
  /-- `W` is large against `y`. -/
  mul_y_le_W : 2e6 * y ≤ W
  /-- `W` is large against the class number of `K`. -/
  classNumber_le : 2 * classNumber P.K + 2 ≤ W
  /-- `n` is positive. -/
  n_pos : 0 < n
  /-- `n` is small against `W`. -/
  add_one_le : n + 1 ≤ W
  /-- `n log W` is large against `log q₂²`. -/
  le_mul_log_W : 99 * P.q₀ * P.d * y ≤ n * log W
  /-- Room for a set of Behrend's type. -/
  pow_le : (5184 * y) ^ n ≤ W

/-- For `y > 0`, the powers `x ^ y` of the integers `x` tend to infinity. -/
lemma tendsto_natCast_rpow_atTop {y : ℝ} (hy : 0 < y) :
    Tendsto (fun x : ℕ ↦ (x : ℝ) ^ y) atTop atTop :=
  (tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop

/-- For `0 < ε < 1 / 100` there is an `n` such that `W = x ^ (ε / 6)` is a large scale for
`y = log x` with exponent `n` at every large integer `x`: `0 < n`, `100 (6 log W + 1) ≤ y`,
`99 q₀ d y ≤ n log W`, and `W` is at least `2 · 10⁶ y`, `(5184 y) ^ n`, `n + 1`,
`2 h + 2` with `h` the class number of `K = P.K`, and `exp (100 c)`, where `c = P.constantBound`
bounds the constants that depend on `q₀ = P.q₀` and `d = P.d` only. -/
lemma Parameters.exists_eventually_isLargeScale (P : Parameters) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < 1 / 100) :
    ∃ n : ℕ, ∀ᶠ x : ℕ in atTop, P.IsLargeScale n (log x) ((x : ℝ) ^ (ε / 6)) := by
  have hε_six : 0 < ε / 6 := by positivity
  obtain ⟨n, hn, hn_pos⟩ : ∃ n : ℕ, 99 * P.q₀ * P.d < n * (ε / 6) ∧ 0 < n := by
    simpa [div_lt_iff₀ hε_six] using exists_nat_gt (99 * P.q₀ * P.d / (ε / 6) ⊔ 0)
  have hW := tendsto_natCast_rpow_atTop hε_six
  have h_pow_le (c : ℝ) (j : ℕ) : ∀ᶠ x : ℕ in atTop, c * log x ^ j ≤ (x : ℝ) ^ (ε / 6) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop j hε_six).const_mul_left c).eventuallyLE] with x hx
    simpa [abs_of_nonneg (rpow_nonneg x.cast_nonneg _)] using (le_norm_self _).trans hx
  use n
  filter_upwards [eventually_gt_atTop 0, h_pow_le 2e6 1, h_pow_le (5184 ^ n) n,
    hW.eventually_ge_atTop (exp (100 * P.constantBound)),
    hW.eventually_ge_atTop (2 * classNumber P.K + 2), hW.eventually_ge_atTop (n + 1),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (100 / (1 - 100 * ε))]
    with x hx h_large h_room h_const h_classNumber hn_le
      (h_small : 100 / (1 - 100 * ε) ≤ log x)
  have h_log : log ((x : ℝ) ^ (ε / 6)) = ε / 6 * log x := log_rpow (mod_cast hx) _
  exact
    { log_W_le := by linarith only [h_log, (div_le_iff₀ (by linarith)).1 h_small]
      const_le := (le_log_iff_exp_le (by positivity)).2 h_const
      mul_y_le_W := by simpa only [pow_one] using h_large
      classNumber_le := h_classNumber, n_pos := hn_pos, add_one_le := hn_le
      le_mul_log_W := by grw [h_log, hn, mul_assoc]
      pow_le := by rwa [mul_pow] }

namespace Parameters.IsLargeScale

variable {P : Parameters} {n s : ℕ} {y W : ℝ}

/-- A large scale `W` (`Parameters.IsLargeScale`) is at least `1`. -/
lemma one_le (h_scale : P.IsLargeScale n y W) : 1 ≤ W := by
  linarith only [h_scale.add_one_le, n.cast_nonneg (α := ℝ)]

/-- If `W` is a large scale for `y` (`Parameters.IsLargeScale`), then `100 ≤ y`. -/
lemma hundred_le (h_scale : P.IsLargeScale n y W) : 100 ≤ y := by
  linarith only [h_scale.log_W_le, log_nonneg h_scale.one_le]

/-- The sixth power of a large scale dominates `2 ⋅ 10^8 W`. -/
private lemma mul_W_le_pow_six (h_scale : P.IsLargeScale n y W) : 2e8 * W ≤ W ^ 6 := by
  nlinarith only [pow_le_pow_right₀ h_scale.one_le (by norm_num : 2 ≤ 6),
    h_scale.mul_y_le_W, h_scale.hundred_le]

/-- At a large scale `W`, the modulus `q₂² = P.q₂ s ^ 2` is at most `W ^ n` for `s ≤ 32 y`. -/
lemma q₂_sq_le (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) : (P.q₂ s ^ 2 : ℕ) ≤ W ^ n :=
  P.q₂_sq_le (by linarith [h_scale.hundred_le]) (one_pos.trans_le h_scale.one_le) hs
    h_scale.le_mul_log_W

/-- At a large scale `W`, `q₁ d ≤ W ^ n` for `s ≤ 32 y`, as `q₁ d` divides `q₂²`. -/
lemma q₁_mul_d_le (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) :
    (P.q₁ s * P.d : ℕ) ≤ W ^ n := by
  grw [Nat.le_of_dvd (NeZero.pos _) (P.q₁_mul_d_dvd_q₂.pow two_ne_zero), h_scale.q₂_sq_le hs]

/-- Let the real `W` be a large scale for the real `y`, and let `s` be a natural number with
`s ≤ 32 y`. The least multiple `b` of `P.q₁ s * ⌊exp W⌋` above `exp (W ^ 6)` is positive, in the
form `exp (log b) = b`; it has `log b` in `[W ^ 6, W ^ 6 + 1]` and `log log b` in
`[6 log W, 6 log W + 1]`. -/
lemma exists_isLeast_dvd_log_log_mem_Icc (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) :
    ∃ b : ℕ, IsLeast {c : ℕ | P.q₁ s * ⌊exp W⌋₊ ∣ c ∧ exp (W ^ 6) < c} b ∧
      exp (log b) = b ∧
      log b ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
      log (log b) ∈ Set.Icc (6 * log W) (6 * log W + 1) := by
  have hq₁_le : P.q₁ s ≤ W ^ n := by
    grw [Nat.le_mul_of_pos_right (P.q₁ s) P.d_prime.pos, h_scale.q₁_mul_d_le hs]
  obtain ⟨b, ⟨⟨hb_dvd, hb_lt⟩, hb_min⟩, h_log⟩ :=
    New.exists_isLeast_dvd_log_log_mem_Icc (NeZero.pos (P.q₁ s)) h_scale.add_one_le
      hq₁_le
  exact ⟨b, ⟨⟨hb_dvd, hb_lt⟩, hb_min⟩, exp_log ((exp_pos (W ^ 6)).trans hb_lt), h_log⟩

end Parameters.IsLargeScale

/-- Let `W` be a large scale for `log x`, and let admissible data at `x` and `W` be given. A term
`D : Data P` bundles such objects and scales `x`, `x₁` with the inequalities `(log b) ^ 100 ≤ x`,
`x ^ 1000 ≤ x₁`, `x₁ ^ 100 ≤ b`, `(log x₁) ^ 6 ≤ log b`, `100 P.constantBound ≤ log log b`,
`m ∈ [√x, 2 √x]` and `r ∈ [x⁵, 3 x⁵]`. There is a `D` whose ranks, scales and tower exponent are
the given ones, with `x₁ = ⌊exp W⌋` (`Data.HasFields`). Moreover `W - 1 ≤ log x₁` and
`W ^ 6 ≤ log b ≤ W ^ 6 + 1`. -/
lemma Parameters.IsAdmissibleData.exists_hasFields {P : Parameters} {x n m r s b N : ℕ} {W : ℝ}
    {T : Finset (P.Φ s)} {g : Fin 2 → ℕ} {α : 𝓞 P.K} {β : 𝓞 (P.E s)}
    (h_adm : P.IsAdmissibleData x W m r s b T g α N β) (h_scale : P.IsLargeScale n (log x) W) :
    ∃ D : Data P,
      D.HasFields x W m r s b ∧
      W - 1 ≤ D.logX₁ ∧
      D.logB ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) := by
  have hW_one : 1 ≤ W := h_scale.one_le
  have hy : 100 ≤ log x := h_scale.hundred_le
  have hx_pos : (0 : ℝ) < x := by linarith [log_le_self x.cast_nonneg]
  -- The ranks are those of `exists_isLeast_two_pow_three_pow`, and `b` is that of
  -- `exists_isLeast_dvd_log_log_mem_Icc`.
  obtain ⟨m', r', s', hm, hr, hm_mem, hr_mem, hm_pow, hr_pow, h_pow, hs⟩ :=
    exists_isLeast_two_pow_three_pow (y := log x) (by linarith)
  obtain rfl : m = m' := h_adm.isLeast_m.unique (by simpa [exp_half, exp_log hx_pos] using hm)
  obtain rfl : r = r' := h_adm.isLeast_r.unique (by simpa [exp_five_mul_log hx_pos] using hr)
  obtain rfl : s = s' := Nat.pow_right_injective le_rfl (h_adm.two_pow_eq.trans h_pow.symm)
  obtain ⟨b', hb, hb_eq, h_log_b, h_log_log_lower, h_log_log_upper⟩ :=
    h_scale.exists_isLeast_dvd_log_log_mem_Icc hs
  obtain rfl : b = b' := h_adm.isLeast_b.unique hb
  obtain ⟨⟨hb_dvd : P.q₁ s * ⌊exp W⌋₊ ∣ b, -⟩, -⟩ := hb
  obtain ⟨hx₁_lower : W - 1 ≤ log ⌊exp W⌋₊, hx₁_upper : log ⌊exp W⌋₊ ≤ W⟩ :=
    log_floor_exp_mem_Icc (zero_le_one.trans hW_one)
  have hb_large : 2e8 * W ≤ log b := h_scale.mul_W_le_pow_six.trans h_log_b.1
  have h_log_log : log (log ⌊exp W⌋₊) ≤ log W :=
    log_le_log (by linarith [h_scale.mul_y_le_W]) hx₁_upper
  -- the fields not listed are the fields of `h_adm` of the same name
  let D : Data P :=
    { h_adm with
      m, r, towerExp := s, levelPrime := g, N
      natX := x, natX₁ := ⌊exp W⌋₊, natB := b
      logX := log x, logX₁ := log ⌊exp W⌋₊, logB := log b
      bPlaces := T, piMBar := α, piN := β
      levelPrime_prime := h_adm.levelPrime_prime
      levelPrime_modEq_one_q₂_sq := h_adm.levelPrime_modEq_one
      levelPrime_injective := h_adm.levelPrime_injective
      N_modEq_one_q₂_sq := h_adm.N_modEq_one
      exp_logX := exp_log hx_pos
      exp_logX₁ := exp_log (mod_cast Nat.floor_pos.2 (one_le_exp (by linarith)))
      exp_logB := hb_eq
      constantBound_le := by linarith [h_scale.const_le, log_nonneg hW_one]
      mul_log_logB_le_logX := by linarith [h_scale.log_W_le]
      logX_le_logX₁ := by linarith [h_scale.mul_y_le_W]
      logX₁_le_logB := by linarith
      log_logX₁_le_log_logB := by linarith
      m_mem := hm_mem, r_mem := hr_mem
      exists_m_eq_two_pow := hm_pow, exists_r_eq_three_pow := hr_pow
      towerExp_le := hs, dvd_natB := hb_dvd
      placeClass_of_mem_bPlaces := h_adm.placeClass_eq_neg_one
      towerDeg_le_card_bPlaces_mul := h_adm.towerDeg_le
      levelPrime_mem i := by simpa only [hb_eq] using h_adm.levelPrime_mem i
      piMBar_mul_star := h_adm.α_mul_star, piN_mul_star := h_adm.β_mul_star }
  have h_fields : D.HasFields x W m r s b := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨D, h_fields, hx₁_lower, h_log_b⟩

/-- For `0 < ε < 1 / 100`, admissible data at `x` and `W = x ^ (ε / 6)` exist for every
sufficiently large integer `x`, combining Tau Ceti's ranks, scales, sparse labels, and uniform
prime windows. -/
private lemma Parameters.eventually_exists_isAdmissibleData (P : Parameters) {ε : ℝ}
    (hε : 0 < ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop,
      ∃ (m r s b : ℕ) (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ) (β : 𝓞 (P.E s)),
        P.IsAdmissibleData x ((x : ℝ) ^ (ε / 6)) m r s b T g α N β := by
  let Q := P.toTauCeti
  have hq₂ (s : ℕ) : Q.q₂ s = P.q₂ s := by rw [TauCeti.OneSidedBound.Parameters.q₂_def]; rfl
  obtain ⟨A, hbounds⟩ :=
    TauCeti.OneSidedBound.eventually_level_prime_window_bounds (33 * (P.q₀ * P.d)) hε
  have hWtop := tendsto_natCast_rpow_atTop (show 0 < ε / 6 by positivity)
  filter_upwards [Q.eventually_exists_admissible_sparse_labels 0 hε hε_lt, hbounds,
    Q.eventually_exists_prime_log_mem_Icc_modEq_one hε (A + 7),
    hWtop.eventually (TauCeti.OneSidedBound.eventually_log_window_bounds 0),
    hWtop.eventually (TauCeti.OneSidedBound.eventually_exists_auxiliary_prime_pair_norm P.K),
    eventually_gt_atTop 0, eventually_ge_atTop P.d] with
      x h_sparse h_end h_win h_window h_pair hx_pos hxd
  -- Unpack the ranks, scales, and sparse unit labels, then transport the places to `P.Φ s`.
  obtain ⟨e, e', x₁, b, S, he, -, hm, hr, hm', -, -, -, hq₂_le, hx₁, -, hb_pos, hb, -, hlogb,
    hlogb', -, hlogb_pow, hxx₁, hx₁b, -, hS_sparse, hS_class, hS_card⟩ := h_sparse
  set s := 22 * e
  set m := 2 ^ e
  set r := 3 ^ e'
  set W : ℝ := (x : ℝ) ^ (ε / 6)
  set L : ℝ := log b
  have hW6 : W ^ 6 = (x : ℝ) ^ ε := rpow_div_six_pow_six x ε
  have hlo : W ^ 6 ≤ L := hW6.trans_le hlogb
  obtain ⟨hW₁, -, -, hbW⟩ := h_window L hlo (hW6.symm ▸ hlogb')
  have hwin' (U : ℝ) (hU : U ∈ Set.Icc W (W ^ (A + 7))) :
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Set.Icc U (U + W) :=
    hq₂ s ▸ h_win s hq₂_le U ⟨(zero_le_one.trans hW₁).trans hU.1, hU.2⟩
  -- Choose the principal-level prime pair `p₀ ≠ p₁` with norm witness `α ∈ 𝓞 P.K`.
  have hQ : (discr P.K).natAbs ∣ P.q₂ s ^ 2 := by
    rw [P.natAbs_discr_K]
    exact (dvd_mul_left P.d (P.q₁ s)).trans (P.q₁_mul_d_dvd_q₂.trans (dvd_pow_self _ two_ne_zero))
  obtain ⟨p₀, p₁, hne, hp₀, hp₁, hmod₀, hmod₁, hp₀_mem, hp₁_mem, α, hα⟩ :=
    h_pair b (P.q₂ s ^ 2) hlo hbW hQ fun U hU ↦
      hwin' U ⟨hU.1, hU.2.trans (pow_le_pow_right₀ hW₁ (Nat.le_add_left 7 A))⟩
  -- Transport sparse labels and assemble the level window bounds for the prime `N`.
  obtain ⟨T, hT_class, hT_card, hT_sparse⟩ := P.exists_isSparse_of_units hS_sparse hS_class
  have hL₁ : 1 ≤ L := (one_le_rpow (Nat.one_le_cast.2 hx_pos) hε.le).trans hlogb
  obtain ⟨hL7, -, hW_sqrt, -, hcap⟩ := h_end (m := m) hq₂_le
    (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact hm'.le)
    hlogb ((pow_le_pow_right₀ hL₁ (by decide : 2 ≤ 100)).trans hlogb_pow)
  have hb_eq : exp L = b := exp_log (Nat.cast_pos.2 hb_pos)
  have hxx₁' : x ≤ x₁ := (Nat.le_self_pow (by decide : (10 ^ 6 : ℕ) ≠ 0) x).trans hxx₁
  have hb_ge : x₁ ≤ b := (Nat.le_self_pow (by decide : (10 ^ 6 : ℕ) ≠ 0) x₁).trans hx₁b
  let κ := P.placeWeight T x x₁ b
  have hκ (τ : P.Φ s) : (κ τ : ℝ) ∈ Set.Icc 1 (exp L) :=
    have h := ite_mul_div_mem_Icc hx_pos hxx₁' hb_ge (τ ∈ T)
    ⟨mod_cast h.1, hb_eq.symm ▸ mod_cast h.2⟩
  have hmem {p : ℕ} (h : p ∈ Set.Icc (b ^ 10) (b ^ 11)) :
      (p : ℝ) ∈ Set.Icc ((b : ℝ) ^ 10) ((b : ℝ) ^ 11) := ⟨mod_cast h.1, mod_cast h.2⟩
  have hM : ((p₀ * p₁ : ℕ) : ℝ) ∈ Set.Icc (exp L ^ 20) (exp L ^ 22) := by
    rw [hb_eq]
    exact ⟨by grw [Nat.cast_mul, ← (hmem hp₀_mem).1, ← (hmem hp₁_mem).1, ← pow_add],
      by grw [Nat.cast_mul, (hmem hp₀_mem).2, (hmem hp₁_mem).2, ← pow_add]⟩
  have hcond : (P.q₁ s * P.d : ℕ) ≤ exp L := hb_eq.symm ▸ mod_cast
    (Nat.mul_le_mul_left _ (hxd.trans hxx₁')).trans
      (Nat.le_of_dvd hb_pos (P.toTauCeti_q₁ s ▸ hb.1.1))
  have hm_two : 2 ≤ m := le_self_pow₀ (by decide) he.ne'
  have hU_mem := P.logLevelMin_mem_Icc hm_two hL7 hκ hM hcond
  have hU_win : P.logLevelMin s m κ (p₀ * p₁) L ∈ Set.Icc W (W ^ (A + 7)) :=
    ⟨(((le_self_pow₀ hW₁ (by decide : 6 ≠ 0)).trans hlo).trans
        (le_mul_of_one_le_left (zero_le_one.trans hL₁) (Nat.one_le_cast.2 (by omega)))).trans
        hU_mem.1,
      (hU_mem.2.trans hcap).trans (pow_le_pow_right₀ hW₁ (Nat.le_add_right A 7))⟩
  -- Choose the level prime `N` in the `logLevelMin` window with norm witness `β ∈ 𝓞 (P.E s)`.
  have hfour₁ : 4 ∣ P.q₁ s := (by decide : 4 ∣ 18480).trans (P.dvd_q₀.mul_right _)
  obtain ⟨N, hN, hN_mod, hN_log, β, hβ⟩ :=
    TauCeti.ThetaLift.exists_prime_log_mem_Icc_mul_complexConj_eq P.isPrimitiveRoot_zeta
      (NeZero.pos _) hfour₁ ((hfour₁.mul_right P.d).trans (P.q₁_mul_d_dvd_q₂.pow two_ne_zero))
      hU_win hwin'
  exact ⟨m, r, s, b, T, ![p₀, p₁], α, N, β,
    { isLeast_m := hm
      isLeast_r := by convert hr using 2; ext n; exact and_congr_right fun _ ↦ by norm_cast
      two_pow_eq := pow_mul' 2 22 e
      isLeast_b := by rw [← P.toTauCeti_q₁ s, ← hx₁, hW6]; exact hb
      placeClass_eq_neg_one := hT_class, towerDeg_le := hT_card.symm ▸ hS_card
      sparse := hT_sparse, levelPrime_prime := Fin.forall_fin_two.2 ⟨hp₀, hp₁⟩
      levelPrime_modEq_one := Fin.forall_fin_two.2 ⟨hmod₀, hmod₁⟩
      levelPrime_injective := Matrix.injective_pair_iff_ne.2 hne
      levelPrime_mem := Fin.forall_fin_two.2 ⟨hmem hp₀_mem, hmem hp₁_mem⟩
      α_mul_star := hα, N_prime := hN, N_modEq_one := hN_mod
      log_N_mem := by subst x₁; exact ⟨hN_log.1, hN_log.2.trans (add_le_add le_rfl hW_sqrt)⟩
      β_mul_star := hβ }⟩

/-- **Existence of the data.** A term `D : Data P` consists of integer scales `x`, `x₁`, `b` with
`(log b) ^ 100 ≤ x`, `x ^ 1000 ≤ x₁` and `x₁ ^ 100 ≤ b`, ranks `m`, `r`, the exponent `s` with
`2 ^ s = m ^ 22`, a large sparse set of infinite places of `E = K(ζ_{q₁})`, and primes `p₀ ≠ p₁`,
`N` of prescribed size and residue with `p₀ p₁ = α ᾱ` in `K = P.K` and `N = β β̄` in `E`. For
`0 < ε < 1 / 100` such a `D` exists at every large integer `x`, with `x₁ = ⌊exp (x ^ (ε / 6))⌋` and
`b` the least multiple of `q₁ x₁` that exceeds `exp (x ^ ε)`; `m` is the least power of `2` with
`m ≥ √x` and `r` the least power of `3` with `r ≥ x⁵`. Then `x ^ (ε / 6) - 1 ≤ log x₁` and
`x ^ ε ≤ log b ≤ x ^ ε + 1`. -/
theorem eventually_exists_data (P : Parameters) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P,
      D.natX = x ∧
      D.natX₁ = ⌊exp ((x : ℝ) ^ (ε / 6))⌋₊ ∧
      IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp ((x : ℝ) ^ ε) < b} D.natB ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ √x ≤ n} D.m ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ n} D.r ∧
      (x : ℝ) ^ (ε / 6) - 1 ≤ D.logX₁ ∧
      D.logB ∈ Set.Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) := by
  obtain ⟨n, h_scale⟩ := P.exists_eventually_isLargeScale hε hε_lt
  filter_upwards [h_scale, P.eventually_exists_isAdmissibleData hε hε_lt]
    with x hx ⟨m, r, s, b, T, g, α, N, β, h_adm⟩
  -- admissible data exist, and they are the fields of the data `D`
  obtain ⟨D, h_fields, h_logX₁, h_logB⟩ := h_adm.exists_hasFields hx
  obtain rfl : D.m = m := h_fields.m_eq
  obtain rfl : D.r = r := h_fields.r_eq
  obtain rfl : D.natB = b := h_fields.natB_eq
  obtain rfl : D.towerExp = s := h_fields.towerExp_eq
  have h_natB : IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp ((x : ℝ) ^ ε) < b} D.natB := by
    simpa only [h_fields.natX₁_eq, rpow_div_six_pow_six] using h_adm.isLeast_b
  exact ⟨D, h_fields.natX_eq, h_fields.natX₁_eq, h_natB, h_adm.isLeast_m, h_adm.isLeast_r, h_logX₁,
    by simpa only [rpow_div_six_pow_six] using h_logB⟩

end New
