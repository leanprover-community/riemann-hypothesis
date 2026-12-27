module

import Mathlib.Algebra.Ring.IsFormallyReal
public import New.UpperBound.Objects.Columns
public import New.UpperBound.Size.PrimeMeasures
import New.UpperBound.Size.ClassCount
import TauCeti.NumberTheory.Chebyshev.Mertens.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AllowedLoss

/-!
# Numerical inequalities between the parameters of the data

This file proves explicit identities and inequalities between the parameters of the data `D`,
which are used to bound heights and indices. It groups the von Mangoldt sum prime by prime,
bounds the rows of the diagrams and the size of jets, computes the norm of `D.piMBar`, bounds the
number of classes at levels that contain a principal level, and bounds the sum of the allowed
losses. Here `s_p(y, σ)` is `New.Data.localPrimeSum p y σ`, and `κ(τ)` is the weight `D.weight τ`
of an infinite place `τ` (not the column count `D.columnCount τ h`).

## Main definitions and results

* `New.Data.primeSum_eq_sum_localPrimeSum` groups the von Mangoldt sum `New.Data.primeSum` by prime.
* `New.Data.card_stdClasses_le_exp_mul_log`, `New.Data.card_stdClasses_le_exp`: bounds for the
  number of classes of the definite unitary group at a level `K` that contains a given principal
  level.
* `New.Data.card_stdClasses_chosenLevel_le_exp`: the resulting bound for the number of classes of
  `U(1)` at the level `D.chosenLevel`.
* `New.Data.sum_allowedLoss_mul_log_le`: the losses `New.Data.allowedLoss p`, weighted by `log p`,
  add up to at most `256 f a log b`.
* `New.Data.sum_indexLoss_mul_log_le`: the weighted colengths cost at most `17 f a log x₁`.

Notions from other files:
* `New.StdClasses K`: the double cosets `Γ \ G_f / K` of the finite adelic unitary group `G_f` of
  the form `∑ x_i \bar x_i` by its rational points `Γ` and a subgroup `K`.
* `New.Data`: the parameters `x`, `x₁`, `a`, `b`, `m`, `N`, … of the construction; `D.E` is its CM
  field, which contains `P.K = ℚ(√-d)` and has `D.f` infinite places.
* `New.Data.loss`: `16 f a / p`, times `m` if `p ≡ ±1` mod `m`.

## Relation to the literature

See `Lib.Adelic.Reduction.FiniteVolume` for sources. See
`New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

@[expose] public section

noncomputable section

section SizeEstimates

namespace New.Data

open Nat ArithmeticFunction Finset Real NumberField Space NeZero Subgroup

variable {P : Parameters} (D : Data P)

/-! ### The von Mangoldt sum, prime by prime -/

/-- The set of primes `p < x₁` with Legendre symbol `(p / d) ≠ 1`, that is the primes below `x₁`
that do not split in `K = ℚ(√-d)`. -/
abbrev smallNonsplitPrimes : Finset ℕ := {p ∈ range ⌈D.x₁⌉₊ | Nat.Prime p ∧ chiK P.d p ≠ 1}

/-- For a natural number `p ≥ x₁` and `y ≤ a` the local term `D.localPrimeSum p y σ` vanishes,
since every weight is at least `a / x₁`. -/
lemma localPrimeSum_eq_zero {p : ℕ} (hp : D.x₁ ≤ p) {y : ℝ} (hy : y ≤ D.a) (σ : D.Φ) :
    D.localPrimeSum p y σ = 0 := by
  simp +contextual [localPrimeSum, mem_positivePartnerExponents, fun (e : ℕ) (he : 0 < e) ↦
    D.posPart_div_sub_weight_eq_zero hy
      (hp.trans (le_self_pow₀ (le_trans D.le_of_hasLogBound hp) he.ne'))]

/-- The gain `D.gain p`, which is `m` times a sum of local terms `s_p`, is zero if `p` splits in
`K`, that is `χ_K(p) = 1`, or if `p ≥ x₁`. -/
lemma gain_eq_zero {p : ℕ} (hp : chiK P.d p = 1 ∨ D.x₁ ≤ p) : D.gain p = 0 := by
  have h_local_zero {y : ℝ} (hy : y ≤ D.a) (σ : D.Φ) : D.localPrimeSum p y σ = 0 := by
    rcases hp with h_split | h_large
    · simp [localPrimeSum, positivePartnerExponents_of_split h_split]
    · exact D.localPrimeSum_eq_zero h_large hy σ
  simp [gain, localPrimeSumTotal, h_local_zero le_rfl,
    fun σ : D.Φ ↦ h_local_zero (y := D.weight σ) D.le_of_hasLogBound σ]

/-- The prime sum `D.primeSum y σ = ∑_{1 ≤ ν ≤ a} Λ(ν) (1 - χ_K(ν)) (y / ν - κ(-ν σ))₊`, grouped by
primes. The admissible data `D` give an integer `a`, a real number `x₁` and a weight `κ ≥ a / x₁` on
the group `D.Φ` of infinite places of the field `D.E`, identified with `(ℤ/q₁)ˣ`. Here `-ν σ` is
`D.placeOfInt (-ν) * σ`, where `D.placeOfInt (-ν)` is the place of the class of `-ν` if `ν` is prime
to `q₁` and the identity place otherwise, and `χ_K` is the Legendre symbol modulo the prime
`d = P.d`. For `y ≤ a` the terms with `ν ≥ x₁` vanish, and for `U ≥ x₁` the sum is that of
`2 s_p(y, σ) log p` over the primes `p < U`. -/
lemma primeSum_eq_sum_localPrimeSum {U : ℕ} (hU : ⌈D.x₁⌉₊ ≤ U) {y : ℝ} (σ : D.Φ) (hy : y ≤ D.a) :
    D.primeSum y σ = ∑ p ∈ range U with p.Prime, 2 * D.localPrimeSum p y σ * Real.log p := by
  -- The positive-part kernel vanishes from the ceiling of x₁ onwards.
  let V := ⌈D.x₁⌉₊
  have hV : V ≤ D.a := D.nat_le_of_hasLogBound
  have h_cut {n : ℕ} (hn : V - 1 < n) :
      (y / n - D.weight (D.placeOfInt (-n) * σ))⁺ = 0 :=
    D.posPart_div_sub_weight_eq_zero hy (ceil_le.mp (by omega : V ≤ n)) _
  rw [← Nat.primesBelow_eq_filter_range]
  calc
    D.primeSum y σ = ∑ p ∈ Nat.primesBelow V, 2 * D.localPrimeSum p y σ * Real.log p := by
      simpa [Nat.primesBelow_eq_primesLE_sub_one, D.localPrimeSum_eq_legendreSum,
        primeSum, lambdaKResidueClass, Unique.eq_default, chiK_eq_legendreSym, mul_right_comm]
        using TauCeti.OneSidedBound.sum_vonMangoldt_mul_one_sub_legendreSym_eq_sum_localPrimeSum
          P.d ((Nat.sub_le V 1).trans hV) (fun n hn _ ↦ h_cut hn)
    -- Adding primes from V to U leaves the sum unchanged since their local terms vanish.
    _ = _ := sum_subset (Nat.primesBelow_mono hU) fun p hp hnot ↦ by
      have hpV : V ≤ p := le_of_not_gt fun h ↦ hnot
        (Nat.mem_primesBelow.mpr ⟨h, (Nat.mem_primesBelow.mp hp).2⟩)
      rw [D.localPrimeSum_eq_zero (ceil_le.mp hpV) hy, mul_zero, zero_mul]

/-- The number `D.localPrimeSumTotal p`, the sum over the infinite places `τ` of the local terms
`D.localPrimeSum p (D.weight τ) τ`, is nonnegative. -/
lemma localPrimeSumTotal_nonneg (p : ℕ) : 0 ≤ D.localPrimeSumTotal p := by
  refine sum_nonneg fun σ _ ↦ mul_nonneg (piPrimeValuation_pos P.d p).le (tsum_nonneg fun e ↦ ?_)
  positivity

/-- The admissible data `D` give an integer `a` and a weight `κ = D.weight` on the group `D.Φ` of
infinite places of the field `D.E`, identified with `(ℤ/q₁)ˣ`. Let `χ_K` be the Legendre symbol
modulo the prime `d = P.d`, and for a place `τ` put `g_τ(ν) = (1 - χ_K(ν)) (κ(τ) / ν - κ(-ν τ))₊`.
For a prime `p` the number `F(p) = D.localPrimeSumTotal p` is `∑_τ ∑_{e ≥ 1} g_τ(p ^ e) / 2`, and
`D.primeSum κ(τ) τ` is `∑_{1 ≤ ν ≤ a} Λ(ν) g_τ(ν)`. For every finite set `T` of primes,
`∑_{p ∈ T} 2 F(p) log p ≤ ∑_τ D.primeSum κ(τ) τ`. -/
lemma sum_localPrimeSumTotal_mul_log_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, 2 • (D.localPrimeSumTotal p * Real.log p) ≤ ∑ τ : D.Φ, D.primeSum (D.weight τ) τ := by
  -- Enlarge `T` to all primes below a bound `U ≥ x₁`, where equality holds.
  obtain ⟨U, hU⟩ : ∃ U : ℕ, T.sup id ⊔ ⌈D.x₁⌉₊ < U := exists_gt _
  have h_subset : T ⊆ {p ∈ range U | p.Prime} := fun p hp ↦ by
    simpa [hT p hp] using (le_sup (f := id) hp).trans_lt (le_sup_left.trans_lt hU)
  have h_prime_sum (τ : D.Φ) : D.primeSum (D.weight τ) τ =
      ∑ p ∈ range U with p.Prime, 2 * D.localPrimeSum p (D.weight τ) τ * Real.log p :=
    D.primeSum_eq_sum_localPrimeSum (le_sup_right.trans hU.le) τ D.le_of_hasLogBound
  calc ∑ p ∈ T, 2 • (D.localPrimeSumTotal p * Real.log p)
      ≤ ∑ p ∈ range U with p.Prime, 2 • (D.localPrimeSumTotal p * Real.log p) :=
        sum_le_sum_of_subset_of_nonneg h_subset fun p _ _ ↦
          nsmul_nonneg (mul_nonneg (D.localPrimeSumTotal_nonneg p) (Real.log_natCast_nonneg p)) 2
    _ = ∑ τ : D.Φ, D.primeSum (D.weight τ) τ := by
        simp only [h_prime_sum, localPrimeSumTotal, sum_mul, smul_sum, nsmul_eq_mul, Nat.cast_ofNat,
          mul_assoc]
        exact sum_comm

/-! ### Rows of the diagrams, the norm of `piMBar` and the size of jets -/

/-- The main length of row `i` of a lift diagram at the place `τ`: the number `D.columnCount τ 1` of
columns of height `1` for the first row (`i = 0`), the weight `κ(τ) = D.weight τ` for the next
`k - 1` rows, and `0` for the others. -/
def rowMainLength (τ : D.Φ) (i : ℕ) : ℕ :=
  if i = 0 then D.columnCount τ 1 else if i < D.k then D.weight τ else 0

/-- The number of boxes by which row `i` of a lift diagram may exceed its main length:
`b + offWeight + halfGap ^ 2` for the first row (`i = 0`) and `halfGap ^ 2` for the others. Here
`b = D.natB`, `offWeight = ⌊a / ⌊x₁⌋⌋` and `halfGap = D.r ^ 8` is half the gap `D.gap`. -/
def rowSlack (i : ℕ) : ℕ :=
  (if i = 0 then D.natB + D.offWeight else 0) + D.halfGap ^ 2

/-- The admissible data `D` give the number `m` of lifts, the rank `k` of the first space, index
sets `D.X j` of sizes `n_j = k + j (t + 1)`, and a weight `κ = D.weight` on the set `D.Φ` of
infinite places of the field `D.E`, with values at least `a / x₁`. For a place `τ` the number
`D.columnCount τ h` is the number of columns of height `h` in the highest weight at `τ` of the forms
on the definite space of rank `n_j`. Let `j < m`, and take the Young diagram at `τ` with these
columns for all `h < n_{j+1}`. Then row `i`, counted from `0`, has length at most
`D.rowMainLength τ i + D.rowSlack i`. -/
lemma diagramWeight_le_rowMainLength_add_rowSlack {j : ℕ} (hj : j < D.m) (τ : D.Φ) (i : ℕ) :
    diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) ≤
      D.rowMainLength τ i + D.rowSlack i := by
  have h_rows : (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) : ℤ) ≤
      if i = 0 then (D.columnCount τ 1 + D.liftWeight (j + 1) τ : ℤ)
      else if i < D.k then (D.liftWeight (j + 1) τ : ℤ) else (D.m * D.gap : ℕ) := by
    rw [cast_diagramWeight_columnCount, columnCount_one, Nat.cast_mul]
    exact D.liftDiagram_le τ hj i
  have h_weight : D.liftWeight (j + 1) τ ≤ D.weight τ + D.m * D.gap + D.halfGap := by
    grw [liftWeight_eq, show j + 1 ≤ D.m from hj]
  have h_weight_le_natB : D.weight τ ≤ D.natB + D.offWeight := D.weight_le_natB_add_offWeight τ
  have h_gap_le : D.m * D.gap + D.halfGap ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
  rw [rowMainLength, rowSlack]
  -- In each of the three ranges of `i` the bound is linear in the four facts above.
  split_ifs at h_rows ⊢ <;> omega

/-- The integer `D.piMBar` of `K ⊆ ℂ` has norm `M = D.M`, so the image of its conjugate under any
automorphism `σ` of `ℂ` has squared absolute value `M`. -/
lemma norm_map_star_piMBar_sq (σ : ℂ ≃+* ℂ) : ‖σ (star (D.piMBar : P.K).val)‖ ^ 2 = D.M := by
  let ι : P.K →+* ℂ := σ.toRingHom.comp (ComplexEmbedding.conjugate P.K.val.toRingHom)
  have hι (z : P.K) : ι z = σ (star z.val) := rfl
  have h_norm : (D.piMBar : P.K) * star (D.piMBar : P.K) = D.M := by
    simpa [M] using congrArg (algebraMap (𝓞 P.K) P.K) D.piMBar_mul_star
  have h_conj : ‖ι (star (D.piMBar : P.K))‖ = ‖ι D.piMBar‖ := by simp
  calc ‖σ (star (D.piMBar : P.K).val)‖ ^ 2
    _ = ‖ι D.piMBar‖ * ‖ι (star (D.piMBar : P.K))‖ := by rw [h_conj, hι, sq]
    _ = D.M := by rw [← norm_mul, ← map_mul, h_norm, map_natCast, Complex.norm_natCast]

/-- Let `M = D.M = p₀ p₁` be the product of the two level primes of the data, let `E = D.E` and let
`Ω = P.bigOmega D.towerExp = exp (γ - Re L'/L(1, χ_K)) · 2π / rd_E`, with `γ` Euler's constant and
`rd_E` the root discriminant of `E`. For `l ≤ r + e` the jet size
`D.jetSize l = log l! + l log (M / Ω)`, which measures a derivative of order `l`, is at most
`D.jetSize r + e (log (r + e + 1) + log (M / Ω))`. -/
lemma jetSize_le_add {l r e : ℕ} (hl : l ≤ r + e) :
    D.jetSize l ≤
      D.jetSize r + (Real.log (↑(r + e) + 1) + Real.log (D.M / P.bigOmega D.towerExp)) * e := by
  -- `(r + e)!` is `r!` times `e` factors, each at most `r + e + 1`.
  have h_fact : l ! ≤ r ! * (r + e + 1) ^ e := calc
    l ! ≤ (r + e)! := factorial_le hl
    _ = r ! * (r + 1).ascFactorial e := (factorial_mul_ascFactorial r e).symm
    _ ≤ _ := by grw [ascFactorial_le_pow_add, (r + e).le_succ]
  have h_log_fact : Real.log l ! ≤ Real.log r ! + e * Real.log (↑(r + e) + 1) := by
    simpa (disch := positivity) [log_mul] using log_le_log (by positivity) (cast_le.2 h_fact)
  have h_linear : l * Real.log (D.M / P.bigOmega D.towerExp) ≤
      (r + e) * Real.log (D.M / P.bigOmega D.towerExp) :=
    mul_le_mul_of_nonneg_right (mod_cast hl) (log_nonneg D.le_of_hasLogBound)
  rw [jetSize, jetSize]
  linarith

/-! ### Class counts -/

/-- The admissible data `D` give a CM field `E = D.E`, the length `x = D.x` of the prime sum, the
number `m = D.m` of lifts and the rank `n_m = D.n D.m` of the last lift. Let `G ≥ 1` be an integer,
`n` an index set of size at most `2 n_m`, and `G_f` the finite adelic unitary group over `E` of the
form `∑_{i ∈ n} z_i \bar z_i`. If a subgroup `K` of `G_f` contains the principal congruence subgroup
of level `G`, then there are at most `exp (x ^ 29 (1 + log G))` double cosets `Γ \ G_f / K`. -/
lemma card_stdClasses_le_exp_mul_log {n : Type} [Fintype n] [DecidableEq n]
    {K : Subgroup (Gf D.E n)} (G : ℕ) [NeZero G] (hn : Fintype.card n ≤ 2 * D.n D.m)
    (hK : principalLevel n (G : 𝓞 D.E) ≤ K) :
    Nat.card (StdClasses K) ≤ exp (D.x ^ 29 * (1 + Real.log G)) := by
  have : Fact ((G : 𝓞 D.E) ≠ 0) := ⟨NeZero.out⟩
  have h_index_ne : (principalLevel n (G : 𝓞 D.E)).relIndex (stdLevel D.E n) ≠ 0 :=
    relIndex_ne_zero_of_isLevel _
  have : (K.subgroupOf (stdLevel D.E n)).FiniteIndex :=
    ⟨fun h_zero ↦ h_index_ne (relIndex_eq_zero_of_le_left hK h_zero)⟩
  -- Bound the classes by the standard-level class number times the relative index,
  -- then insert the principal-level index and class-number bounds and take logarithms.
  grw [card_le_card_of_surjective _ (surjective_doubleCoset_mk_mul _ (stdLevel D.E n) K),
    card_prod, ← index, ← relIndex, relIndex_le_of_le_left hK h_index_ne,
    relIndex_principalLevel_le NeZero.out, absNorm_span_natCast_eq_pow_numInfPlaces,
    card_stdClasses_le P.conductor_mem_differentIdeal,
    shortBasisConst, hn, hn, ← le_exp_of_log_le] <;>
    simp only [← mul_assoc, cast_mul, cast_pow, ne_eq, ne, not_false_eq_true, log_mul,
      Real.log_pow, mul_add, mul_one, NeZero.pos]
  -- The remaining logarithmic terms are controlled by the admissible data.
  gcongr <;> exact D.le_of_hasLogBound (by scale_split D)

/-- The admissible data `D` give a CM field `E = D.E`, the length `x = D.x` of the prime sum, the
level primes with product `M = D.M`, a further prime level `N = D.N`, and integers `D.piM`, `D.piN`
of `E` whose products with their conjugates are `M` and `N`. Let `n` be an index set with at most
`n_m = D.n D.m` elements and `G_f` the finite adelic unitary group over `E` of the form
`∑_{i ∈ n} z_i \bar z_i`, with group `Γ` of rational points. If a subgroup `K` of `G_f` contains the
principal congruence subgroup of level `D.piM * D.piN`, then there are at most `exp (x ^ 30)` double
cosets `Γ \ G_f / K`. -/
lemma card_stdClasses_le_exp {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf D.E n)}
    (hK : principalLevel n (D.piM * D.piN) ≤ K) (hn : Fintype.card n ≤ D.n D.m) :
    Nat.card (StdClasses K) ≤ exp (D.x ^ 30) := by
  -- `K` contains the principal level of `M * N`, which is `piM * piN` times its conjugate.
  have h_dvd : D.piM * D.piN ∣ ↑(D.M * D.N) := by
    simp [← piM_mul_star, ← piN_mul_star, mul_dvd_mul]
  calc (Nat.card (StdClasses K) : ℝ)
    _ ≤ exp (D.x ^ 29 * (1 + .log ↑(D.M * D.N))) := D.card_stdClasses_le_exp_mul_log _
      (by lia) ((principalLevel_le_of_dvd h_dvd).trans hK)
    _ ≤ exp (D.x ^ 30) := by simpa using D.le_of_hasLogBound

/-- The class number of `U(1)` at the level `D.chosenLevel` (the number of double cosets
`StdClasses`) is at most `exp (x ^ 30)`. -/
lemma card_stdClasses_chosenLevel_le_exp :
    Nat.card (StdClasses (n := Unit) D.chosenLevel) ≤ exp (D.x ^ 30) :=
  D.card_stdClasses_le_exp (D.principalLevel_le_chosenLevel (dvd_mul_right ..))
    (Fintype.card_unit.trans_le D.nat_le_of_hasLogBound)

/-! ### The sum of the allowed losses -/

/-- The allowed loss at `p`: it is `2 · D.loss p` for a non-split prime `p < x₁`, else `2 m f b` if
`p` is the level `N`, and `0` otherwise. -/
def allowedLoss (p : ℕ) : ℝ :=
  if p ∈ D.smallNonsplitPrimes then 2 * D.loss p else if p = D.N then (2 * D.m * D.f * D.b : ℝ) else
    0

/-- The allowed loss `D.allowedLoss p` is nonnegative. -/
lemma allowedLoss_nonneg (p : ℕ) : 0 ≤ D.allowedLoss p := by
  unfold allowedLoss loss
  positivity

/-- At a small nonsplit prime the local proof uses `16` in place of `(log b)²`.
Rescale Tau Ceti's allowance by this ratio and pay for the level prime separately. -/
private lemma allowedLoss_mul_log_le (p : ℕ) :
    D.allowedLoss p * Real.log p ≤
      16 / D.logB ^ 2 * (TauCeti.OneSidedBound.allowedLoss P.d D.natX₁ D.m D.N D.f D.a
        D.natB p * Real.log p) + if p = D.N then 2 * D.m * D.f * D.b * Real.log D.N else 0 := by
  have h_log : 0 < D.logB := HasLogBound.pos D
  by_cases hp : p ∈ D.smallNonsplitPrimes
  · have h_small : p.Prime ∧ p < D.natX₁ ∧ legendreSym P.d p ≠ 1 := by
      simpa [smallNonsplitPrimes, x₁, D.exp_logX₁, chiK_eq_legendreSym, and_left_comm] using hp
    refine le_add_of_le_of_nonneg ?_ (by split <;> positivity)
    rw [allowedLoss, ite_eq_left hp, TauCeti.OneSidedBound.allowedLoss_def, ite_eq_left h_small,
      loss, TauCeti.OneSidedBound.primeLoss_def, ← D.exp_logB, log_exp,
      apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_one, IsPlusMinusOneModLifts]
    apply le_of_eq
    field_simp
    ac_rfl
  · rw [allowedLoss, ite_eq_right hp]
    have h_nonneg :=
      TauCeti.OneSidedBound.allowedLoss_nonneg P.d D.natX₁ D.m D.N D.f D.a D.natB p
    refine le_add_of_nonneg_of_le (by positivity) ?_
    split_ifs with h <;> simp [*]

/-- The cost of the level prime is linear in `log b` since `m² ≤ 4x` and `a = xb`. -/
private lemma level_loss_mul_log_le (h_m : D.m ^ 2 ≤ 4 * D.natX) :
    2 * D.m * D.f * D.b * Real.log D.N ≤ 240 * D.f * D.a * D.logB := by
  have h_log : 0 < D.logB := HasLogBound.pos D
  have hm : (D.m : ℝ) ^ 2 ≤ 4 * D.x := by
    rw [x, D.exp_logX]
    exact_mod_cast h_m
  calc
    _ ≤ 2 * D.m * D.f * D.b * (30 * D.m * D.logB) := by grw [D.log_N_mem_Icc.2]
    _ = 60 * D.f * D.b * D.logB * (D.m : ℝ) ^ 2 := by ring
    _ ≤ 60 * D.f * D.b * D.logB * (4 * D.x) := by gcongr
    _ = _ := by rw [D.cast_a]; ring

/-- For the logarithmically weighted local losses, the small primes contribute at most
`16 f a log b` and the level prime at most `240 f a log b`. -/
lemma sum_allowedLoss_mul_log_le (U : Finset ℕ) :
    ∑ p ∈ U, D.allowedLoss p * Real.log p ≤ 256 * D.f * D.a * D.logB := by
  have h_logB : Real.log D.natB = D.logB := by rw [← D.exp_logB, log_exp]
  have h_logX₁ : Real.log D.natX₁ = D.logX₁ := by rw [← D.exp_logX₁, log_exp]
  have h_logB_pos : 0 < D.logB := by scale_arith D
  have h_logX₁_pos : 0 < D.logX₁ := by scale_arith D
  have h_large : 64 ≤ Real.log D.natB := by
    rw [h_logB]
    have h_log := Real.log_le_sub_one_of_pos h_logB_pos
    scale_arith D
  have h_scale : Real.log D.natX₁ ^ 6 ≤ Real.log D.natB := by
    rw [h_logX₁, h_logB, ← Real.exp_log h_logX₁_pos, ← Real.exp_natCast_mul, Nat.cast_ofNat]
    exact (Real.exp_le_exp.mpr D.log_logX₁_le_log_logB).trans_eq (Real.exp_log h_logB_pos)
  have h_m : D.m ^ 2 ≤ 4 * D.natX := by
    have h_square := pow_le_pow_left₀ (show 0 ≤ (D.m : ℝ) by positivity) D.m_mem.2 2
    rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (D.logX / 2) = D.logX by ring, D.exp_logX] at h_square
    exact_mod_cast (show (D.m : ℝ) ^ 2 ≤ 4 * (D.natX : ℝ) by linarith)
  have h_level : Real.log D.N ≤ 30 * D.m * Real.log D.natB := by
    rw [h_logB]
    exact D.log_N_mem_Icc.2
  have h_sum := TauCeti.OneSidedBound.sum_allowedLoss_mul_log_le (f := D.f) P.d U
    h_large h_scale h_m h_level
  rw [h_logB, ← a] at h_sum
  refine (sum_le_sum fun p _ ↦ D.allowedLoss_mul_log_le p).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq']
  have hN : (if D.N ∈ U then 2 * D.m * D.f * D.b * Real.log D.N else 0) ≤
      240 * D.f * D.a * D.logB := by
    split
    · exact D.level_loss_mul_log_le h_m
    · positivity
  grw [h_sum, hN]
  apply le_of_eq
  field_simp
  ring

/-! ### The colength allowance -/

open scoped Classical in
/-- A non-exceptional prime away from the level costs nothing in colength. At an
exceptional prime the Hecke estimate has no factor `m`, since `p ≢ ±1` modulo `m`.
At the level the mean-degree bound pays for `log N`. -/
def indexLoss (p : ℕ) : ℝ :=
  if p ∈ D.smallNonsplitPrimes ∧ D.IsExceptional p then 16 * D.f * (D.a : ℝ) / p
  else if p = D.N then D.f * (D.a : ℝ) / Real.log D.N else 0

lemma indexLoss_nonneg (p : ℕ) : 0 ≤ D.indexLoss p := by
  have hN : 0 < Real.log D.N := HasLogBound.pos D
  unfold indexLoss
  split_ifs <;> positivity

private lemma indexLoss_mul_log_le (p : ℕ) :
    D.indexLoss p * Real.log p ≤
      (if p ∈ primesLE D.natX₁ then 16 * D.f * D.a * (Real.log p / p) else 0) +
        if p = D.N then D.f * (D.a : ℝ) else 0 := by
  rw [indexLoss]
  split
  next h =>
    have hp : p ∈ primesLE D.natX₁ := by
      obtain ⟨hmem, hprime, -⟩ := mem_filter.mp h.1
      rw [mem_range, x₁, D.exp_logX₁, Nat.ceil_natCast] at hmem
      exact mem_primesLE.mpr ⟨hmem.le, hprime⟩
    rw [ite_eq_left hp]
    refine le_add_of_le_of_nonneg (le_of_eq ?_) (by split <;> positivity)
    ring
  · refine le_add_of_nonneg_of_le (by split <;> positivity) ?_
    split
    next h =>
      subst p
      exact (div_mul_cancel₀ _ (HasLogBound.pos D : 0 < Real.log D.N).ne').le
    · simp

/-- The logarithmically weighted colength at the level costs at most `f a`. The rest
comes from exceptional primes below `x₁` and is controlled by Mertens' first theorem. -/
lemma sum_indexLoss_mul_log_le (U : Finset ℕ) :
    ∑ p ∈ U, D.indexLoss p * Real.log p ≤ 17 * D.f * D.a * D.logX₁ := by
  have hx : 113 ≤ D.logX₁ := by scale_arith D
  have hx₁ : 1 ≤ (D.natX₁ : ℝ) := by
    rw [← D.exp_logX₁]
    exact Real.one_le_exp_iff.mpr (by linarith)
  have hm := Chebyshev.sum_primesLE_log_div_le hx₁
  rw [Nat.floor_natCast, ← D.exp_logX₁, Real.log_exp] at hm
  have hsum : ∑ p ∈ U.filter (· ∈ primesLE D.natX₁), Real.log p / p ≤
      D.logX₁ + (Real.log 4 + 4) :=
    (sum_le_sum_of_subset_of_nonneg (fun p h ↦ (mem_filter.mp h).2)
      (fun p _ _ ↦ div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))).trans hm
  refine (sum_le_sum fun p _ ↦ D.indexLoss_mul_log_le p).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← mul_sum, sum_ite_eq']
  have hN : (if D.N ∈ U then D.f * (D.a : ℝ) else 0) ≤ D.f * (D.a : ℝ) := by
    split
    · exact le_rfl
    · positivity
  grw [hsum, hN]
  have h : 16 * (D.logX₁ + (Real.log 4 + 4)) + 1 ≤ 17 * D.logX₁ := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  linear_combination (D.f : ℝ) * D.a * h

end New.Data

end SizeEstimates

end
