module

import TauCeti.NumberTheory.ComplexMultiplication.NormPairClosure

public import Mathlib.NumberTheory.Padics.AddChar
public import Mathlib.Topology.Algebra.Ring.Compact -- shake: keep (needed public by an exposed definition)
public import Lib.ClassField.Places.ValuationSubrings
public import Lib.General.NumberTheory.CoefficientRings
public import Lib.PadicHodge.PeriodRings.AxTheorem
public import Lib.Cohomology.Etale.Basic
public import Lib.General.NumberTheory.ImaginaryQuadraticField

/-!
# Roots of unity as limits and the ℓ-adic valuation

The first section approximates the roots of unity ζ in ℂ_p with ζ^{q_p} = ζ by images of
integers of K = ℚ(√−d). The second collects properties of the ℓ-adic valuation and of coefficient
rings.

* `quadInt d` is the ring of integers of K inside ℂ, and a `PadicPlace p` fixes a map ιₚ : ℂ → ℂ_p.
* `primeNorm d p` is the number q_p, equal to p² if the Legendre symbol `chiK d p` = (p/d) is −1 and
  to p otherwise.
* v = `New.ellVal` is the normalised valuation on ℚ̄_ℓ = `PadicAlgCl ℓ`, truncated to 0 on elements
  of norm at least 1, so that its values lie in [0, ∞].
* O denotes a ring in `New.CoeffRing ℓ`: the ring of integers of a finite Galois extension of ℚ_ℓ
  inside ℚ̄_ℓ. `ThePrime ℓ` says that ℓ is prime.

## Main definitions and results

* `New.mem_normPairClosure_of_pow_eq`: an element `ζ` of `ℂ_p` with `ζ ^ q_p = ζ` is a
  limit of images of integers `α` of `K`, in such a way that the image of `α ᾱ` tends to
  `ζ ^ (p + 1)`.
* `New.CoeffRing.normLength`, `New.CoeffRing.normLength_addVal`: the rescaling of lengths of
  O-modules that sends the additive valuation of x to v(x), so that they become comparable for
  different O.
* `New.CoeffRing.eventually_exists_isPrimitiveRoot`: all large O hold a primitive k-th root of
  unity.

## Relation to the literature

Known result: Teichmüller representatives as limits of powers. Source: Serre, Local Fields, Chapter
II.
-/

@[expose] public section

namespace New

/-!
## Roots of unity as limits of integers of `K`

Proof idea: lift the residue of `ζ` to an integer `a` of `K` and take the powers `a ^ q_p ^ n`.
-/

section TeichmullerLimits

open Complex QuadField ComplexConjugate
variable {p : ℕ} [hp : Fact p.Prime]

variable (d : ℕ) [PrimeSevenModEight d]

/-- The element `I * √d` lies in `quadInt d`. -/
lemma I_mul_sqrt_mem_quadInt : I * √d ∈ quadInt d := ⟨sqrtNegDInt d, by simp [two_mul]⟩

variable [PadicPlace p]

omit [PrimeSevenModEight d] in
/-- The image of `I * √d` under `ιₚ` squares to `-d`. -/
lemma map_I_mul_sqrt_sq : ιₚ (I * √d) ^ 2 = -d := by
  simpa using congrArg (fun w : QuadField d ↦ ιₚ (w : ℂ)) (sqrtNegD_sq d)

/-- The closure in `ℂ_p²` of the set of images under `ιₚ` of the pairs `(α, α ᾱ)`, with `α` an
integer of `K = ℚ(√-d)`. -/
noncomputable def normPairClosure : Set (ℂ_[p] × ℂ_[p]) :=
  closure {(ιₚ a, ιₚ (a * conj a)) | a ∈ quadInt d}

/-- For a prime `d ≡ 7 mod 8`, the embedded quadratic order `ℤ[(-d + √-d) / 2]` lies in
`quadInt d`, the image of `𝓞 (QuadField d)` in `ℂ`. -/
private lemma complexOrder_subset_quadInt (hD : (-(d : ℤ)) % 4 = 0 ∨ (-(d : ℤ)) % 4 = 1) :
    (TauCeti.QuadraticOrder.complexOrder (-d) (by simp) hD : Set ℂ) ⊆ (quadInt d : Set ℂ) := by
  -- The generator `(-d + √-d) / 2` equals `betaK d - (d + 1) / 2` in `𝓞 (QuadField d)`.
  have hgen : TauCeti.QuadraticOrder.complexGenerator (-d) ∈ quadInt d := by
    refine ⟨betaK d - ((d + 1) / 2 : ℕ), ?_⟩
    have h2 : 2 ∣ d + 1 := dvd_trans (by decide : 2 ∣ 4) (four_dvd_d_add_one d)
    have hdiv : (((d + 1) / 2 : ℕ) : ℂ) = ((d : ℂ) + 1) / 2 := by
      rw [Nat.cast_div h2 (by norm_num), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hβ : algebraMap (QuadField d) ℂ (algebraMap _ (QuadField d) (betaK d)) =
        (1 + I * √d) / 2 := by simp [map_ofNat]
    rw [RingHom.comp_apply, map_sub, map_sub, map_natCast, map_natCast, hβ, hdiv,
      TauCeti.QuadraticOrder.complexGenerator_def]
    push_cast
    rw [neg_neg]
    ring
  intro x hx
  obtain ⟨m, k, rfl⟩ := (TauCeti.QuadraticOrder.mem_complexOrder_iff (-d) (by simp) hD).1 hx
  exact add_mem (intCast_mem _ m) (mul_mem (intCast_mem _ k) hgen)

/-- If `ζ` is an element of `ℂ_p` with `ζ ^ q_p = ζ`, where `q_p = primeNorm d p`
(`p ^ 2` if `chiK d p = -1`, else `p`), then `(ζ, ζ ^ (p + 1))` lies in `normPairClosure d`: it is a
limit of images under `ιₚ` of pairs `(α, α ᾱ)` with `α` an integer of `K = ℚ(√-d)`. -/
lemma mem_normPairClosure_of_pow_eq {ζ : ℂ_[p]} (hζ_pow : ζ ^ primeNorm d p = ζ) :
    (ζ, ζ ^ (p + 1)) ∈ normPairClosure d := by
  have hD : (-(d : ℤ)) % 4 = 0 ∨ (-(d : ℤ)) % 4 = 1 :=
    .inr (by have := (Fact.out : d % 4 = 3); omega)
  have hp_norm : ‖(p : ℂ_[p])‖ < 1 := by
    rw [norm_p_eq_inv]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  -- Identify `New.primeNorm` with Tau Ceti's `primeNorm` and apply the general closure theorem.
  have hq : TauCeti.ComplexMultiplication.primeNorm d p = primeNorm d p := by
    simp [TauCeti.ComplexMultiplication.primeNorm_def, primeNorm, chiK_eq_legendreSym]
  have hmem := TauCeti.ComplexMultiplication.mem_closure_image_of_pow_primeNorm_eq_self
    (d := d) (p := p) hD hp_norm ιₚ (hq.symm ▸ hζ_pow)
  exact closure_mono (Set.image_mono (complexOrder_subset_quadInt d hD)) hmem

end TeichmullerLimits

/-!
## The normalised ℓ-adic valuation and normalised lengths

We have v(x) = −log_ℓ |x| for |x| ≤ 1, with v(ℓ) = 1 and v(0) = ∞, and v(x) = 0 for |x| ≥ 1.
By this truncation, v is in general only subadditive on products (`New.ellVal_mul_le`). Each O is an
instance of `New.PadicIntegerRing`; in particular O/x is finite for x ≠ 0.
-/

section Valuation

open IsDiscreteValuationRing Real ENNReal NeZero

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {x y : PadicAlgCl ℓ} {c : NNReal}

/-! ### The valuation on ℚ̄_ℓ -/

/-- For `x`, `y` in ℚ̄_ℓ with `‖y‖ ≤ 1` and a real `c ≥ 0`, the inequality v(x) ≤ c + v(y) means
`ℓ ^ (-c) * ‖y‖ ≤ ‖x‖`, where v = `ellVal` is the normalised valuation. -/
lemma ellVal_le_add_iff (hy : ‖y‖ ≤ 1) :
    ellVal x ≤ c + ellVal y ↔ ℓ ^ (-c.toReal) * ‖y‖ ≤ ‖x‖ := by
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  -- the cases `y = 0` and `x = 0` are immediate
  obtain rfl | hy_ne := eq_or_ne y 0
  · simp [ellVal]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
  obtain rfl | hx_ne := eq_or_ne x 0
  · simpa [ellVal, hy_ne] using (by positivity : 0 < (ℓ : ℝ) ^ (-c.toReal) * ‖y‖)
  -- away from `0`, take logarithms in base `ℓ`
  have hy_log : 0 ≤ -logb ℓ ‖y‖ := neg_nonneg.2 (logb_nonpos hℓ hy_pos.le hy)
  have h_val : ellVal x ≤ c + ellVal y ↔ -logb ℓ ‖x‖ ≤ c.toReal + -logb ℓ ‖y‖ := by
    simp [ellVal, hx_ne, hy_ne, ofReal_le_iff_le_toReal, toReal_add, toReal_ofReal hy_log]
  rw [h_val, ← le_div_iff₀ hy_pos, ← le_logb_iff_rpow_le hℓ (by positivity),
    logb_div (by simpa) hy_pos.ne']
  grind

/-- For `c ≥ 0`, the inequality v(x) ≤ c means `ℓ ^ (-c) ≤ ‖x‖`, where v = `ellVal`. -/
lemma ellVal_le_iff : ellVal x ≤ c ↔ ℓ ^ (-c.toReal) ≤ ‖x‖ := by
  simpa [ellVal] using ellVal_le_add_iff norm_one.le

/-- The truncated valuation of `x` vanishes exactly when its norm is at least one. -/
lemma ellVal_eq_zero_iff : ellVal x = 0 ↔ 1 ≤ ‖x‖ := by
  simpa using (ellVal_le_iff (x := x) (c := 0))

/-- An upper bound `c` for the normalised valuation of `x` gives the lower bound
`exp (-(c * log ℓ))` for its norm. -/
lemma exp_neg_mul_log_le_norm_of_ellVal_le (h : ellVal x ≤ c) :
    exp (-(c * log ℓ)) ≤ ‖x‖ := by
  calc exp (-(c * log ℓ)) = (ℓ : ℝ) ^ (-(c : ℝ)) := by
        simp [rpow_def_of_pos, NeZero.pos, mul_comm]
    _ ≤ ‖x‖ := ellVal_le_iff.1 h

/-- For `x`, `y` in ℚ̄_ℓ, `ellVal x ≤ ellVal y` holds if and only if `min ‖y‖ 1 ≤ ‖x‖`: the
truncated valuation compares norms in reverse order after capping `‖y‖` at one (so when `‖y‖ ≥ 1`
its valuation is zero and the comparison asks whether `1 ≤ ‖x‖`). -/
lemma ellVal_le_ellVal_iff : ellVal x ≤ ellVal y ↔ min ‖y‖ 1 ≤ ‖x‖ := by
  obtain hy | hy := le_total ‖y‖ 1
  · simpa [min_eq_left hy] using (ellVal_le_add_iff (x := x) (c := 0) hy)
  simp [min_eq_right hy, ellVal_eq_zero_iff.2 hy, ellVal_eq_zero_iff]

/-- For `x`, `y` in `intQpBar ℓ`, the valuation ring of ℚ̄_ℓ, `x` divides `y` exactly if
v(x) ≤ v(y), where v = `ellVal` is the normalised valuation. -/
lemma Selmer.dvd_iff_ellVal_le {x y : intQpBar ℓ} : x ∣ y ↔ ellVal x.val ≤ ellVal y.val := by
  rw [ellVal_le_ellVal_iff, min_eq_left (show ‖y.val‖ ≤ 1 from y.prop)]
  exact (Valuation.integer.integers _).dvd_iff_le

/-- The valuation v = `ellVal` is antitone in the norm: if `‖y‖ ≤ ‖x‖`, then v(x) ≤ v(y). -/
lemma ellVal_le_ellVal (h_le : ‖y‖ ≤ ‖x‖) : ellVal x ≤ ellVal y :=
  ellVal_le_ellVal_iff.2 ((min_le_left _ _).trans h_le)

/-- For nonzero `x` and `y` in ℚ̄_ℓ, `ellVal (x * y)` equals
`ENNReal.ofReal (-logb ℓ ‖x‖ + -logb ℓ ‖y‖)`, truncating the sum of their signed valuations at
zero. -/
private lemma ellVal_mul_of_ne_zero (hx : x ≠ 0) (hy : y ≠ 0) :
    ellVal (x * y) = ENNReal.ofReal (-logb ℓ ‖x‖ + -logb ℓ ‖y‖) := by
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hy_norm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [ellVal, norm_mul, ite_eq_right (mul_ne_zero hx_norm hy_norm),
    logb_mul hx_norm hy_norm, neg_add]

/-- The normalised valuation v = `ellVal` on ℚ̄_ℓ (v(x) is the positive part of −log_ℓ ‖x‖, and v(0)
= ∞) is subadditive on products: v(xy) ≤ v(x) + v(y). -/
lemma ellVal_mul_le : ellVal (x * y) ≤ ellVal x + ellVal y := by
  -- if a factor is `0`, the right side is `∞`
  obtain rfl | hx := eq_or_ne x 0
  · simp [ellVal]
  obtain rfl | hy := eq_or_ne y 0
  · simp [ellVal]
  rw [ellVal_mul_of_ne_zero hx hy]
  -- for nonzero arguments this is subadditivity of the positive part, applied to logarithms
  simpa [ellVal, hx, hy] using (ofReal_add_le (p := -logb ℓ ‖x‖) (q := -logb ℓ ‖y‖))

/-- The truncated valuation is additive on products when both factors have norm at most one. -/
lemma Selmer.ellVal_mul_eq_add_of_norm_le_one (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ellVal (x * y) = ellVal x + ellVal y := by
  obtain rfl | hx_ne := eq_or_ne x 0
  · simp [ellVal]
  obtain rfl | hy_ne := eq_or_ne y 0
  · simp [ellVal]
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  have h_nonneg (z : PadicAlgCl ℓ) (hz : ‖z‖ ≤ 1) : 0 ≤ -logb ℓ ‖z‖ :=
    neg_nonneg.2 (logb_nonpos hℓ (norm_nonneg z) hz)
  rw [ellVal_mul_of_ne_zero hx_ne hy_ne]
  simpa [ellVal, hx_ne, hy_ne] using ofReal_add (h_nonneg x hx) (h_nonneg y hy)

/-- The normalised valuation `ellVal` of `x ^ k` is `k` times that of `x`. -/
@[simp]
lemma ellVal_pow (k : ℕ) : ellVal (x ^ k) = k * ellVal x := by
  obtain rfl | hk := eq_or_ne k 0
  · simp [ellVal]
  obtain rfl | hx_ne := eq_or_ne x 0
  · simp [ellVal, hk]
  · simp [← mul_neg, ellVal, logb_pow, hx_ne]

/-- The normalised valuation of a nonzero natural number `n` in ℚ̄_ℓ is its ℓ-adic valuation. -/
lemma ellVal_natCast {n : ℕ} (hn : n ≠ 0) : ellVal (ℓ := ℓ) n = padicValNat ℓ n := by
  have h_norm : ‖(n : PadicAlgCl ℓ)‖ = ‖(n : ℚ_[ℓ])‖ := mod_cast PadicAlgCl.norm_extends ℓ n
  simp [hn, h_norm, Padic.norm_eq_zpow_neg_valuation, ellVal, logb_pow, Fact.out, NeZero.ne,
    Nat.padicValNat_def]

/-- The normalised valuation `ellVal` of `ℓ` is `1`. -/
@[simp]
lemma ellVal_ell : ellVal (ℓ : PadicAlgCl ℓ) = 1 := by
  simp [norm_p_eq_inv, ellVal, NeZero.ne, Fact.out]

/-- For each nonzero order, `ℚ̄_ℓ` has a primitive root of unity of norm `1`. -/
lemma exists_isPrimitiveRoot_norm_eq_one (n : ℕ) [NeZero n] :
    ∃ ζ : PadicAlgCl ℓ, IsPrimitiveRoot ζ n ∧ ‖ζ‖ = 1 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl ℓ) n
  exact ⟨ζ, hζ, (hζ.isOfFinOrder (NeZero.ne n)).norm_eq_one⟩

namespace CoeffRing

/-! ### Coefficient rings: units, lengths, roots of unity and finite quotients -/

variable (O) in
/-- A chosen uniformiser of the discrete valuation ring `O`. -/
protected noncomputable def uniformizer : ↑O := (exists_irreducible O).choose

variable (O) in
/-- The chosen uniformiser of `O` is irreducible. -/
lemma irreducible_uniformizer : Irreducible O.uniformizer := (exists_irreducible O).choose_spec

/-- Normalised length: the additive map sending n to n·v(ϖ) and ∞ to ∞, where ϖ is the chosen
uniformiser `O.uniformizer` and v(ℓ) = 1. -/
noncomputable def normLength : ℕ∞ →+ ℝ≥0∞ :=
  AddMonoidHom.ENatMap
    { toFun n := n * (-logb ℓ ‖O.uniformizer.val‖).toNNReal
      map_zero' := by simp
      map_add' := by simp [add_mul] }

/-- The normalised length of `∞` is `∞`. -/
lemma normLength_top : O.normLength ⊤ = ∞ := rfl

/-- The normalised length of `n` is `-n log_ℓ ‖ϖ‖`, with `ϖ` the chosen uniformiser of `O`. -/
lemma normLength_natCast (n : ℕ) :
    O.normLength n = n * ENNReal.ofReal (-logb ℓ ‖O.uniformizer.val‖) := rfl

/-- A length `k` over `O` has finite normalised length `O.normLength k` if and only if `k` is
finite. -/
lemma normLength_ne_top_iff {k : ℕ∞} : O.normLength k ≠ ⊤ ↔ k ≠ ⊤ := by
  cases k with
  | top => simp [normLength_top]
  | coe n => exact iff_of_true ENNReal.coe_ne_top (ENat.natCast_ne_top n)

/-- A length `k` over `O` whose normalisation `O.normLength k` has a finite bound is finite. -/
lemma ne_top_of_normLength_le {k : ℕ∞} {b : ℝ≥0∞}
    (hk : O.normLength k ≤ b) (hb : b ≠ ⊤) : k ≠ ⊤ :=
  O.normLength_ne_top_iff.1 (ne_top_of_le_ne_top hb hk)

/-- Let `O` be a coefficient ring, the ring of integers of a finite Galois extension of ℚ_ℓ inside
ℚ̄_ℓ, with chosen uniformiser ϖ. For x ∈ O, let `addVal O x` be the number of factors of ϖ in x, and
let the normalised length `normLength` send n to n·v(ϖ) (and ∞ to ∞). Then the normalised length of
`addVal O x` equals v(x), where v = `ellVal` equals −log_ℓ|·| on elements of ℚ̄_ℓ of norm ≤ 1,
normalised by v(ℓ) = 1. -/
@[simp]
lemma normLength_addVal (x : ↑O) : O.normLength (addVal O x) = ellVal x.val := by
  have hϖ : Irreducible O.uniformizer := O.irreducible_uniformizer
  obtain rfl | hx := eq_or_ne x 0
  · simp [ellVal, normLength_top]
  -- `x = u * ϖ ^ n` with `‖u‖ = 1`, and both sides are `n` times the valuation of `ϖ`
  obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
  have hu_norm : ‖(u : ↑O).val‖ = 1 := (isUnit_iff_norm_eq_one _).1 u.isUnit
  have h_ellVal : ellVal (u * O.uniformizer ^ n : ↑O).val =
      n * ENNReal.ofReal (-logb ℓ ‖O.uniformizer.val‖) := by
    simp [← mul_neg, hϖ.ne_zero, hu_norm, ellVal, logb_pow]
  rw [addVal_def' u hϖ n, h_ellVal, normLength_natCast]

/-- The normalised length of `k * g` is `k` times that of `g`, for `k` a natural number. -/
@[simp]
lemma normLength_natCast_mul (k : ℕ) (g : ℕ∞) : O.normLength (k * g) = k * O.normLength g := by
  simp [← nsmul_eq_mul]

/-- The normalised length is monotone. -/
@[gcongr]
lemma normLength_mono : Monotone O.normLength := fun a b hab ↦ by
  obtain ⟨c, rfl⟩ := le_iff_exists_add.1 hab
  simp

/-- For `k ≠ 0`, all coefficient rings `O` (rings of integers of finite Galois extensions of ℚ_ℓ
inside ℚ̄_ℓ) that are sufficiently large with respect to inclusion contain a primitive `k`-th root
of unity. -/
lemma eventually_exists_isPrimitiveRoot (k : ℕ) [NeZero k] :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∃ ζ : ↑O, IsPrimitiveRoot ζ k := by
  obtain ⟨ζ, hζ, h_norm⟩ := exists_isPrimitiveRoot_norm_eq_one (ℓ := ℓ) k
  -- A root of unity has norm `1`, so it lies in all large enough `O`.
  filter_upwards [eventually_mem h_norm.le] with O hO
  exact ⟨⟨ζ, hO⟩, .coe_submonoidClass_iff.1 hζ⟩

/-- A coefficient ring is an ℓ-adic integer ring; its quotients by nonzero ideals are finite, as
these ideals are open and the ring is compact. -/
noncomputable instance : PadicIntegerRing O ℓ where
  finiteQuotient hI := AddSubgroup.quotient_finite_of_isOpen _ (isOpen_iff.mpr hI)

end CoeffRing

end Valuation

end New
