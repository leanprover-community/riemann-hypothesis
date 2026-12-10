module

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import New.Congruences.Selmer.AuxiliaryPrimes
public import New.Congruences.GaloisRepresentations.SelmerHypotheses
import Lib.GaloisRep.Pseudocharacter.Pseudorepresentations
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import Lib.General.NumberTheory.FrobeniusOrbits
import New.Congruences.GaloisRepresentations.AttachedRepresentations
import Lib.PadicComparison.Descent.TestCategory
import TauCeti.Data.Nat.Factorial.Basic

/-!
# Main summands and conjugate self-dual representations from type polynomials

Let `O` be a descent pair (`New.DescentPair`) with type polynomials `c` in a lift setting
(`New.Selmer.IsLiftSetting`). This file describes inertia on representations of a type for `O` and
on representations attached to its eigenforms.

* `New.Selmer.exists_inertiaGroup_isInertiaSpectrum`: inertia elements above the primes
  `D.levelPrime 0` and `D.levelPrime 1` are killed by polynomials whose roots are roots of unity of
  controlled order (`New.Selmer.IsInertiaSpectrum`).
* `New.Selmer.IsRepOfType.isMainSummandLike`: a representation of a type of rank `card r` and empty
  level, with jumps as in `New.Selmer.IsMainSummandWeights`, is a main summand
  (`New.Selmer.IsMainSummandLike`).
* `New.Selmer.isFiniteTypeAt_and_polyKillsAt_of_mem_conjClosure`: a representation attached to an
  eigenform of parahoric type at the auxiliary places (`New.Selmer.HasTwistParahoricType`) has no
  monodromy above `ϑ.Q` and its conjugates, and a quadratic polynomial kills inertia there.
* `New.Selmer.normalizedRep_quadratic_on_inertia`: its normalised representation satisfies the same
  quadratic relation on inertia above `ϑ.Q` and its conjugates.

Notions from other files:
* `New.Selmer.IsLiftSetting O c ϑ`: the places of `O` are the chosen places above `D.levelPrime 0`,
  `D.levelPrime 1` and those of `ϑ.Q`, its character is a power of `D.chiMLocal` times `ϑ.tamePart`,
  and `c` are type polynomials of degree `card r`.
* `New.Selmer.IsRepOfType O k J c S R`: `R` is a conjugate self-dual representation of given level
  (`New.Selmer.IsConjSelfDualOfLevel`: on traces `R^c ≅ R^∨(1 - k)`, with Hodge–Tate jumps `J` and
  local conditions off the level `S` and above `ℓ M`), and inertia at the chosen places acts through
  the roots of the type polynomials `c` over the residue fields.
* `New.ClosurePlace`: a place of the algebraic closure `Ω` of `ℚ`, that is, a valuation subring;
  `conjPlace A` is the complex conjugate place, and `AbsGal D` is `Gal(Ω/D.E)`.
* `New.Data.IsChosen`: a place of `D.E` is chosen if it divides `D.piM`, an integer whose product
  with its conjugate is `M = D.levelPrime 0 * D.levelPrime 1`.
* `New.GaloisRep.PolyKillsAt R A s P`: `P` kills `s` at the place `A`, that is, `P (R s) = 0` off
  `ℓ`, and an analogue for Weil pairs (`New.Period.IsKilledBy`) above `ℓ`.
* `New.Selmer.scaledTypePoly`: the scaled type polynomial, `c i` with its roots multiplied by the
  element of the residue field that names the character `(O.tamePart w)⁻¹`, `w = O.chosenPlace i`.
* `New.ellVal`: the `ℓ`-adic valuation with values in `[0, ∞]`.
* `New.Data.Twist`: a tame character (`New.Data.TameChar`) whose tame part is non-trivial at every
  place of its set `Q`.

## Relation to the literature

See `New.Congruences.GaloisRepresentations.RowsFromEigensystems` for related work.
-/

@[expose] public section

namespace New.Selmer

open Matrix Polynomial Fintype GaloisRep Fact IsAlgClosed

attribute [local instance low] Fintype.ofFinite
open Multiset hiding card
open scoped NumberField

variable {ℓ : ℕ} [hp : ThePrime ℓ] {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

/-- Let `x` be a root of unity in `ℚ̄_ℓ`. If `(x ^ a) ^ ℓ ^ u ≠ (x ^ b) ^ ℓ ^ u` for all `u`, then
`x ^ a - x ^ b` has norm `1`. -/
lemma norm_pow_sub_pow_eq_one {x : PadicAlgCl ℓ} (hx : IsOfFinOrder x) (a b : ℕ)
    (h_ne : ∀ u : ℕ, (x ^ a) ^ ℓ ^ u ≠ (x ^ b) ^ ℓ ^ u) : ‖x ^ a - x ^ b‖ = 1 := by
  -- Write the order of `x` as `ℓ ^ u * k` with `¬ℓ ∣ k`. The `ℓ ^ u`-th powers of `x ^ a` and
  -- `x ^ b` are distinct `k`-th roots of unity, so their difference has norm at least `‖k‖ ≥ 1`;
  -- and it is an integral multiple of `x ^ a - x ^ b`.
  obtain ⟨u, k, hk, h_ord⟩ := WfDvdMonoid.max_power_factor hx.orderOf_pos.ne' (out : ℓ.Prime)
  have h_root (c : ℕ) : ((x ^ c) ^ ℓ ^ u) ^ k = 1 := by
    rw [← pow_mul, ← h_ord, pow_right_comm, pow_orderOf_eq_one, one_pow]
  let z : NormedField.valuation.integer := ⟨x, hx.norm_eq_one.le⟩
  refine le_antisymm (z ^ a - z ^ b).prop ?_
  calc 1 = ‖(k : PadicAlgCl ℓ)‖ :=
        ((Nat.Prime.coprime_iff_not_dvd out).2 hk).norm_natCast_eq_one _ |>.symm
    _ ≤ ‖(x ^ a) ^ ℓ ^ u - (x ^ b) ^ ℓ ^ u‖ :=
      norm_natCast_le_norm_sub_of_pow_eq_one (h_root a) (h_root b) (h_ne u)
    _ ≤ ‖x ^ a - x ^ b‖ :=
      (Valuation.integer.integers _).le_of_dvd (sub_dvd_pow_sub_pow (z ^ a) (z ^ b) _)

/-- If the product of linear factors with roots `μ` kills `Z`, and each root of `μ` is not `1`
and has order dividing `D.levelPrime i ^ d - 1`, then every root `x` of `Z.charpoly` satisfies
`ellVal (x - 1) ≤ padicValNat ℓ D.chosenGroupOrder`. -/
private lemma ellVal_sub_one_le_of_mem_roots_charpoly {i : Fin 2}
    {μ : Multiset (PadicAlgCl ℓ)}
    (hμ : ∀ y ∈ μ, y ≠ 1 ∧ ∃ d ∈ Set.Icc 1 D.r,
      y ^ (D.levelPrime i ^ d - 1) = 1)
    {Z : Matrix r r (PadicAlgCl ℓ)}
    (h_kill : aeval Z (μ.map (X - C ·)).prod = 0)
    {x : PadicAlgCl ℓ} (hx : x ∈ Z.charpoly.roots) :
    ellVal (x - 1) ≤ padicValNat ℓ D.chosenGroupOrder := by
  have hxμ : x ∈ μ := by
    simpa only [IsRoot.def, eval_multiset_prod, Multiset.map_map, Function.comp_apply, eval_sub,
      eval_X, eval_C, prod_eq_zero_iff, mem_map, sub_eq_zero,
      exists_eq_right'] using isRoot_of_isRoot_charpoly h_kill (isRoot_of_mem_roots hx)
  obtain ⟨h_ne, d, ⟨hd_pos, hd_le⟩, hxd⟩ := hμ x hxμ
  have h_norm : ‖(D.levelPrime i ^ d - 1 : PadicAlgCl ℓ)‖ ≤ ‖x - 1‖ := by
    simpa only [NeZero.pos, Nat.cast_pred,
      Nat.cast_pow] using norm_natCast_le_norm_sub_of_pow_eq_one hxd (one_pow _) h_ne
  exact (ellVal_le_ellVal h_norm).trans
    (ellVal_levelPrime_pow_sub_one_le D ℓ i ⟨hd_pos, hd_le.trans D.nat_le_of_hasLogBound⟩)

/-- Let the matrix `Z` be killed by the polynomial with roots `μ`, where each member `y` of `μ` is
different from `1` and satisfies `y ^ (D.levelPrime i ^ d - 1) = 1` for some `1 ≤ d ≤ D.r`. Then the
`ℓ`-adic valuation of `det (Z - 1)` is at most `card r` times that of `D.chosenGroupOrder`. -/
lemma ellVal_det_sub_one_le_card_mul {i : Fin 2} {μ : Multiset (PadicAlgCl ℓ)}
    (hμ : ∀ y ∈ μ, y ≠ 1 ∧ ∃ d ∈ Set.Icc 1 D.r, y ^ (D.levelPrime i ^ d - 1) = 1)
    {Z : Matrix r r (PadicAlgCl ℓ)} (h_kill : aeval Z (μ.map (X - C ·)).prod = 0) :
    ellVal (Z - 1).det ≤ card r * padicValNat ℓ D.chosenGroupOrder := by
  -- Each eigenvalue `x` is a root of unity `≠ 1` of order dividing some `D.levelPrime i ^ d - 1`,
  -- so the valuation of `x - 1` is at most that of `D.levelPrime i ^ d - 1`.
  have h_root : ∀ x ∈ Z.charpoly.roots, ellVal (x - 1) ≤ padicValNat ℓ D.chosenGroupOrder :=
    fun x hx ↦ ellVal_sub_one_le_of_mem_roots_charpoly hμ h_kill hx
  have h_det : (Z - 1).det = (Z.charpoly.roots.map (· - 1)).prod := by
    simpa using (Matrix.det_aeval_eq_prod_roots_charpoly Z (X - 1) :)
  rw [h_det]
  calc _ ≤ ((Z.charpoly.roots.map (· - 1)).map ellVal).sum :=
        apply_prod_le_sum_map _ ellVal (ellVal_eq_zero_iff.2 norm_one.ge).le fun _ _ ↦ ellVal_mul_le
    _ ≤ _ := sum_le_card_nsmul _ _ (by simpa only [forall_mem_map_iff] using h_root)
    _ = card r * padicValNat ℓ D.chosenGroupOrder := by
      simp only [Multiset.map_map, Function.comp_apply, card_map, card_roots_eq_natDegree,
        charpoly_natDegree_eq_dim, nsmul_eq_mul]

/-- Let `D` be the data of the construction with parameters `P`, so that `D.m` is the number of
lifts and `D.r` the rank of the target, and let `1 ≤ j ≤ D.m`, `1 ≤ t ≤ 4 * D.r + 2`. Let
`s = D.towerExp`
be the exponent with `2 ^ s = D.m ^ 22`. The number `P.q₂ s` is a multiple of `P.q₀ ^ s` and is the
order of the fixed residue field characters `D.chiMLocal` at the chosen places of `D.E` above the
level. It does not divide `j * t` times a power of `ℓ`. -/
lemma not_q₂_dvd_mul_pow_mul {j t : ℕ} (hj : j ∈ Set.Icc 1 D.m)
    (ht : t ∈ Set.Icc 1 (4 * D.r + 2)) (b : ℕ) : ¬P.q₂ D.towerExp ∣ j * (ℓ ^ b * t) := by
  -- For a prime `p ≠ ℓ` dividing `q₀` we would get `p ^ D.towerExp ∣ j * t`, but
  -- `0 < j * t < p ^ D.towerExp`.
  intro h_dvd
  -- one of the primes `2` and `5`, which divide `18480` and hence `q₀`
  obtain ⟨p, hpℓ, hp_prime, hp_dvd⟩ : ∃ p : ℕ, p ≠ ℓ ∧ p.Prime ∧ p ∣ P.q₀ := by
    by_cases h_two : 2 = ℓ
    · exact ⟨5, by lia, Nat.prime_five, Nat.dvd_trans (by norm_num) P.dvd_q₀⟩
    · exact ⟨2, h_two, Nat.prime_two, Nat.dvd_trans (by norm_num) P.dvd_q₀⟩
  have h_lt : j * t < p ^ D.towerExp :=
    calc j * t ≤ D.m * (4 * D.r + 2) := Nat.mul_le_mul hj.2 ht.2
      _ < 2 ^ D.towerExp := D.nat_lt_of_hasLogBound
      _ ≤ p ^ D.towerExp := Nat.pow_le_pow_left hp_prime.two_le _
  have h_pow_dvd : p ^ D.towerExp ∣ ℓ ^ b * (j * t) :=
    calc p ^ D.towerExp ∣ P.q₂ D.towerExp := by
          grw [hp_dvd.mul_right P.d, Parameters.q₂, ← le_self_add]
      _ ∣ j * (ℓ ^ b * t) := h_dvd
      _ = ℓ ^ b * (j * t) := mul_left_comm _ _ _
  exact Nat.not_dvd_of_pos_of_lt (mul_pos hj.1 ht.1) h_lt
    ((Nat.coprime_pow_primes D.towerExp b hp_prime out hpℓ).dvd_mul_left.1 h_pow_dvd)

section

variable {O : DescentPair D.E r n} {ϑ : D.Twist}
  {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}

variable (ℓ O c) in
/-- The roots of the scaled type polynomial `scaledTypePoly O c i`, taken in an algebraic closure of
the residue field of `O.chosenPlace i`, have the common `e`-th power `y`, of large order relative to
`j`. With `q` the order of the residue field, each root is fixed by the `q ^ card r`-th power, and
its Frobenius conjugates stay distinct after raising to powers of `ℓ`. -/
structure IsCommonRootPower (i : O.ChosenIndex) (j e : ℕ)
    (y : AlgebraicClosure (ResField (O.chosenPlace i))) : Prop where
  /-- Each root `ξ` has `ξ ^ e = y`. -/
  pow_eq : ∀ ξ ∈ (scaledTypePoly O c i).aroots (AlgebraicClosure (ResField (O.chosenPlace i))),
    ξ ^ e = y
  /-- Each root is fixed by the `q ^ card r`-th power. -/
  pow_q_pow_card_eq : ∀ ξ ∈ (scaledTypePoly O c i).aroots
    (AlgebraicClosure (ResField (O.chosenPlace i))), ξ ^ (O.chosenPlace i).q ^ card r = ξ
  /-- For each root `ξ` and each `u`, the powers `(ξ ^ q ^ a) ^ ℓ ^ u`, `a < card r`, are
  distinct. -/
  injOn_pow : ∀ ξ ∈ (scaledTypePoly O c i).aroots (AlgebraicClosure (ResField (O.chosenPlace i))),
    ∀ u : ℕ, (Set.Iio (card r)).InjOn fun a : ℕ ↦ (ξ ^ (O.chosenPlace i).q ^ a) ^ ℓ ^ u
  /-- If `y ^ x = 1` then `P.q₂ D.towerExp`, the order of `D.chiMLocal` at the chosen places,
  divides `j * x`. -/
  dvd_of_pow_eq_one (x : ℕ) (hx : y ^ x = 1) : P.q₂ D.towerExp ∣ j * x

/-- Let `c` be a lift setting for the descent pair `O` and the twist `ϑ`, so that `c i` is a type
polynomial over the residue field, of order `q`, of the place `O.chosenPlace i` above the level, and
let `O.tamePart = D.chiMLocal ^ j * ϑ.tamePart`, where `D.chiMLocal` has order `N = P.q₂ D.towerExp`
at the chosen places (`P`: the parameters of the data `D`). Let `card r` be a power of `3` other
than `1` and `c i` a primitive polynomial: monic irreducible of degree `card r` with a root of
order `q ^ card r - 1`.
Then the roots `ξ` of the scaled type polynomial `scaledTypePoly O c i` have a common `e`-th power
`y` such that, for every `x : ℕ`, `y ^ x = 1` forces `N ∣ j * x`; moreover (`IsCommonRootPower`)
`ξ ^ q ^ card r = ξ`, and for each `u` the powers `(ξ ^ q ^ a) ^ ℓ ^ u`, `a < card r`, are
distinct. -/
lemma IsLiftSetting.exists_isCommonRootPower_of_isPrimitivePolynomial (hc : IsLiftSetting O c ϑ)
    {i : O.ChosenIndex} (h_card : ∃ r_exp : ℕ, card r = 3 ^ (r_exp + 1))
    (h_primitive : IsPrimitivePolynomial (card r) (c i)) {j : ℕ}
    (h_tamePart : O.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart) :
    ∃ (e : ℕ) (y : AlgebraicClosure (ResField (O.chosenPlace i))),
      IsCommonRootPower ℓ O c i j e y := by
  -- A primitive polynomial stays primitive after normalisation; `y` is the product of its roots.
  have h_chosen : D.IsChosen (O.chosenPlace i) := hc.isChosen_chosenPlace i
  obtain ⟨l, hl⟩ : O.chosenPlace i ∈ placesAboveM D := h_chosen.mem_placesAboveM
  obtain ⟨r_exp, hr_exp⟩ := h_card
  -- `q = D.levelPrime l`, so `q₂ ^ 2` divides `q - 1`; and so does `9`, as `3 ∣ 18480 ∣ q₀ ∣ q₂`
  have h_Mω_sq : P.q₂ D.towerExp ^ 2 ∣ Nat.card (ResField (O.chosenPlace i)) - 1 := by
    simpa only [card_ResField, D.q_eq_levelPrime hl] using D.dvd_levelPrime_sub_one l
  have h_nine : 3 ^ 2 ∣ Nat.card (ResField (O.chosenPlace i)) - 1 := by
    refine (pow_dvd_pow_of_dvd ?_ 2).trans h_Mω_sq
    exact dvd_pow ((Nat.dvd_trans (by norm_num) P.dvd_q₀).mul_right P.d) (by omega)
  have h_tamePart_pow : O.tamePart (O.chosenPlace i) ^ P.q₂ D.towerExp = 1 := by
    rw [h_tamePart, D.chiMLocal_zpow_mul_pow_eq_one j (ϑ.tamePart_eq_one_of_isChosen h_chosen)]
  have h_twisted : IsPrimitivePolynomial (card r) (Selmer.scaledTypePoly O c i) :=
    h_primitive.scaleRoots _ (charName_pow_eq_one (by
      simp only [inv_pow, h_tamePart_pow, inv_one])) h_Mω_sq
  let K : Type := AlgebraicClosure (ResField (O.chosenPlace i))
  let roots : Multiset K := (Selmer.scaledTypePoly O c i).aroots K
  obtain ⟨h_prod, e, h_pow⟩ :
      IsPrimitiveRoot roots.prod (Nat.card (ResField (O.chosenPlace i)) - 1) ∧
      ∃ e : ℕ, ∀ ξ ∈ roots, ξ ^ e = roots.prod :=
    h_twisted.isPrimitiveRoot_prod_aroots_and_exists_pow_eq
  obtain ⟨η, hη, hη_order⟩ := h_twisted.exists_primitiveRoot
  have h_irred := h_twisted.2.irreducible
  have h_deg := h_twisted.natDegree_eq
  refine ⟨e, roots.prod,
    { pow_eq := h_pow
      pow_q_pow_card_eq := fun ξ hξ ↦ ?_
      injOn_pow := fun ξ hξ u a ha b hb hab ↦ ?_
      dvd_of_pow_eq_one := fun x hx ↦ ?_ }⟩
  · -- the type polynomial is irreducible of degree `card r`
    rw [← card_ResField, root_pow_card_pow_eq_self_iff h_irred (mem_aroots.mp hξ).2, h_deg]
  · -- `ξ` is a Frobenius conjugate of the primitive root `η`; as `9 ∣ q - 1` and `card r` is a
    -- power of `3`, the conjugates of `η ^ ℓ ^ u` are distinct
    obtain ⟨d, -, rfl⟩ := exists_pow_card_pow_eq_of_root h_irred (mem_aroots.mp hξ).2 hη
    rw [hr_exp] at hη_order ha hb
    apply injOn_Iio_pow_card_pow_of_isPrimitiveRoot u h_nine hη_order hp.out ha hb
    have h_comm (q a : ℕ) : ((ξ ^ q ^ d) ^ ℓ ^ u) ^ q ^ a = ((ξ ^ q ^ a) ^ ℓ ^ u) ^ q ^ d := by ring
    simp only [h_comm, card_ResField, hab]
  · -- `y` has order `q - 1`, a multiple of `q₂ ^ 2`
    grw [dvd_pow_self (P.q₂ D.towerExp) two_ne_zero, h_Mω_sq, h_prod.dvd_of_pow_eq_one x hx]
    exact dvd_mul_left x j

omit hp in
/-- Let `c` be a lift setting for the descent pair `O` and the twist `ϑ`, so that `c i` is a type
polynomial over the residue field, of order `q`, of the place `O.chosenPlace i` above the level, and
let `O.tamePart = D.chiMLocal ^ j * ϑ.tamePart`, where `D.chiMLocal` has order
`N = P.q₂ D.towerExp` at the chosen places (`P`: the parameters of the data `D`). Let `card r = 1`
and `c i = X - 1`, so that `scaledTypePoly O c i` has as only root `ξ` the element naming
`O.tamePart⁻¹`. Then some power `y = ξ ^ e` has the property that, for every `x : ℕ`, `y ^ x = 1`
forces `N ∣ j * x`; moreover (`IsCommonRootPower`) `ξ ^ q = ξ`, the remaining condition being
empty in rank `1`. -/
lemma IsLiftSetting.exists_isCommonRootPower_of_eq_X_sub_one (hc : IsLiftSetting O c ϑ)
    {i : O.ChosenIndex} (h_card : card r = 1) (h_eq : c i = X - 1) {j : ℕ}
    (h_tamePart : O.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart) :
    ∃ (e : ℕ) (y : AlgebraicClosure (ResField (O.chosenPlace i))),
      IsCommonRootPower ℓ O c i j e y := by
  -- The only root is the name `z` of `ω⁻ʲ`, where the character
  -- `ω = D.chiMLocal (O.chosenPlace i)` has order `q₂`.
  have h_chosen : D.IsChosen (O.chosenPlace i) := hc.isChosen_chosenPlace i
  let K : Type := AlgebraicClosure (ResField (O.chosenPlace i))
  let z : (ResField (O.chosenPlace i))ˣ :=
    charName (faithfulChar (ResField (O.chosenPlace i))) (O.tamePart (O.chosenPlace i))⁻¹
  let y : K := algebraMap _ K z.val
  have h_scaled_eq : Selmer.scaledTypePoly O c i = X - C z.val := by
    rw [Selmer.scaledTypePoly, h_eq, ← C_1, X_sub_C_scaleRoots, one_mul]
  have h_root (ξ : K) (hξ : ξ ∈ (Selmer.scaledTypePoly O c i).aroots K) : ξ = y := by
    simpa only [h_scaled_eq, aroots_X_sub_C, mem_singleton] using hξ
  refine ⟨1, y,
    { pow_eq := fun ξ hξ ↦ by rw [pow_one, h_root ξ hξ]
      pow_q_pow_card_eq := fun ξ hξ ↦ ?_
      injOn_pow := fun ξ hξ u a ha b hb _ ↦ ?_
      dvd_of_pow_eq_one := fun x hx ↦ ?_ }⟩
  · simp only [h_root ξ hξ, ← card_ResField, Nat.card_eq_fintype_card, h_card, pow_one, ← map_pow,
      FiniteField.pow_card, y]
  · -- the only index below `card r = 1` is `0`
    rw [h_card, Set.mem_Iio] at ha hb
    omega
  · have hz : z ^ x = 1 := by
      simpa only [y, K, ← map_pow, ← Units.val_pow_eq_pow_val, FaithfulSMul.algebraMap_eq_one_iff,
        Units.val_eq_one] using hx
    have hω : O.tamePart (O.chosenPlace i) = D.chiMLocal (O.chosenPlace i) ^ j := by
      simp only [h_tamePart, zpow_natCast, Pi.mul_apply, Pi.pow_apply,
        ϑ.toTameChar.tamePart_eq_one_of_isChosen h_chosen, mul_one]
    rw [← D.orderOf_chiMLocal h_chosen, orderOf_dvd_iff_pow_eq_one, pow_mul, ← hω]
    simpa only [z, map_inv, inv_pow, ← map_pow, inv_eq_one, MulEquiv.map_eq_one_iff] using hz

/-- Let `c` be a lift setting for the descent pair `O` and the twist `ϑ`, so that `c i` is a type
polynomial over the residue field, of order `q`, of the place `O.chosenPlace i` above the level, and
let `O.tamePart = D.chiMLocal ^ j * ϑ.tamePart`, where `D.chiMLocal` has order `N = P.q₂ D.towerExp`
at the chosen places (`P`: the parameters of the data `D`). Let `c i` be primitive with
`card r = D.r`, or `X - 1` with `card r = 1`. Then the roots `ξ` of `scaledTypePoly O c i` have a
common `e`-th power `y` such that, for every `x : ℕ`, `y ^ x = 1` forces `N ∣ j * x`; moreover
`ξ ^ q ^ card r = ξ`, and for each `u` the powers `(ξ ^ q ^ a) ^ ℓ ^ u`, `a < card r`, are
distinct. -/
lemma IsLiftSetting.exists_isCommonRootPower (hc : IsLiftSetting O c ϑ) {i : O.ChosenIndex}
    (h_primitive_or_one :
      (card r = D.r ∧ IsPrimitivePolynomial (card r) (c i)) ∨ (card r = 1 ∧ c i = X - 1))
    {j : ℕ} (h_tamePart : O.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart) :
    ∃ (e : ℕ) (y : AlgebraicClosure (ResField (O.chosenPlace i))),
      IsCommonRootPower ℓ O c i j e y := by
  obtain ⟨h_card, h_primitive⟩ | ⟨h_card, h_eq⟩ := h_primitive_or_one
  · exact hc.exists_isCommonRootPower_of_isPrimitivePolynomial
      (D.exists_r_eq_three_pow.imp fun _ ↦ h_card.trans) h_primitive h_tamePart
  · exact hc.exists_isCommonRootPower_of_eq_X_sub_one h_card h_eq h_tamePart

end

variable [PadicIso ℓ]
  {O : DescentPair D.E r n} {ϑ : D.Twist}
  {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}

variable (O c) in
/-- A multiset `μ` of possible eigenvalues of `s` at the place `A` of `Ω = ℚ̄`, common to all
representations `R` of a type of rank `card m` whose type polynomials are the scaled type
polynomials `scaledTypePoly O c i` times `(X - 1) ^ t`; the duality twist `k`, the jumps `J` and the
level `S` of `R` are arbitrary. It consists of `card r + t` roots of unity whose orders are bounded
through `p = D.levelPrime l`. On every such representation the polynomial with roots `μ` kills `s`
at `A`, and kills `conjGal s⁻¹` at the complex conjugate place `conjPlace A`. Here `conjGal` is
conjugation by complex conjugation, and off `ℓ` "`Q` kills `s`" (`PolyKillsAt`) means
`Q (R s) = 0`. -/
structure IsInertiaSpectrum (m : Type) [Fintype m] [DecidableEq m] (l : Fin 2) (A : ClosurePlace)
    (t : ℕ) (s : Gal(Ω/D.E)) (μ : Multiset (PadicAlgCl ℓ)) : Prop where
  /-- `μ` has `card r + t` members. -/
  card_eq : Multiset.card μ = card r + t
  /-- Each member of `μ` has order dividing `p ^ (card r)! - 1`, `p = D.levelPrime l`. -/
  pow_factorial_eq_one : ∀ y ∈ μ, y ^ (D.levelPrime l ^ (card r).factorial - 1) = 1
  /-- Each member of `μ` has order dividing `p ^ d - 1` for some `1 ≤ d ≤ D.r`. -/
  exists_pow_eq_one : ∀ y ∈ μ, ∃ d ∈ Set.Icc 1 D.r, y ^ (D.levelPrime l ^ d - 1) = 1
  /-- On every such representation, the polynomial with roots `μ` kills `s` at `A`. -/
  polyKillsAt {R : GalRep ℓ D.E m} {k : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace D.E)}
    (hR : IsRepOfType (m := m) O k J
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ t) S R) :
    PolyKillsAt R A s (μ.map fun y : PadicAlgCl ℓ ↦ X - C y).prod
  /-- On every such representation, the polynomial with roots `μ` kills `conjGal s⁻¹` at the
  conjugate place. -/
  polyKillsAt_conjPlace {R : GalRep ℓ D.E m} {k : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    {S : Set (FinPlace D.E)} (hR : IsRepOfType (m := m) O k J
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ t) S R) :
    PolyKillsAt R (conjPlace A) (conjGal s⁻¹) (μ.map fun y : PadicAlgCl ℓ ↦ X - C y).prod

/-- If `μ` is an inertia spectrum (`IsInertiaSpectrum`: a multiset of possible eigenvalues) of
`conjGal s⁻¹` at the conjugate place `conjPlace A`, then `μ` is also an inertia spectrum of `s` at
`A`. -/
lemma IsInertiaSpectrum.of_conjPlace {m : Type} [Fintype m] [DecidableEq m] {l : Fin 2}
    {A : ClosurePlace} {t : ℕ} {s : Gal(Ω/D.E)} {μ : Multiset (PadicAlgCl ℓ)}
    (hμ : IsInertiaSpectrum O c m l (conjPlace A) t (conjGal s⁻¹) μ) :
    IsInertiaSpectrum O c m l A t s μ :=
  { hμ with
    polyKillsAt hR := by
      simpa only [conjPlace_conjPlace, map_inv, inv_inv,
        conjGal_conjGal] using hμ.polyKillsAt_conjPlace hR
    polyKillsAt_conjPlace hR := hμ.polyKillsAt hR }

/-- The eigenvalues of inertia at a chosen place. Let `O.chosenPlace i` divide `p = D.levelPrime l`,
and let `A` be a place of `Ω = ℚ̄` over it. Each `s` in inertia at `A` has a multiset `μ` of
`card r + t` roots of unity (`IsInertiaSpectrum`), each of order dividing `p ^ (card r)! - 1` and
some `p ^ d - 1`, `1 ≤ d ≤ D.r`, such that the polynomial with roots `μ` kills `s` at `A` and
`conjGal s⁻¹` at the conjugate place in every rank `card m` representation with type polynomials
`scaledTypePoly O c i * (X - 1) ^ t`. Moreover `1 ∉ μ` if `t = 0` and `s` is `hA.tameGenerator`, the
fixed generator of tame inertia at `A`. -/
lemma exists_isInertiaSpectrum_chosenPlace (m : Type) [Fintype m] [DecidableEq m]
    (hc : IsLiftSetting O c ϑ) {l : Fin 2} {i : O.ChosenIndex}
    (hv : (D.levelPrime l : 𝓞 D.E) ∈ (O.chosenPlace i).asIdeal) {A : ClosurePlace}
    (hA : IsPlaceOver A (O.chosenPlace i)) (t : ℕ) {s : Gal(Ω/D.E)}
    (hs : s ∈ inertiaGroup Gal(Ω/D.E) A) :
    ∃ μ : Multiset (PadicAlgCl ℓ),
      IsInertiaSpectrum O c m l A t s μ ∧ (t = 0 → s = hA.tameGenerator.val → 1 ∉ μ) := by
  -- `s` acts through the roots of the type polynomial raised to its tame exponent.
  have h_label : IsLabel (card r) (scaledTypePoly O c i) := (hc.isLabel i).scaleRoots _
  have hq : (O.chosenPlace i).q = D.levelPrime l := D.q_eq_levelPrime hv
  let K : Type := AlgebraicClosure (ResField (O.chosenPlace i))
  let T : MulChar K ℂ := faithfulChar _
  -- `a` is the tame exponent of `s`, prime to `q ^ (card r)! - 1` for the tame generator
  obtain ⟨a, h_tame, h_coprime⟩ := (GaloisRep.exists_isTameExponent T hA (card r)).2 s hs
  -- `μ` consists of the images under `ιℓ ∘ T ^ a` of the roots of the scaled type polynomial times
  -- `(X - 1) ^ t`
  let roots : Multiset K := (scaledTypePoly O c i * (X - 1) ^ t).aroots K
  let μ : Multiset (PadicAlgCl ℓ) := roots.map fun x ↦ ιℓ ((T ^ a) x)
  have h_roots (x : K) (hx : x ∈ roots) : aeval x (scaledTypePoly O c i) = 0 ∨ x = 1 ∧ t ≠ 0 := by
    simpa only [ne_eq, map_mul, map_pow, aeval_sub, aeval_X, map_one, mul_eq_zero, pow_eq_zero_iff',
      sub_eq_zero] using (mem_aroots.1 hx).2
  -- every root is killed by `D.levelPrime l ^ (card r)! - 1` and by some `D.levelPrime l ^ d - 1`
  have h_order (x : K) (hx : x ∈ roots) : x ^ (D.levelPrime l ^ (card r).factorial - 1) = 1 ∧
      ∃ d ∈ Set.Icc 1 D.r, x ^ (D.levelPrime l ^ d - 1) = 1 := by
    obtain h_root | ⟨rfl, -⟩ := h_roots x hx
    · grw [← hq, ← hc.rank_le.1]
      exact h_label.root_pow_eq_one h_root
    · exact ⟨one_pow _, 1, ⟨le_rfl, D.nat_le_of_hasLogBound⟩, one_pow _⟩
  have h_image (x : K) (e : ℕ) (hx : x ^ e = 1) : ιℓ ((T ^ a) x) ^ e = 1 := by
    simp only [← map_pow, hx, map_one]
  -- the polynomial of the type polynomials kills `s`
  have h_kill {R : GalRep ℓ D.E m} {k : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace D.E)}
      (hR : IsRepOfType (m := m) O k J (fun i ↦ scaledTypePoly O c i * (X - 1) ^ t) S R) :
      PolyKillsAt R A s (μ.map (X - C ·)).prod := by
    simpa only [μ, Multiset.map_map, Function.comp_apply] using hR.labeled h_tame
  refine ⟨μ,
    { card_eq := ?_
      pow_factorial_eq_one := forall_mem_map_iff.2 fun x hx ↦ h_image x _ (h_order x hx).1
      exists_pow_eq_one := forall_mem_map_iff.2 fun x hx ↦ ?_
      polyKillsAt := h_kill
      polyKillsAt_conjPlace := fun hR ↦ ?_ }, fun ht hs_gen h_one ↦ ?_⟩
  · obtain ⟨h_monic, -, h_deg, -⟩ := h_label
    simp only [← C_1, card_map, card_aroots_eq_natDegree,
      h_monic.natDegree_mul ((monic_X_sub_C 1).pow t), h_deg, natDegree_pow, natDegree_sub_C,
      natDegree_X, mul_one, μ, roots]
  · grind
  · -- duality carries the relation to the conjugate place
    have h_above : O.chosenPlace i ∈ placesAboveM D := ⟨l, hv⟩
    obtain ⟨h_fin, -⟩ := hR.local_conditions _ (by
      simp only [Set.mem_sdiff, mem_placesAboveEllM, h_above, or_true, not_true_eq_false, and_false,
        not_false_eq_true]) hA
