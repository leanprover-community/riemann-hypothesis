module

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Second
public import Lib.Adelic.Adeles.IdeleModulus
public import Lib.Adelic.Unitary.Defs
import Lib.General.Algebra.IntegerPowerProducts
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Adelic Minkowski theorems and counts of rational points in boxes

This file proves Minkowski's first theorem and the upper bound in his second theorem over the
adeles, for the lattice attached to `y : GL n (𝔸 E)`. This lattice consists of the rational vectors
`ξ` with `y⁻¹ ξ` integral at the finite places, measured by `y⁻¹ ξ` at the infinite places. Here
`New.𝔸 E` is `ℂ ^ f × 𝔸f E` with `f = New.Core.numInfPlaces E`; here `[CMType E]` makes `E` a number
field whose infinite places are all complex, each place `w` with a chosen embedding `Φ w : E → ℂ`.
`New.toAdele` is the diagonal embedding, `New.ideleAbs` the adelic absolute value and `New.Ô` the
ring of integral finite adeles, and the unit box is `ball 0 1 ×ˢ Ô E` (sup norm) in each coordinate.

## Main definitions and results

* `New.minkowski_first`: a lower bound for the number of rational `ξ` with `y⁻¹ ξ` in the unit box.
* `New.Core.twoAtInfinity`, `New.Core.dyadicDiag`, `New.Core.profileBases`: the idele that is `2` at
  infinity, the diagonal matrices `D` of its powers, and the rational bases `Y` with `y⁻¹ Y D⁻¹` in
  a given set.
* `New.Core.frameLattice`, `New.Core.frameLength`: the lattice of `y` and the Euclidean length of
  `y⁻¹ ξ` at infinity.
* `New.Core.minkowski_second_theorem`: the second theorem. The lattice contains a basis of `E ^ n`
  for which `|det y|` times the product of the `2 f`-th powers of the lengths is bounded in terms of
  `f`, `n` and the discriminant. The proof transports `y` across the isomorphism between `New.𝔸 E`
  and Mathlib's adele ring `𝔸[E]` and delegates to Tau Ceti's adelic Minkowski second theorem.
* `New.exists_basis_frameLength_le_two_zpow`: a bound of the same kind, with a larger constant, for
  the lengths rounded up to powers `2 ^ x j`.
* `New.Core.encard_le_of_dyadic_box`: at most `C * 4 ^ (f * ∑ i, (x i)⁺)` rational vectors `ξ` have
  the vector of the `twoAtInfinity E ^ (-x i) * ξ i` in a given compact set.
* `New.Core.exists_eq_zero_of_zpow_mul_mem`: for a compact set `B` of adeles and all large `m`, no
  nonzero `a` in `E` has `twoAtInfinity E ^ m * a` in `B`.

Notions from other files:
* `New.ratVectors`: the image of `E ^ n` in `𝔸 E ^ n` under the diagonal embedding, as an additive
  subgroup.

## Relation to the literature

Part of a known result: Reduction theory, here the adelic Minkowski theorems. For Mahler-Godement
compactness and finite covolume see `Lib.Adelic.Reduction.FiniteVolume`.
-/

@[expose] public section

noncomputable section

/-! ## Minkowski's first theorem with multiplicity -/

section MinkowskiFirst

open Set ENNReal Fintype Matrix MeasureTheory Metric NumberField Measure

namespace New

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n] (y : GL n (𝔸 E))

/-- Unfolding: the number of rational `ξ` with `y⁻¹ (ξ + x) ∈ S`, integrated over the quotient of
`𝔸 ^ n` by the subgroup `E ^ n = ratVectors E n`, is `|det y| * volume S`. The integral over the
quotient is taken against `quotMeasure`, the measure on `𝔸 ^ n` given by `volume` weighted by a
cutoff for this subgroup; its total mass is the covolume `1`. -/
lemma lintegral_encard_rat_points {S : Set (n → 𝔸 E)} (hS : MeasurableSet S) :
    ENNReal.ofReal (ideleAbs y.det) * volume S =
      ∫⁻ x : n → 𝔸 E, {ξ : n → E |
        y⁻¹.val *ᵥ (toAdele ∘ ξ + x) ∈ S}.encard ∂(ratVectors E n).quotMeasure := by
  -- Unfolding: `(x, ξ) ↦ y⁻¹ (ξ + x)` carries `quotMeasure ⊗ count` to `|det y| • volume`. The
  -- measure of the preimage of `S` is the left side, and by Fubini it is also the right side.
  have h_scale : MeasurePreserving (y⁻¹.1 *ᵥ ·) volume (ENNReal.ofReal (ideleAbs y.det) • volume) :=
    ⟨by fun_prop, (volume_map_mulVec_adele y⁻¹).trans (by simp)⟩
  have h_unfold : MeasurePreserving (fun p : (n → 𝔸 E) × ratVectors E n ↦ y⁻¹.val *ᵥ (p.2 +ᵥ p.1))
      ((ratVectors E n).quotMeasure.prod count) (ENNReal.ofReal (ideleAbs y.det) • volume) :=
    h_scale.comp measurePreserving_addOrbitMeasure
  rw [← smul_eq_mul, ← smul_apply, ← h_unfold.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply (h_unfold.measurable hS)]
  refine lintegral_congr fun x ↦ ?_
  -- the fibre over `x` is counted in `ratVectors E n`, the image of `n → E` under `toAdele ∘ ·`
  rw [count_apply .of_discrete]
  let e : (n → E) ≃ ratVectors E n := .ofInjective _ (toAdele (E := E)).injective.comp_left
  exact_mod_cast encard_congr e.subtypeEquivOfSubtype.symm

omit [DecidableEq n] in
/-- For `0 ≤ r`, the box of adelic vectors with entries of absolute value below `r` at the
`f = numInfPlaces E` infinite places and integral at the finite places has volume
`((r ^ 2 * π * (2 / rd)) ^ f) ^ card n`, where `rd = rootDiscr E` is the root discriminant. -/
lemma volume_pi_ball_prod_integral {r : ℝ} (hr : 0 ≤ r) :
    volume (univ.pi fun _ : n ↦ (ball 0 r ×ˢ Ô E : Set (𝔸 E))) = ENNReal.ofReal
      (((r ^ 2 * Real.pi * (2 / rootDiscr E)) ^ Core.numInfPlaces E) ^ card n) := by
  have h_inf : volume (ball (0 : InfinitePlace E → ℂ) r) =
      ENNReal.ofReal (r ^ 2 * Real.pi) ^ Core.numInfPlaces E := by
    simp [volume_pi, ball_pi' _ r, ofReal_mul (sq_nonneg r), ofReal_pow hr, ← NNReal.coe_real_pi]
  have h_entry : volume (ball 0 r ×ˢ Ô E : Set (𝔸 E)) =
      ENNReal.ofReal ((r ^ 2 * Real.pi * (2 / rootDiscr E)) ^ Core.numInfPlaces E) := by
    rw [volume_eq_prod, prod_prod, h_inf, volume_Ô, mul_pow (r ^ 2 * Real.pi), ← inv_div, inv_pow,
      ← volÔ_eq, ← ofReal_pow (by positivity), ofReal_mul (by positivity), ofReal_coe_nnreal]
  rw [volume_pi, pi_pi, h_entry, Finset.prod_const, Finset.card_univ,
    ← ofReal_pow (by positivity [rootDiscr_pos E])]

open Pointwise in
/-- Minkowski's first theorem with multiplicity: for `y` in `GL n (𝔸 E)`, the adelic absolute value
`|det y|` is at most `(2 rd) ^ (f n)` times the number of `ξ` in `E ^ n` with `y⁻¹ ξ` integral at
the finite places and all its entries of absolute value below `1` at the infinite places. Here
`rd = rootDiscr E` is the root discriminant, `f` the number of infinite places and `n` stands for
`card n`. -/
lemma minkowski_first :
    ENNReal.ofReal (ideleAbs y.det) ≤
      ENNReal.ofReal (((2 * rootDiscr E) ^ Core.numInfPlaces E) ^ card n) *
        {ξ : n → E | ∀ i : n, (y⁻¹.val *ᵥ toAdele ∘ ξ) i ∈ ball 0 1 ×ˢ Ô E}.encard := by
  -- Blichfeldt's argument for the box `S` of radius `1 / 2`: two rational points of a translate of
  -- `y S` differ by a point of `y` times the box of radius `1`.
  let box : Set (𝔸 E) := ball 0 2⁻¹ ×ˢ Ô E
  let S : Set (n → 𝔸 E) := univ.pi fun _ ↦ box
  set N : ℕ∞ := {ξ : n → E | ∀ i : n, (y⁻¹.val *ᵥ toAdele ∘ ξ) i ∈ ball 0 1 ×ˢ Ô E}.encard
  have h_count (x : n → 𝔸 E) : {ξ : n → E | y⁻¹.val *ᵥ (toAdele ∘ ξ + x) ∈ S}.encard ≤ N := by
    obtain h_empty | ⟨ξ₀, hξ₀⟩ := {ξ | y⁻¹.val *ᵥ (toAdele ∘ ξ + x) ∈ S}.eq_empty_or_nonempty
    · simp only [h_empty, encard_empty, zero_le]
    refine encard_le_encard_of_injOn (f := (· - ξ₀)) (fun ξ hξ i ↦ ?_) sub_left_injective.injOn
    simpa [box, mulVec_add, mulVec_sub, ← two_mul] using
      sub_mem_sub (hξ i (mem_univ i)) (hξ₀ i (mem_univ i))
  -- Averaging the count over the translates gives `|det y| vol S`.
  have h_mean : .ofReal (ideleAbs y.det) * volume S ≤ (N : ℝ≥0∞) := by
    rw [lintegral_encard_rat_points y (.univ_pi fun _ ↦ (isOpen_ball.prod isOpen_Ô).measurableSet)]
    exact lintegral_le_const (.of_forall fun x ↦ mod_cast h_count x)
  -- It remains to see `1 ≤ ((2 rd) ^ f) ^ n * vol S`, and the right side is `π ^ (f n)`.
  set c : ℝ := ((2 * rootDiscr E) ^ Core.numInfPlaces E) ^ card n with hc
  have h_base : 2 * rootDiscr E * (2⁻¹ ^ 2 * Real.pi * (2 / rootDiscr E)) = Real.pi := by
    field [(rootDiscr_pos E).ne']
  have h_vol : 1 ≤ ENNReal.ofReal c * volume S := by
    rw [volume_pi_ball_prod_integral (by positivity),
      ← ofReal_mul (by positivity [rootDiscr_pos E]), hc, ← mul_pow, ← mul_pow, h_base,
      one_le_ofReal]
    exact one_le_pow₀ (one_le_pow₀ (by linarith [Real.two_le_pi]))
  calc _ ≤ ENNReal.ofReal c * volume S * ENNReal.ofReal (ideleAbs y.det) :=
        le_mul_of_one_le_left' h_vol
    _ ≤ ENNReal.ofReal c * N := by grw [mul_assoc, mul_comm (volume S), h_mean]

/-- Minkowski's first theorem: if `|det y| > (2 * rootDiscr E) ^ (f * n)`, with `f` the number of
infinite places, some nonzero rational `ξ` has `y⁻¹ ξ` integral at the finite places and all
its entries of absolute value `< 1` at the infinite places. -/
lemma exists_ne_zero_inv_mulVec_mem
    (h_det : ((2 * rootDiscr E) ^ Core.numInfPlaces E) ^ card n < ideleAbs y.det) :
    ∃ ξ : n → E, (∀ i : n, (y⁻¹.val *ᵥ toAdele ∘ ξ) i ∈ ball 0 1 ×ˢ Ô E) ∧ ξ ≠ 0 := by
  -- more than one rational `ξ` has `y⁻¹ ξ` in the box, so one of them is not zero
  have h_count : 1 < {ξ : n → E | ∀ i : n, (y⁻¹.val *ᵥ toAdele ∘ ξ) i ∈ ball 0 1 ×ˢ Ô E}.encard :=
    mod_cast one_lt_of_lt_mul_right (α := ℝ≥0∞)
      (((ofReal_lt_ofReal_iff ideleAbs_pos).2 h_det).trans_le (minkowski_first y))
  exact exists_ne_of_one_lt_encard h_count 0

end New

end MinkowskiFirst

/-! ## Minkowski's second theorem and counts of rational points in boxes -/

section MinkowskiSecond

open NumberField Finset Fintype Prod Complex Int Matrix Real Function Metric

namespace New.Core

variable (E : Type _) [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]

/-! ### Isometries, determinants and powers of two at infinity -/

/-- The idele of `E` that is `2` at all infinite places and `1` at the finite places. -/
def twoAtInfinity (E : Type _) [Field E] [NumberField E] : (𝔸 E)ˣ :=
  Units.map ⟨⟨fun z : ℂ ↦ (fun _ ↦ z, 1), rfl⟩, by aesop⟩ (Units.mk0 2 (by simp))

variable {E}

/-- A matrix `Q` with orthonormal columns, that is `Qᴴ * Q = 1`, preserves the sum of the squared
absolute values of the entries of a vector. -/
lemma sum_norm_sq_mulVec_of_isometry {m : Type*} [Fintype m] {Q : Matrix m n ℂ} (hQ : Qᴴ * Q = 1)
    (v : n → ℂ) : ∑ i : m, ‖(Q *ᵥ v) i‖ ^ 2 = ∑ i : n, ‖v i‖ ^ 2 := by
  have h_inner : star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hQ, one_mulVec]
  simpa [dotProduct, ← ofReal_inj, ← conj_mul'] using h_inner

/-- The adelic absolute value of the determinant of the adelic matrix with components `a w` at the
infinite places `w` and finite part `b` (`mkAdelicGL`) is the product of the `‖det (a w)‖ ^ 2` and
of the absolute value `finIdeleAbs` of the finite idele `det b`. -/
lemma ideleAbs_det_mkAdelicGL {E : Type _} [Field E] [NumberField E]
    (a : InfinitePlace E → GL n ℂ) (b : GL n (𝔸f E)) :
    ideleAbs (mkAdelicGL (a, b)).det =
      (∏ w : InfinitePlace E, ‖(a w).val.det‖ ^ 2) * finIdeleAbs b.det := by
  simp [finIdeleAbs, ideleAbs, det_apply, fst_sum, fst_prod, snd_sum, snd_prod]

/-- For an integer vector `x`, the diagonal adelic matrix whose `i`-th entry is `2 ^ x i` at the
infinite places and `1` at the finite places. -/
def dyadicDiag {E : Type _} [Field E] [NumberField E]
    (x : n → ℤ) : GL n (𝔸 E) := diagGL fun i : n ↦ twoAtInfinity E ^ x i

/-- The set of `Y` in `GL n E` with `y⁻¹ Y D⁻¹` in `M`, where `D = dyadicDiag x` is diagonal with
entries `2 ^ x i` at infinity and `1` at the finite places. -/
def profileBases (M : Set (GL n (𝔸 E))) (x : n → ℤ) (y : GL n (𝔸 E)) : Set (GL n E) :=
  {Y : GL n E | y⁻¹ * Y.map toAdele * (dyadicDiag x)⁻¹ ∈ M}

/-- The adeles with components of absolute value at most `r` (by default `1`) at the infinite places
and integral at the finite places form a compact set. -/
lemma isCompact_closedBall_prod_integral {E : Type _} [Field E] [NumberField E] (r : ℝ := 1) :
    IsCompact (closedBall 0 r ×ˢ Ô E : Set (𝔸 E)) :=
  (isCompact_closedBall 0 r).prod isCompact_Ô

/-- The matrix `dyadicDiag x`, with diagonal entries `2 ^ x i` at the infinite places and `1` at
the finite ones, has determinant of adelic absolute value `(2 ^ (2 f)) ^ ∑ i, x i`, with `f` the
number of infinite places. -/
lemma ideleAbs_det_dyadicDiag {E : Type _} [Field E] [NumberField E] (x : n → ℤ) :
    ideleAbs (dyadicDiag x : GL n (𝔸 E)).det = (2 ^ (2 * numInfPlaces E)) ^ ∑ i : n, x i := by
  have h_two : ideleAbs (twoAtInfinity E) = 2 ^ (2 * numInfPlaces E) := by
    simp [ideleAbs, twoAtInfinity, pow_mul]
  have h_det : (dyadicDiag x : GL n (𝔸 E)).det = ∏ i : n, twoAtInfinity E ^ x i :=
    Units.ext (by simp [dyadicDiag, diagGL])
  simp [h_det, h_two, DiscreteSeries.zpow_sum_of_ne_zero]

/-- The matrix `dyadicDiag x` for natural exponents `x i` has determinant of adelic absolute value
`((2 ^ f) ^ ∑ i, x i) ^ 2`, with `f` the number of infinite places. -/
lemma ideleAbs_det_dyadicDiag_natCast {E : Type _} [Field E] [NumberField E] (x : n → ℕ) :
    ideleAbs (dyadicDiag fun i : n ↦ (x i : ℤ) : GL n (𝔸 E)).det =
      ((2 ^ numInfPlaces E) ^ ∑ i : n, x i) ^ 2 := by
  rw [ideleAbs_det_dyadicDiag, ← Nat.cast_sum, zpow_natCast]
  ring

/-- For natural exponents `x i`, all entries of the inverse of `dyadicDiag x` (the diagonal matrix
with entries `2 ^ x i` at the infinite places and `1` at the finite ones) have absolute value at
most `1` at the infinite places and lie in the ring `Ô E` of integral finite adeles. -/
lemma dyadicDiag_inv_mem {E : Type _} [Field E] [NumberField E] (x : n → ℕ) :
    (dyadicDiag fun i : n ↦ (x i : ℤ) : GL n (𝔸 E))⁻¹.val ∈
      Set.matrix (closedBall (0 : InfinitePlace E → ℂ) 1 ×ˢ Ô E) := by
  simpa [dyadicDiag, diagonal_mem_matrix_iff, Pi.pow_def, twoAtInfinity, ← map_inv] using
    fun i ↦ inv_le_one_of_one_le₀ (one_le_pow₀ (n := x i) (one_le_two (α := ℝ)))

/-- The inverse of `dyadicDiag x` multiplies the `i`-th entry of an adelic vector by
`twoAtInfinity E ^ (-x i)`. -/
lemma dyadicDiag_inv_mulVec_apply {E : Type _} [Field E] [NumberField E] (x : n → ℤ) (v : n → 𝔸 E)
    (i : n) :
    ((dyadicDiag x)⁻¹.val *ᵥ v) i = (twoAtInfinity E ^ (-x i)).val * v i := by
  simp [dyadicDiag, diagGL, mulVec_diagonal, ← map_inv, -map_zpow]

/-- An invertible matrix with entries in `E` has, over the adeles, a determinant of absolute value
`1`: this is the product formula for `det Y`. -/
@[simp↓]
lemma ideleAbs_det_map_toAdele (Y : GL n E) : ideleAbs (Y.map toAdele).det = 1 := by
  rw [Y.map_det toAdele, ideleAbs_toAdele]

variable (z : GL n (𝔸 E))

/-- The lattice `E ^ n ∩ z_f Ô ^ n` of an adelic frame `z`: the rational vectors `ξ` such that
`z⁻¹ ξ` is integral at the finite places. -/
def frameLattice : Set (n → E) :=
  {ξ : n → E | ∀ i : n, ((z⁻¹.val *ᵥ toAdele ∘ ξ) i).2 ∈ Ô E}

/-- The length of a rational vector `ξ` at an adelic frame `z`: the Euclidean norm of the
coordinates of `z⁻¹ ξ` at all infinite places together. -/
def frameLength (ξ : n → E) : ℝ :=
  ‖WithLp.toLp 2 fun p : InfinitePlace E × n ↦ ((z⁻¹.val *ᵥ toAdele ∘ ξ) p.2).1 p.1‖

/-- Each coordinate of `z⁻¹ ξ` at an infinite place `w` has absolute value at most the length
`frameLength z ξ`, the Euclidean norm of all these coordinates together. -/
lemma norm_apply_le_frameLength (ξ : n → E) (w : InfinitePlace E) (i : n) :
    ‖((z⁻¹.val *ᵥ toAdele ∘ ξ) i).1 w‖ ≤ frameLength z ξ :=
  PiLp.norm_apply_le
    (WithLp.toLp 2 fun p : InfinitePlace E × n ↦ ((z⁻¹.val *ᵥ toAdele ∘ ξ) p.2).1 p.1) (w, i)

section
open IsDedekindDomain
open scoped Classical NumberField.AdeleRing

/-- The automorphism of `ℂ` (identity or conjugation) carrying `w.embedding` to `Φ w`. -/
private def placeConj (E : Type*) [Field E] [CMType E] (w : InfinitePlace E) : ℂ ≃+* ℂ :=
  if w.embedding = Φ w then RingEquiv.refl ℂ else Complex.conjAe.toRingEquiv

/-- Ring isomorphism identifying Mathlib's adele ring `𝔸[E]` with `New.𝔸 E` for a CM field `E`,
aligning `w.embedding` with `Φ w` at each infinite place and leaving the finite adeles unchanged. -/
private def adeleRingEquiv (E : Type*) [Field E] [CMType E] : 𝔸[E] ≃+* 𝔸 E :=
  RingEquiv.prodCongr
    (RingEquiv.piCongrRight fun w ↦
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (IsTotallyComplex.isComplex w)).trans (placeConj E w))
    (RingEquiv.refl (𝔸f E))

private lemma norm_fst_adeleRingEquiv_symm (a : 𝔸 E) (w : InfinitePlace E) :
    ‖((adeleRingEquiv E).symm a).1 w‖ = ‖a.1 w‖ := by
  have h_fwd (b : 𝔸[E]) : ‖(adeleRingEquiv E b).1 w‖ = ‖b.1 w‖ := by
    rw [← InfinitePlace.Completion.norm_extensionEmbedding w (b.1 w)]
    change ‖placeConj E w _‖ = _
    unfold placeConj
    split_ifs <;> simp
  rw [← h_fwd, RingEquiv.apply_symm_apply]

/-- `adeleRingEquiv` identifies Mathlib's diagonal embedding of `E` with `New.toAdele`. -/
private lemma adeleRingEquiv_symm_toAdele (x : E) :
    (adeleRingEquiv E).symm (toAdele x) = algebraMap E 𝔸[E] x := by
  refine (adeleRingEquiv E).symm_apply_eq.2 (Prod.ext (funext fun w ↦ ?_) rfl)
  change Φ w x = placeConj E w (InfinitePlace.Completion.extensionEmbedding w
    ((algebraMap E 𝔸[E] x).1 w))
  rw [AdeleRing.algebraMap_fst_def, InfiniteAdeleRing.algebraMap_apply,
    InfinitePlace.Completion.extensionEmbedding_coe, WithAbs.equiv_apply, WithAbs.ofAbs_toAbs]
  unfold placeConj
  split_ifs with h
  · exact (DFunLike.congr_fun h x).symm
  · exact (DFunLike.congr_fun ((InfinitePlace.mk_eq_iff.1 (by simp)).resolve_left h) x).symm

/-- Transporting `z ∈ GL n (𝔸 E)` to `GL n 𝔸[E]` preserves the idele modulus of `det z`. -/
private lemma ideleNorm_det_map_symm :
    ((TauCeti.GlobalNumberFields.ideleNorm
      (z.map (adeleRingEquiv E).symm.toRingHom).det : NNReal) : ℝ) = ideleAbs z.det := by
  rw [GeneralLinearGroup.map_det, TauCeti.GlobalNumberFields.coe_ideleNorm, ideleAbs_apply]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [InfinitePlace.completionNormalizedAbsValue_of_isComplex w (IsTotallyComplex.isComplex w),
      InfinitePlace.coe_ideleInfiniteCoord]
    exact congrArg (· ^ 2) (norm_fst_adeleRingEquiv_symm z.det.val w)
  · exact finprod_congr fun v ↦ by rw [HeightOneSpectrum.coe_ideleFiniteCoord]; rfl

/-- Applying `(z.map adeleRingEquiv.symm)⁻¹` to a rational vector `ξ` is the image under
`adeleRingEquiv.symm` of `z⁻¹ ξ`. -/
private lemma inv_mulVec_map_symm (ξ : n → E) (i : n) :
    ((((z.map (adeleRingEquiv E).symm.toRingHom)⁻¹ : GL n 𝔸[E]) : Matrix n n 𝔸[E]) *ᵥ
        (algebraMap E 𝔸[E] ∘ ξ)) i =
      (adeleRingEquiv E).symm ((z⁻¹.val *ᵥ (toAdele ∘ ξ)) i) := by
  have hξ : algebraMap E 𝔸[E] ∘ ξ = (adeleRingEquiv E).symm.toRingHom ∘ (toAdele ∘ ξ) :=
    funext fun j ↦ (adeleRingEquiv_symm_toAdele (ξ j)).symm
  have hM : (((z.map (adeleRingEquiv E).symm.toRingHom)⁻¹ : GL n 𝔸[E]) : Matrix n n 𝔸[E]) =
      z⁻¹.val.map (adeleRingEquiv E).symm.toRingHom := by
    rw [← map_inv]; exact Matrix.ext fun j k ↦ GeneralLinearGroup.map_apply _ j k _
  rw [hξ, hM, ← RingHom.map_mulVec]; rfl

private lemma mem_frameLattice_map_symm_iff {ξ : n → E} :
    ξ ∈ ((z.map (adeleRingEquiv E).symm.toRingHom).map
        (RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E])).frameLattice ↔
      ξ ∈ frameLattice z := by
  rw [GeneralLinearGroup.mem_frameLattice_map_snd_iff]
  exact forall_congr' fun i ↦ by rw [inv_mulVec_map_symm]; rfl

private lemma frameLength_map_symm (ξ : n → E) :
    GeneralLinearGroup.frameLength (z.map (adeleRingEquiv E).symm.toRingHom) ξ =
      frameLength z ξ := by
  rw [GeneralLinearGroup.frameLength_def, frameLength, PiLp.norm_eq_of_L2,
    Fintype.sum_prod_type_right]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w _ ↦ by
    rw [inv_mulVec_map_symm, norm_fst_adeleRingEquiv_symm]

/-- Minkowski's second theorem over `E`. For `z` in `GL n (𝔸 E)` the lattice `frameLattice z`, of
the rational `ξ` with `z⁻¹ ξ` integral at the finite places, contains a basis `y 0, …, y (n - 1)`
of `E ^ n`, ordered by length, with `|det z| * ∏ j, ‖y j‖ ^ (2 f) ≤ (2 f n rd) ^ (f n)`. Here
`‖ξ‖ = frameLength z ξ` is the Euclidean norm of `z⁻¹ ξ` at all infinite places together, `f` is
the number of infinite places, `n` stands for `card n`, `rd` is the root discriminant and
`|det z|` the adelic absolute value. Only the upper bound of the theorem is proved.

This is a special case of [Bombieri and Vaaler, *On Siegel's Lemma*
(Theorem 3, p. 18)][bombieri-vaaler1983]. -/
theorem minkowski_second_theorem :
    ∃ y : Fin (Fintype.card n) → n → E,
      LinearIndependent E y ∧
      (∀ j : Fin (Fintype.card n), y j ∈ frameLattice z) ∧
      (Monotone fun j : Fin (Fintype.card n) ↦ frameLength z (y j)) ∧
      ideleAbs z.det * ∏ j : Fin (Fintype.card n), frameLength z (y j) ^ (2 * numInfPlaces E) ≤
        (2 * (numInfPlaces E * Fintype.card n) * rootDiscr E) ^
          (numInfPlaces E * Fintype.card n) := by
  -- Transport `z` to `GL n 𝔸[E]` and apply Tau Ceti's adelic Minkowski second theorem.
  obtain ⟨v, h_indep, h_mem, h_mono, h_bound⟩ :=
    GeneralLinearGroup.exists_linearIndependent_ideleNorm_det_mul_prod_frameLength_le_rootDiscr
      (z.map (adeleRingEquiv E).symm.toRingHom)
  rw [ideleNorm_det_map_symm] at h_bound
  simp only [frameLength_map_symm] at h_mono h_bound
  refine ⟨v, h_indep, fun j ↦ (mem_frameLattice_map_symm_iff z).1 (h_mem j), h_mono,
    h_bound.trans ?_⟩
  -- Tau Ceti gives `(f * n * rd) ^ (f * n)`, which is at most `(2 * (f * n) * rd) ^ (f * n)`.
  have := rootDiscr_pos E
  rw [mul_assoc 2]
  exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) one_le_two) _

/-- Minkowski's second theorem with dyadic bounds. For `y` in `GL n (𝔸 E)` there are an invertible
matrix `Y` over `E` and integers `x j` such that each row `Y j` lies in `frameLattice y` (the
vectors `ξ ∈ Eⁿ` with `y⁻¹ ξ` integral at all finite places) and has `frameLength` at most
`2 ^ x j`, and `|det y| * (2 ^ (2 f)) ^ ∑ j, x j ≤ (8 f n rd) ^ (f n)`. Here `frameLength y ξ` is
the Euclidean norm of the coordinates of `y⁻¹ ξ` at all infinite places together, `f` is the number
of infinite places, `n` stands for `card n`, `rd` is the root discriminant and `|det y|` is the
adelic absolute value. -/
theorem _root_.New.exists_basis_frameLength_le_two_zpow (y : GL n (𝔸 E)) :
    ∃ (Y : Matrix n n E) (x : n → ℤ),
      Y.det ≠ 0 ∧
      (∀ j : n, Y j ∈ frameLattice y) ∧
      (∀ j : n, frameLength y (Y j) ≤ 2 ^ x j) ∧
      ideleAbs y.det * (2 ^ (2 * numInfPlaces E)) ^ ∑ j : n, x j ≤
        (8 * (numInfPlaces E * Fintype.card n) * rootDiscr E) ^
          (numInfPlaces E * Fintype.card n) := by
  -- Transport `y` to `GL n 𝔸[E]` and transpose Tau Ceti's column-reduced basis into rows.
  obtain ⟨Y, x, h_col, h_len, h_vol⟩ :=
    GeneralLinearGroup.exists_frameLength_le_two_zpow (y.map (adeleRingEquiv E).symm.toRingHom)
  rw [ideleNorm_det_map_symm, finrank_eq_two_mul_card_infinitePlace] at h_vol
  refine ⟨Y.valᵀ, x, by rw [det_transpose]; exact (GeneralLinearGroup.det Y).ne_zero,
    fun j ↦ (mem_frameLattice_map_symm_iff y).1 (h_col j),
    fun j ↦ by rw [← frameLength_map_symm y]; exact h_len j, h_vol.trans ?_⟩
  -- Simplify `(2 √(f n)) ^ (2 f n) * √|discr E| ^ n = (4 f n rd) ^ (f n) ≤ (8 f n rd) ^ (f n)`.
  have := rootDiscr_pos E
  rw [abs_discr_eq_rootDiscr_pow, Real.sqrt_sq (by positivity), mul_assoc 2, pow_mul, mul_pow,
    Real.sq_sqrt (by positivity), ← pow_mul, ← mul_pow]
  gcongr; norm_num
end

open MeasureTheory ENNReal Set

/-! ### Counting rational points -/

open Pointwise in
/-- Let `box` be the set of adelic vectors with entries of size at most `1` at infinity and
integral at the finite places, and let `t = twoAtInfinity E` be the idele that is `2` at infinity
and `1` at the finite places. If the vector of the `t ^ (-x i) * u i` lies in `B` and `v` lies in
`F`, then `u + v` multiplied by the inverse of the diagonal matrix of the `t ^ max (x i) 0` lies in
`box * B + box * F`. -/
lemma dyadicDiag_toNat_inv_mulVec_add_mem {B F : Set (n → 𝔸 E)} (x : n → ℤ) {u v : n → 𝔸 E}
    (hu : (fun i : n ↦ (twoAtInfinity E ^ (-x i)).val * u i) ∈ B) (hv : v ∈ F) :
    (dyadicDiag fun i : n ↦ ((x i).toNat : ℤ))⁻¹.val *ᵥ (u + v) ∈
      (univ.pi fun _ : n ↦ (closedBall 0 1 ×ˢ Ô E : Set (𝔸 E))) * B +
        (univ.pi fun _ : n ↦ (closedBall 0 1 ×ˢ Ô E : Set (𝔸 E))) * F := by
  -- nonpositive powers of `twoAtInfinity E` lie in the box, and `-x⁺ = (-x⁺ + x) - x`
  set box : Set (n → 𝔸 E) := univ.pi fun _ ↦ closedBall 0 1 ×ˢ Ô E
  have pow_mem (m : n → ℤ) (hm : m ≤ 0) : (fun i ↦ (twoAtInfinity E ^ m i).val) ∈ box := by
    simpa [box, field, twoAtInfinity, ← map_zpow, Pi.le_def] using hm
  have h_eq : (dyadicDiag fun i ↦ ((x i).toNat : ℤ))⁻¹.val *ᵥ (u + v) =
      (fun i ↦ (twoAtInfinity E ^ (-x⁺ + x) i).val) *
          (fun i ↦ (twoAtInfinity E ^ (-x i)).val * u i) +
        (fun i ↦ (twoAtInfinity E ^ (-x⁺) i).val) * v := by
    ext1 i
    simp only [dyadicDiag_inv_mulVec_apply, show ((x i).toNat : ℤ) = x⁺ i by simp [posPart],
      Pi.add_apply, Pi.mul_apply, Pi.neg_apply, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add,
      add_neg_cancel_right, mul_add]
  rw [h_eq]
  exact Set.add_mem_add (Set.mul_mem_mul (pow_mem _ (neg_add_nonpos_iff.2 (le_posPart x))) hu)
    (Set.mul_mem_mul (pow_mem _ (neg_nonpos.2 (posPart_nonneg x))) hv)

open Pointwise in
omit [DecidableEq n] in
/-- Counting rational points in a box. For a compact set `B` of adelic vectors there is a finite `C`
with the following property. For every `x : n → ℤ`, let `f a` (`a ∈ S`) be a family of distinct
rational vectors such that the vector with entries `twoAtInfinity E ^ (-x i) * f a i` lies in `B`
for every `a`, where `twoAtInfinity E` is the idele that is `2` at infinity and `1` at the finite
places. Then the family has at most `C * ((2 ^ r) ^ ∑ i, max (x i) 0) ^ 2` members, with
`r = numInfPlaces E` the number of infinite places. -/
lemma encard_le_of_dyadic_box {α : Type*} {B : Set (n → 𝔸 E)} (hB : IsCompact B) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (x : n → ℤ) {S : Set α} (f : α → n → E),
        (h_inj : InjOn f S) →
        (h_mem : ∀ a ∈ S, (fun i : n ↦ (twoAtInfinity E ^ (-x i)).val * toAdele (f a i)) ∈ B) →
        S.encard ≤ C * ENNReal.ofReal (((2 ^ numInfPlaces E) ^ ∑ i : n, (x i).toNat) ^ 2) := by
  classical
  -- Let `F` be a compact set into which every `v` is moved by a rational vector. Translate the
  -- points `f a` so that all land in `D K`, with `K = box * B + box * F` and `D = dyadicDiag x⁺`,
  -- and count the rational points there on average (`lintegral_encard_rat_points`).
  obtain ⟨F, hF, h_move⟩ :=
    IsCovolOneLattice.exists_compact_cover_of_range (ratVectors E n) rfl
  let box : Set (n → 𝔸 E) := univ.pi fun _ ↦ closedBall 0 1 ×ˢ Ô E
  let K : Set (n → 𝔸 E) := box * B + box * F
  have hK : IsCompact K :=
    have h_box := isCompact_univ_pi fun _ ↦ isCompact_closedBall_prod_integral
    (h_box.mul hB).add (h_box.mul hF)
  refine ⟨volume K, hK.measure_ne_top, fun x S f h_inj h_mem ↦ ?_⟩
  let D : GL n (𝔸 E) := dyadicDiag fun i ↦ ((x i).toNat : ℤ)
  -- for each shift `v`, add to the points `f a` the rational vector `ξ` that moves `v` into `F`
  have h_count (v : n → 𝔸 E) :
      S.encard ≤ {η : n → E | D⁻¹.val *ᵥ (toAdele ∘ η + v) ∈ K}.encard := by
    obtain ⟨ξ, hξ⟩ := h_move v
    refine encard_le_encard_of_injOn (f := fun a ↦ f a + ξ) (fun a ha ↦ ?_)
      ((add_left_injective ξ).comp_injOn h_inj)
    have h_add : toAdele ∘ (f a + ξ) + v = toAdele ∘ f a + (toAdele ∘ ξ + v) := by
      simp [add_assoc]
    rw [mem_ofPred_eq, h_add]
    exact dyadicDiag_toNat_inv_mulVec_add_mem x (h_mem a ha) hξ
  -- the mean of these counts over `v` is `|det D| * volume K`
  rw [mul_comm (volume K), ← ideleAbs_det_dyadicDiag_natCast,
    lintegral_encard_rat_points D hK.measurableSet]
  exact (le_iInf fun v ↦ mod_cast h_count v).trans (iInf_le_lintegral _)

end New.Core

end MinkowskiSecond

/-! ## Rational elements scaled into a compact set of adeles -/

open Pointwise in
/-- For a compact set `B` of adeles there is an integer `c` such that, for every integer `e < c`, an
element `a` of `E` (embedded diagonally by `toAdele`) that lies in `B` after multiplication by
`2 ^ (-e)` at the infinite places, that is by `twoAtInfinity E ^ (-e)`, is zero. -/
lemma New.Core.exists_eq_zero_of_zpow_mul_mem {E : Type*} [Field E] [CMType E] {B : Set (𝔸 E)}
    (hB : IsCompact B) :
    ∃ c : ℤ, ∀ e : ℤ, e < c → ∀ {a : E},
      (twoAtInfinity E ^ (-e)).val * toAdele a ∈ B → a = 0 := by
  -- The set `F` of rational points of `box * B` is finite, so some `N : ℕ` is not a quotient of two
  -- of its elements. But for `e < -N` both `N * a` and `a` lie in `F`, which forces `a = 0`.
  let box : Set (𝔸 E) := Metric.closedBall 0 1 ×ˢ Ô E
  let F : Set E := {x | toAdele x ∈ box * B}
  have F_finite : F.Finite :=
    finite_setOf_toAdele_mem (isCompact_closedBall_prod_integral.mul hB)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : E) ∉ F / F :=
    ((F_finite.div F_finite).preimage_embedding Nat.castEmbedding).exists_notMem
  refine ⟨-N, fun e _ a ha ↦ by_contra fun ha_ne ↦ ?_⟩
  have h_multiple (k : ℕ) (hk : k * (2 : ℝ) ^ e ≤ 1) : k * a ∈ F := by
    have h_box : k * (twoAtInfinity E ^ e).val ∈ box := by
      simpa [box, twoAtInfinity, ← map_zpow, Pi.mul_def] using hk
    -- `toAdele (k * a) = (k * 2 ^ e) * (2 ^ (-e) * a)`
    simpa [F, mul_assoc] using Set.mul_mem_mul h_box ha
  have h_scale : (N : ℝ) * 2 ^ e ≤ 2 ^ N * 2 ^ (-N : ℤ) := by
    gcongr
    exacts [mod_cast N.lt_two_pow_self.le, one_le_two]
  have h_one : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by lia)
  have ha_mem : a ∈ F := by simpa using h_multiple 1 (by simpa using h_one)
  exact hN ⟨N * a, h_multiple N (by simpa using h_scale), a, ha_mem,
    mul_div_cancel_right₀ (N : E) ha_ne⟩

end
