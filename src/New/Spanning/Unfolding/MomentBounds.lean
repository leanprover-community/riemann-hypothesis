module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.LinearAlgebra.Matrix.Module
import TauCeti.NumberTheory.SecondMoment.LeadingMinor
import TauCeti.RepresentationTheory.Automorphic.Bessel.MomentConcentration
public import New.Spanning.RemainingTerms.Size
public import New.Spanning.Unfolding.Climbing
import Lib.General.LinearAlgebra.BlockEmbeddings
import New.Spanning.MainTerm.EnergyEstimate
import New.Spanning.RemainingTerms.Sum
import New.Spanning.SecondMoment.PositiveType
import New.Spanning.Unfolding.SquareExpansion

/-!
# The second moment over the whole group

This file proves the bound on the sum of the second moments of the operators `P_s = P* s P` over the
whole group, stated in terms of their blocks. It bounds the contribution of the cosets of `R̄₀` and
that of the elements that are not open.

The blocks of `P_s` are the complex conjugates of the sums `amplitudeSum` over all terms, divided by
`unipotentCovolume`, so `‖P_s‖²` (Hilbert–Schmidt norm) is the `secondMoment` of these sums at `s`.
In the same way the terms in the Bessel subgroup `R₀ = besselS` give `r_ψ(s)`, and those off it give
`P_s - r_ψ(s)`. The operator `r_ψ(s)` is `New.Filling.besselTranslate`; the passage from operators
to blocks is `New.Filling.HasAmplitudeBlocks`.

We write `R̄₀` for `reducedImage besselS`, `D_X` for `sourceDim`, `𝒟_id` for `identitySecondMoment`,
`𝒟_main` for `mainSecondMoment`, `b` for the parameter `S.b` of the filling, `p_i` for
`levelPrime i`, `M = p₀ p₁` for the level, `f` for the number of infinite places, `k = |κ|`,
`n = ϱ + 1` for the length of the frame, `e₁` for its vector of index `0` and `δ_l` for the leading
minors of `frameGram`. In `InScalarCoset ζ s` the scalar `ζ` is an integral adele, acting through
its residues.

## Main definitions and results

* `New.Filling.sum_secondMoment_le`: `∑ ‖P_s‖² ≤ (1 + 9 b⁻⁴) 𝒟_main`, if `s ↦ ‖P_s‖²` has positive
  type and `‖P_1‖² ≤ 2 D_X`.
* `New.Filling.secondMoment_univ_eq_secondMoment_compl_besselS`: if `Ω` is disjoint from the
  reduction `R̄₀` of the Bessel subgroup, then the terms in the Bessel subgroup give `0` over `Ω`,
  so all terms and the terms off the Bessel subgroup have the same second moment over `Ω`.

Notions from other files:
* `termsOver c s c'`: the rational `γ` such that `h_c⁻¹ γ h_c'` (`translateByClassReps`) is integral
  with reduction `s`; such a `γ` lies over the block `(c, s, c')`.
* `amplitudeSum side T c s c'`: the sum of the amplitudes of the elements of `T` over that block.
* `secondMoment A Ω`: the sum of `‖A c s c'‖² / unipotentCovolume²` over all classes `c`, `c'` and
  `s ∈ Ω`.
* `reducedImage A`: the image in the finite group `ResidueGL` of the integral elements of `A`.
-/

@[expose] public section

namespace New

open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

namespace Filling

/-! ### The second moment over the whole group -/

/-- The second moment of a family of blocks at one element `σ`: `unipotentCovolume⁻²` times the sum
of the squared norms of the blocks over `σ`. -/
lemma secondMoment_singleton {V : Type} [NormedAddCommGroup V]
    (A : S.Classes → S.ResidueGL → S.Classes → V) (σ : S.ResidueGL) :
    secondMoment A {σ} = ∑ c : S.Classes, ∑ c' : S.Classes,
      ‖A c σ c'‖ ^ 2 / S.unipotentCovolume ^ 2 :=
  sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦
    sum_eq_single_of_mem σ (by simp) (by simp +contextual)

/-- The second moment of a family of blocks over a set `Ω` is the sum of its second moments at the
elements of `Ω`. -/
lemma secondMoment_eq_sum_secondMoment_singleton {V : Type} [NormedAddCommGroup V]
    (A : S.Classes → S.ResidueGL → S.Classes → V) (Ω : Set S.ResidueGL) [DecidablePred (· ∈ Ω)] :
    secondMoment A Ω = ∑ s : S.ResidueGL with s ∈ Ω, secondMoment A {s} := by
  simp only [secondMoment_singleton]
  rw [secondMoment, sum_comm_cycle]
  congr!

/-- If `Ω` is disjoint from the reduction `R̄₀` of the Bessel subgroup, then the terms in the Bessel
subgroup give `0` over `Ω`, so all terms and the terms off the Bessel subgroup have the same second
moment over `Ω`. -/
lemma secondMoment_univ_eq_secondMoment_compl_besselS [HasEnoughRootsOfUnity E 5040]
    [S.IsAdmissible] {Ω : Set S.ResidueGL} (hΩ : ∀ s ∈ Ω, s ∉ S.reducedImage besselS) :
    secondMoment (S.amplitudeSum .full Set.univ) Ω =
      secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω := by
  classical
  rw [amplitudeSum_eq_inter_compl_add_inter Set.univ (S.ratMiddle E).besselS, Set.univ_inter,
    Set.univ_inter]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦ sum_congr rfl fun s hs ↦ ?_
  simp only [Pi.add_apply, amplitudeSum_besselS_eq_zero (hΩ s (mem_filter.1 hs).2), add_zero]

open scoped Classical in
/-- At most `M ^ f #R̄₀` elements lie in a coset of the reduction `R̄₀` of the Bessel subgroup by an
integral scalar (`InScalarCoset`), as only the residues of the scalar at the chosen places
matter. -/
lemma card_inScalarCoset_le : #{s : S.ResidueGL | ∃ ζ : Ô E, S.InScalarCoset ζ s} ≤
    S.M ^ Core.numInfPlaces E * Nat.card (S.reducedImage besselS) := by
  -- An element `s = ζ t` is determined by the residues of `ζ` and by `t`.
  let Matrices :=
    ∀ (i : Fin 2) (w : S.chosenPlaces i), Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField w.val)
  let eval (p : (∀ (i : Fin 2) (w : S.chosenPlaces i), ResField w.val) ×
      S.reducedImage besselS) : Matrices :=
    fun i w ↦ p.1 i w • (p.2.val i w).val
  let entry (s : {s : S.ResidueGL // ∃ ζ : Ô E, S.InScalarCoset ζ s}) : Matrices :=
    fun i w ↦ (s.val i w).val
  have h_inj : entry.Injective := fun _ _ h ↦
    Subtype.ext (funext₂ fun i w ↦ Units.ext (congrFun₂ h i w))
  have h_le : Set.range entry ⊆ Set.range eval := by
    refine Set.range_subset_iff.2 fun s ↦ ?_
    obtain ⟨ζ, t, ht, h⟩ := s.property
    exact ⟨(fun _ w ↦ New.reduceAt w.val ζ, ⟨t, ht⟩), funext₂ fun i w ↦ (h i w).symm⟩
  rw [← Fintype.card_subtype, card_eq_nat_card, ← Nat.card_range_of_injective h_inj]
  refine ((Nat.card_mono (Set.finite_range _) h_le).trans (Finite.card_range_le eval)).trans_eq ?_
  simp only [Nat.card_prod, Nat.card_pi, card_resField_eq_levelPrime, prod_const, card_univ,
    S.card_chosenPlaces, Fin.prod_univ_two, mul_pow]

/-- Let the filling `S` be admissible (`IsAdmissible`), which includes the bound
`b^(11kf) 𝒟_id ≤ 𝒟_main`. Then `b^(5kf) 𝒟_id ≤ b^(-6ka) 𝒟_main` for any set `places` of chosen
places above the level prime `p₀` (`chosenPlaces 0`), where `a = #places`. -/
lemma pow_mul_identitySecondMoment_le_mul_mainSecondMoment [hS : S.IsAdmissible]
    (places : Finset (S.chosenPlaces 0)) :
    S.b ^ (5 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #places * S.mainSecondMoment := by
  have h_places : #places ≤ Core.numInfPlaces E :=
    places.card_le_univ.trans_eq (S.card_chosenPlaces 0)
  apply pow_mul_identitySecondMoment_le_of_add_le
  calc _ ≤ 5 * (𝔰.k * Core.numInfPlaces E) + 6 * 𝔰.k * Core.numInfPlaces E :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ h_places) _
    _ = _ := by ring

/-- For each chosen place `w` above `p₀`, let `vectors w` be a nonzero vector of the span of the
frame modulo `w`. If its Boolean is `true`, it is taken modulo the conjugate of `w` instead. Let `s`
fix all of them. So `meetNorm s`, the product of the norms of the places at which `s` meets, is at
least `levelPrime 0 ^ numInfPlaces E`. -/
lemma levelPrime_pow_le_meetNorm_of_mem_fixer
    {vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w} {s : S.ResidueGL}
    (hs : s ∈ S.fixer univ vectors) : S.levelPrime 0 ^ Core.numInfPlaces E ≤ S.meetNorm s := by
  classical
  let φ (w : S.chosenPlaces 0) : (Σ j : Fin 2, S.chosenPlaces j) × Bool := (⟨0, w⟩, (vectors w).1)
  have hφ : φ.Injective := fun w w' h ↦ by simpa [φ] using congrArg Prod.fst h
  have h_meet : ∀ p ∈ univ.image φ, S.MeetsAt s p :=
    forall_mem_image.2 fun w hw ↦ meetsAt_of_mem_vectorFixer (mem_fixer.1 hs w hw)
  refine le_trans ?_ (prod_le_meetNorm h_meet)
  rw [prod_image hφ.injOn]
  simp [φ, S.card_chosenPlaces]

open scoped Classical in
/-- For `s` in `ResidueGL`, write `‖P_s‖²` for the `secondMoment` at `s` of the amplitude sums
of all terms. If `‖P_s‖² ≤ 2 D_X` for all `s`, with `D_X = sourceDim`, then the sum
of `‖P_s‖²` over the cosets of the reduction `R̄₀` of the Bessel subgroup by integral scalars
(`InScalarCoset`) is at most `2 M ^ f 𝒟_id`. -/
lemma sum_secondMoment_inScalarCoset_le
    (h_le : ∀ s : S.ResidueGL, secondMoment (S.amplitudeSum .full Set.univ) {s} ≤ 2 * S.sourceDim) :
    ∑ s : S.ResidueGL with ∃ ζ : Ô E, S.InScalarCoset ζ s,
        secondMoment (S.amplitudeSum .full Set.univ) {s} ≤
      2 * S.M ^ Core.numInfPlaces E * S.identitySecondMoment :=
  calc _ ≤ #{s : S.ResidueGL | ∃ ζ : Ô E, S.InScalarCoset ζ s} • (2 * S.sourceDim : ℝ) :=
        sum_le_card_nsmul _ _ _ fun s _ ↦ h_le s
    _ ≤ _ := by
      grw [nsmul_eq_mul, card_inScalarCoset_le, identitySecondMoment]
      exact le_of_eq (by push_cast; ring)

/-- Let the filling `S` be admissible (`IsAdmissible`). Then `8 M ^ f 𝒟_id ≤ b^(-6kf) 𝒟_main`, as
`b^(11kf) 𝒟_id ≤ 𝒟_main`, `8 M ^ f ≤ b (b²³) ^ f` and `23 f + 1 ≤ 5 k f`. -/
lemma eight_mul_M_pow_mul_identitySecondMoment_le [S.IsAdmissible] :
    8 * S.M ^ Core.numInfPlaces E * S.identitySecondMoment ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment := by
  have h_id_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_exp : 23 * Core.numInfPlaces E + 1 ≤ 5 * (𝔰.k * Core.numInfPlaces E) := by
    nlinarith only [S.thousand_mul_le_k, NeZero.one_le (n := Core.numInfPlaces E)]
  have hb : 1000 ≤ S.b := S.thousand_le_b
  calc _ ≤ S.b * (S.b ^ 23) ^ Core.numInfPlaces E * S.identitySecondMoment := by
        grw [M_le_b_pow, show (8 : ℝ) ≤ S.b by linarith]
    _ ≤ S.b ^ (5 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment := by
      grw [← pow_mul, ← pow_succ', pow_le_pow_right₀ S.one_le_b h_exp]
    _ ≤ _ := pow_mul_identitySecondMoment_le_mul_mainSecondMoment univ

/-- The bound `(b^(2f) / p₀^f)^k 𝒟_main` on sums over links is at most an eighth of
`b^(-6kf) 𝒟_main`, as `b¹⁰ ≤ p₀` (`le_levelPrime`). -/
lemma div_levelPrime_pow_mul_mainSecondMoment_le :
    (S.b ^ (2 * Core.numInfPlaces E) / (S.levelPrime 0 ^ Core.numInfPlaces E : ℕ)) ^ 𝔰.k *
        S.mainSecondMoment ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment / 8 := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_main_nonneg : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h_eight : 8 ≤ S.b ^ (2 * (𝔰.k * Core.numInfPlaces E)) := by
    grw [← S.forty_le_k_mul_numInfPlaces, ← two_le_b]
    norm_num
  calc _ ≤ (S.b ^ (2 * Core.numInfPlaces E) / (S.b ^ 10) ^ Core.numInfPlaces E) ^ 𝔰.k *
        S.mainSecondMoment := by grw [Nat.cast_pow, ← le_levelPrime]
    _ = (S.b ^ (2 * (𝔰.k * Core.numInfPlaces E)))⁻¹ *
        ((S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment) := by
      rw [card_univ, S.card_chosenPlaces, inv_pow, div_pow]
      field
    _ ≤ _ := by grw [← div_eq_inv_mul, h_eight]

/-- Suppose `Ω` avoids scalar cosets, is disjoint from `reducedImage besselS`, and satisfies
`p₀ ^ f ≤ S.meetNorm s` for every `s ∈ Ω`. Then the second moment of the full amplitude sum over `Ω`
is at most `2 * ((b ^ (2 * f) / p₀ ^ f) ^ k * 𝒟_main + b ^ (-30) * 𝒟_id)`. -/
private lemma secondMoment_non_coset_le [HasEnoughRootsOfUnity E 5040] [S.IsAdmissible]
    {Ω : Set S.ResidueGL}
    (h_avoid : S.AvoidsScalarCosets Ω)
    (h_off : ∀ s ∈ Ω, s ∉ S.reducedImage besselS)
    (h_meet : ∀ s ∈ Ω,
      (S.levelPrime 0 ^ Core.numInfPlaces E : ℕ) ≤ S.meetNorm s) :
    secondMoment (S.amplitudeSum .full Set.univ) Ω ≤
      2 * ((S.b ^ (2 * Core.numInfPlaces E) /
        (S.levelPrime 0 ^ Core.numInfPlaces E : ℕ)) ^ 𝔰.k * S.mainSecondMoment +
        (S.b ^ 15)⁻¹ ^ 2 * S.identitySecondMoment) := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_id_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_main_nonneg : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  let linkBound : ℝ := (S.b ^ (2 * Core.numInfPlaces E) /
    (S.levelPrime 0 ^ Core.numInfPlaces E : ℕ)) ^ 𝔰.k * S.mainSecondMoment
  have h_link_nonneg : 0 ≤ linkBound := by
    dsimp [linkBound]
    positivity
  calc _ = secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω :=
        secondMoment_univ_eq_secondMoment_compl_besselS h_off
    _ ≤ (√linkBound + (S.b ^ 15)⁻¹ * √S.identitySecondMoment) ^ 2 := by
      rw [← Real.sqrt_le_left (by positivity)]
      exact sqrt_secondMoment_compl_besselS_le h_avoid h_link_nonneg
        (linkSecondMoment_le_of_le_meetNorm
          (pow_ne_zero _ (S.levelPrime_prime_and_ne 0).1.ne_zero) h_meet)
    _ ≤ 2 * (linkBound + (S.b ^ 15)⁻¹ ^ 2 * S.identitySecondMoment) := by
      grw [add_sq_le, mul_pow, Real.sq_sqrt h_link_nonneg, Real.sq_sqrt h_id_nonneg]

/-- Elements of `S.fixer univ vectors` that do not lie in any integral scalar coset. -/
private def fixerOffScalarCosets (S : Filling E 𝔰)
    (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w) : Set S.ResidueGL :=
  {s | s ∈ S.fixer univ vectors ∧ ¬∃ ζ : Ô E, S.InScalarCoset ζ s}

/-- Off the integral scalar cosets, the second moment over `S.fixer univ vectors` is at most half of
`(S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment`. -/
private lemma secondMoment_fixerOffScalarCosets_le [HasEnoughRootsOfUnity E 5040] [S.IsAdmissible]
    (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w) :
    secondMoment (S.amplitudeSum .full Set.univ) (fixerOffScalarCosets S vectors) ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment / 2 := by
  -- On `fixerOffScalarCosets S vectors` the expansion of squares applies, and its sums over links
  -- give at most `linkBound ≤ b^(-8kf) 𝒟_main` because every `s` in the fixer meets at `f` places
  -- above `p₀` (and `b¹⁰ ≤ p₀`).
  have hb : 1 ≤ S.b := S.one_le_b
  have h_id_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  set target : ℝ := (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment
  have h_id_le_target : 8 * S.M ^ Core.numInfPlaces E * S.identitySecondMoment ≤ target :=
    eight_mul_M_pow_mul_identitySecondMoment_le
  let linkBound : ℝ := (S.b ^ (2 * Core.numInfPlaces E) /
    (S.levelPrime 0 ^ Core.numInfPlaces E : ℕ)) ^ 𝔰.k * S.mainSecondMoment
  have h_links : linkBound ≤ target / 8 := div_levelPrime_pow_mul_mainSecondMoment_le
  have h_id : (S.b ^ 15)⁻¹ ^ 2 * S.identitySecondMoment ≤ target / 8 := by
    have h_inv : (S.b ^ 15)⁻¹ ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hb))
    grw [h_inv, ← h_id_le_target, ← one_le_pow₀ (Nat.one_le_cast.2 (one_le_two.trans two_le_M))]
    linarith
  have h_avoid : S.AvoidsScalarCosets (fixerOffScalarCosets S vectors) :=
    fun ζ h_int _ _ s hs h ↦ hs.2 ⟨⟨ζ, h_int⟩, h⟩
  have h_off : ∀ s ∈ fixerOffScalarCosets S vectors, s ∉ S.reducedImage besselS :=
    fun s hs h ↦ hs.2 ⟨1, inScalarCoset_one h⟩
  have h_non_coset : secondMoment (S.amplitudeSum .full Set.univ) (fixerOffScalarCosets S vectors) ≤
      2 * (linkBound + (S.b ^ 15)⁻¹ ^ 2 * S.identitySecondMoment) :=
    S.secondMoment_non_coset_le h_avoid h_off
      fun s hs ↦ levelPrime_pow_le_meetNorm_of_mem_fixer hs.1
  linarith [h_non_coset, h_links, h_id]

/-- Let `E` contain a primitive `5040`-th root of unity and let the filling `S` be admissible
(`IsAdmissible`). Let `D_X = sourceDim` be the number of pairs of a class and a coordinate, and
suppose `‖P_s‖² ≤ 2 D_X` for all `s`. At each of the `f` chosen places `w` above `p₀`, `vectors w`
is a `FrameVector`: a nonzero vector in the span of the frame `e₁, …, e_ϱ, z`, taken modulo `w` or
modulo its conjugate. Then the sum over the group `fixer` of the `s` that fix all these vectors
satisfies `∑ ‖P_s‖² ≤ b^(-6kf) 𝒟_main`. -/
lemma secondMoment_fixer_univ_le [HasEnoughRootsOfUnity E 5040] [S.IsAdmissible]
    (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w)
    (h_le : ∀ s : S.ResidueGL, secondMoment (S.amplitudeSum .full Set.univ) {s} ≤ 2 * S.sourceDim) :
    secondMoment (S.amplitudeSum .full Set.univ) (S.fixer univ vectors) ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment := by
  -- The scalar cosets are small. Off them `secondMoment_fixerOffScalarCosets_le` bounds the sum
  -- by half the target.
  classical
  set target : ℝ := (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment
  have h_target_nonneg : 0 ≤ target :=
    mul_nonneg (pow_nonneg (inv_nonneg.2 (pow_nonneg b_pos.le _)) _) mainSecondMoment_nonneg
  let β (s : S.ResidueGL) : ℝ := secondMoment (S.amplitudeSum .full Set.univ) {s}
  -- The scalar cosets have at most `M ^ f #R̄₀` elements, each with `β s ≤ 2 D_X`.
  have h_cosets : ∑ s : S.ResidueGL with ∃ ζ : Ô E, S.InScalarCoset ζ s, β s ≤ target / 2 :=
    (sum_secondMoment_inScalarCoset_le h_le).trans
      (by linarith [eight_mul_M_pow_mul_identitySecondMoment_le (S := S)])
  have h_rest : ∑ s : S.ResidueGL with s ∈ fixerOffScalarCosets S vectors, β s ≤ target / 2 :=
    (secondMoment_eq_sum_secondMoment_singleton _ _).symm.trans_le
      (secondMoment_fixerOffScalarCosets_le vectors)
  calc _ = ∑ s : S.ResidueGL with s ∈ S.fixer univ vectors ∧ ∃ ζ : Ô E, S.InScalarCoset ζ s, β s +
        ∑ s : S.ResidueGL with s ∈ fixerOffScalarCosets S vectors, β s := by
        rw [secondMoment_eq_sum_secondMoment_singleton,
          ← sum_filter_add_sum_filter_not _ fun s : S.ResidueGL ↦ ∃ ζ : Ô E, S.InScalarCoset ζ s,
          filter_filter, filter_filter]
        congr!
    _ ≤ ∑ s : S.ResidueGL with ∃ ζ : Ô E, S.InScalarCoset ζ s, β s +
        ∑ s : S.ResidueGL with s ∈ fixerOffScalarCosets S vectors, β s := by
      gcongr
      · exact fun s _ _ ↦ secondMoment_nonneg
      · exact And.right
    _ ≤ target := by linarith [h_cosets, h_rest]

/-- Let the filling `S` be admissible (`IsAdmissible`) and assume Weil data on `E`. Over the open
`s` that fix the given nonzero vectors of the span of the frame at a set of `a` chosen places above
`p₀` (`fixer`) we have `∑ ‖P_s‖² ≤ (1 + 4 b⁻⁴) b^(-6ka) 𝒟_main`. The element `s` is open if at some
chosen place above `p₀` no leading minor of size less than `n = ϱ + 1` of `frameGram`, the matrix of
the products of the frame with its image under `s`, vanishes. -/
lemma secondMoment_fixer_isOpenElement_le [S.IsAdmissible] [WeilData E]
    (places : Finset (S.chosenPlaces 0))
    (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w) :
    secondMoment (S.amplitudeSum .full Set.univ)
        {s : S.ResidueGL | s ∈ S.fixer places vectors ∧ S.IsOpenElement s} ≤
      (1 + 4 / S.b ^ 4) * ((S.b ^ (6 * 𝔰.k))⁻¹ ^ #places * S.mainSecondMoment) := by
  -- No open element lies in a scalar coset, so the expansion and the main term apply.
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have hb₁ : 1 ≤ S.b := S.one_le_b
  set target : ℝ := (S.b ^ (6 * 𝔰.k))⁻¹ ^ #places * S.mainSecondMoment with h_target_def
  have h_id : S.identitySecondMoment ≤ target := (le_mul_of_one_le_left identitySecondMoment_nonneg
    (one_le_pow₀ hb₁)).trans (pow_mul_identitySecondMoment_le_mul_mainSecondMoment places)
  have h_target_nonneg : 0 ≤ target := identitySecondMoment_nonneg.trans h_id
  set Ω : Set S.ResidueGL := {s | s ∈ S.fixer places vectors ∧ S.IsOpenElement s}
  have h_avoid : S.AvoidsScalarCosets Ω :=
    fun ζ _ _ _ s hs h_coset ↦ h_coset.not_isOpenElement hs.2
  have h_off : ∀ s ∈ Ω, s ∉ S.reducedImage besselS :=
    fun s hs h ↦ (inScalarCoset_one h).not_isOpenElement hs.2
  -- With `x = b⁻⁴` we have `(1 + x)^(1/2) ≤ 1 + x / 2` and `b⁻¹⁵ ≤ x / 2`.
  have hx₀ : 0 ≤ (S.b ^ 4)⁻¹ := by positivity
  have hx : (S.b ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb₁)
  have h_small : (S.b ^ 15)⁻¹ ≤ (S.b ^ 4)⁻¹ / 2 := by
    field_simp
    linarith [le_self_pow₀ hb₁ (by norm_num : 11 ≠ 0)]
  have h_bound : √(secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω) ≤
      (1 + (S.b ^ 4)⁻¹) * √target :=
    calc _ ≤ √((1 + (S.b ^ 4)⁻¹) * target) + (S.b ^ 15)⁻¹ * √S.identitySecondMoment := by
          refine sqrt_secondMoment_compl_besselS_le h_avoid (by positivity) ?_
          rw [h_target_def, ← mul_assoc]
          exact linkSecondMoment_isOpenElement_le places vectors
      _ ≤ (1 + (S.b ^ 4)⁻¹ / 2) * √target + (S.b ^ 4)⁻¹ / 2 * √target := by
        grw [Real.sqrt_mul (by positivity), Real.sqrt_one_add_le (by linarith), h_small, h_id]
      _ = (1 + (S.b ^ 4)⁻¹) * √target := by ring
  calc _ ≤ (1 + (S.b ^ 4)⁻¹) ^ 2 * target := by
        grw [secondMoment_univ_eq_secondMoment_compl_besselS h_off, (Real.sqrt_le_iff.1 h_bound).2,
          mul_pow, Real.sq_sqrt h_target_nonneg]
    _ ≤ (1 + 4 / S.b ^ 4) * target := by
      gcongr
      rw [div_eq_mul_inv]
      nlinarith

open scoped Classical in
/-- Let the filling `S` be admissible (`IsAdmissible`), with `k = 𝔰.k` the rank of `X₀` and `S.b`
its large parameter. Let `β ≥ 0` on `ResidueGL` have positive type: `β (a⁻¹ * b) = ⟪u a, u b⟫` for
all `a`, `b`, for a map `u` into an inner product space. Let `Γ` be a subgroup of `ResidueGL` and
`w` a chosen place above `p₀`. Suppose that for every nonzero vector of the span of the frame,
modulo `w` or its conjugate, the elements of `Γ` that fix it (`vectorFixer`) carry at most a
proportion `S.b^(-6k)` of the sum of `β` over `Γ`. Then the elements of `Γ` that are not open carry
at most a proportion `S.b⁻⁴` of that sum. -/
lemma sum_not_isOpenElement_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {β : S.ResidueGL → ℝ} (h_nonneg : ∀ s : S.ResidueGL, 0 ≤ β s)
      {u : S.ResidueGL → V}
    (h_posType : ∀ a b : S.ResidueGL, ⟪u a, u b⟫_ℂ = β (a⁻¹ * b)) {Γ : Subgroup S.ResidueGL}
    {w : S.chosenPlaces 0}
    (h_stab : ∀ d : S.FrameVector w, ∑ s : Γ with s.val ∈ S.vectorFixer w d, β s.val ≤
      (∑ s : Γ, β s.val) / S.b ^ (6 * 𝔰.k)) :
    ∑ s : Γ with ¬S.IsOpenElement s.val, β s.val ≤ (S.b ^ 4)⁻¹ * ∑ s : Γ, β s.val := by
  let π : Γ →* GL 𝔰.BesselIndex (ResField w.val) := MonoidHom.mk' (fun s ↦ s.val 0 w) (by simp)
  let J := (S.latticeMiddle (ResField w.val)).splitGram
  let A : Matrix 𝔰.BesselIndex (Fin 𝔰.n) (ResField w.val) := frameImage 1
  let B := J * A
  have h_card : card (ResField w.val) = S.levelPrime 0 :=
    card_eq_nat_card.trans (card_resField_eq_levelPrime S 0 w)
  have h_gram (s : Γ) :
      Bᵀ * (π s).val * A = (S.latticeMiddle (ResField w.val)).frameGram (s.val 0 w).val := by
    change (J * inclMatrix (ResField w.val) 𝔰.besselFrame)ᵀ * (π s).val *
      inclMatrix (ResField w.val) 𝔰.besselFrame = _
    rw [mul_inclMatrix, mul_inclMatrix, transpose_submatrix, transpose_splitGram]
    rfl
  have h_col (v : Fin 𝔰.n → ResField w.val) (hv : v ≠ 0) :
      ∑ s : Γ with (π s : Matrix _ _ _) *ᵥ (A *ᵥ v) = A *ᵥ v, β s.val ≤
        (∑ s : Γ, β s.val) / S.b ^ (6 * 𝔰.k) :=
    (Finset.sum_congr (by ext s; simp only [mem_filter, mem_univ, true_and]; rfl)
      fun _ _ ↦ rfl).trans_le (h_stab ⟨false, v, hv⟩)
  have h_row (v : Fin 𝔰.n → ResField w.val) (hv : v ≠ 0) :
      ∑ s : Γ with (B *ᵥ v) ᵥ* (π s : Matrix _ _ _) = B *ᵥ v, β s.val ≤
        (∑ s : Γ, β s.val) / S.b ^ (6 * 𝔰.k) := by
    refine (Finset.sum_congr ?_ fun _ _ ↦ rfl).trans_le (h_stab ⟨true, v, hv⟩)
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_vectorFixer_true, mulVec_mulVec v]
    change (B *ᵥ v) ᵥ* (π s).val = B *ᵥ v ↔ ((π s)⁻¹.val)ᵀ *ᵥ (B *ᵥ v) = B *ᵥ v
    rw [mulVec_transpose]
    exact ⟨fun h ↦ by nth_rw 1 [← h]; rw [vecMul_vecMul, Units.mul_inv, vecMul_one],
      fun h ↦ by nth_rw 1 [← h]; rw [vecMul_vecMul, Units.inv_mul, vecMul_one]⟩
  have h_rank : 11 * (2 * 𝔰.n + card 𝔰.BesselIndex) ≤ 12 * 𝔰.k := by
    have : card 𝔰.BesselIndex = 2 * 𝔰.ϱ + 𝔰.k + 1 := by simp +arith
    linarith [S.thousand_mul_le_k]
  have h_n : 3 * (𝔰.n : ℝ) ≤ S.b ^ 6 := by
    have h_three : (3 : ℝ) ≤ S.b ^ 5 :=
      le_trans (by linarith [S.thousand_le_b]) (le_self_pow₀ S.one_le_b (by norm_num))
    calc 3 * (𝔰.n : ℝ) ≤ S.b ^ 5 * S.b := by grw [h_three, show (𝔰.n : ℝ) ≤ S.b from S.succ_le_b]
      _ = S.b ^ 6 := by ring
  rw [← div_eq_inv_mul]
  refine (sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) fun s _ _ ↦ h_nonneg s.val).trans
    (TauCeti.SecondMoment.sum_exists_det_submatrix_castLE_eq_zero_le π A B h_rank h_n
      (by rw [h_card]; exact S.le_levelPrime 0) (by rw [h_card]; exact S.levelPrime_le 0)
      (fun s ↦ h_nonneg s.val) (fun a c ↦ h_posType a.val c.val) h_col h_row)
  simp only [mem_filter, mem_univ, true_and, h_gram] at hs ⊢
  by_contra h_all
  exact hs ⟨w, fun l h0 ↦ h_all ⟨l, h0⟩⟩

section PositiveType

variable [S.IsAdmissible] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [WeilData E]
  (u : S.ResidueGL → V)

open scoped Classical in
/-- The finite set of elements of `S.ResidueGL` fixing the frame vector `d` at `w`. -/
private noncomputable abbrev vectorFixerFinset (w : S.chosenPlaces 0) (d : S.FrameVector w) :
    Finset S.ResidueGL :=
  univ.filter (· ∈ S.vectorFixer w d)

/-- The finite set of chosen places at which the partial assignment `v` specifies a frame vector. -/
private abbrev fixedPlaces (v : ∀ w : S.chosenPlaces 0, Option (S.FrameVector w)) :
    Finset (S.chosenPlaces 0) :=
  {w | (v w).isSome}

/-- Extend a partial assignment `v` of frame vectors to all chosen places by a default vector. -/
private noncomputable abbrev fixedVectors (v : ∀ w : S.chosenPlaces 0, Option (S.FrameVector w))
    (w : S.chosenPlaces 0) : S.FrameVector w :=
  (v w).getD (true, ⟨1, one_ne_zero⟩)

open scoped Classical in
omit [S.IsAdmissible] [WeilData E] in
/-- The partial intersection of `S.vectorFixerFinset` along a partial assignment `v` is the
stabilizer subgroup `S.fixer (S.fixedPlaces v) (S.fixedVectors v)`. -/
private lemma partialIntersection_vectorFixerFinset
    (v : ∀ w : S.chosenPlaces 0, Option (S.FrameVector w)) :
    univ.partialIntersection S.vectorFixerFinset v =
      univ.filter (· ∈ S.fixer (S.fixedPlaces v) (S.fixedVectors v)) := by
  ext s
  simp only [mem_partialIntersection, mem_filter, mem_univ, true_and, mem_fixer, vectorFixerFinset,
    fixedPlaces, fixedVectors]
  refine ⟨fun h w hw ↦ ?_, fun h w d hd ↦ ?_⟩
  · cases hv : v w with
    | none => simp [hv] at hw
    | some d => simpa [hv] using h w d hv
  · simpa [hd] using h w (by simp [hd])

open scoped Classical in
omit [S.IsAdmissible] [WeilData E] in
/-- For a non-negative positive-type function `β` on `S.ResidueGL`, if every frame-vector stabilizer
at `w` carries at most a `S.b ^ (-6 k)` share of `β` over a partial intersection `I`, then the
non-open elements in `I` carry at most a `S.b ^ (-4)` share. -/
private lemma sum_sdiff_isOpenElement_le_of_light {β : S.ResidueGL → ℝ}
    (h_nonneg : ∀ s : S.ResidueGL, 0 ≤ β s)
    (h_posType : ∀ a b : S.ResidueGL, ⟪u a, u b⟫_ℂ = β (a⁻¹ * b))
    (v : ∀ w : S.chosenPlaces 0, Option (S.FrameVector w)) (w : S.chosenPlaces 0)
    (hlight : ∀ d : S.FrameVector w,
      S.b ^ (6 * 𝔰.k) *
          ∑ s ∈ univ.partialIntersection S.vectorFixerFinset v ∩ S.vectorFixerFinset w d, β s ≤
        ∑ s ∈ univ.partialIntersection S.vectorFixerFinset v, β s) :
    ∑ s ∈ univ.partialIntersection S.vectorFixerFinset v \ univ.filter S.IsOpenElement, β s ≤
      (∑ s ∈ univ.partialIntersection S.vectorFixerFinset v, β s) / S.b ^ 4 := by
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have h_sub : ∑ s ∈ univ.partialIntersection S.vectorFixerFinset v, β s =
      ∑ s : S.fixer (S.fixedPlaces v) (S.fixedVectors v), β s.val := by
    rw [S.partialIntersection_vectorFixerFinset]
    exact sum_subtype _ (by simp) β
  have h_sdiff :
      ∑ s ∈ univ.partialIntersection S.vectorFixerFinset v \ univ.filter S.IsOpenElement, β s =
        ∑ s : S.fixer (S.fixedPlaces v) (S.fixedVectors v) with ¬S.IsOpenElement s.val,
          β s.val := by
    rw [S.partialIntersection_vectorFixerFinset]
    refine (Finset.sum_congr
      (s₂ := univ.filter fun s ↦
        s ∈ S.fixer (S.fixedPlaces v) (S.fixedVectors v) ∧ ¬S.IsOpenElement s)
      (by ext s; simp) fun _ _ ↦ rfl).trans ?_
    convert (sum_subgroup_filter _ (fun s ↦ ¬S.IsOpenElement s) β).symm
  have h_vf (d : S.FrameVector w) :
      ∑ s : S.fixer (S.fixedPlaces v) (S.fixedVectors v) with s.val ∈ S.vectorFixer w d, β s.val ≤
        (∑ s : S.fixer (S.fixedPlaces v) (S.fixedVectors v), β s.val) / S.b ^ (6 * 𝔰.k) := by
    rw [← h_sub, le_div_iff₀' (by positivity), sum_subgroup_filter]
    have h_eq :
        ∑ s with s ∈ S.fixer (S.fixedPlaces v) (S.fixedVectors v) ∧ s ∈ S.vectorFixer w d, β s =
          ∑ s ∈ univ.partialIntersection S.vectorFixerFinset v ∩ S.vectorFixerFinset w d, β s := by
      rw [S.partialIntersection_vectorFixerFinset]
      exact sum_congr (by ext s; simp [vectorFixerFinset]) fun _ _ ↦ rfl
    rw [h_eq]
    exact hlight d
  rw [h_sdiff, h_sub, div_eq_inv_mul]
  exact sum_not_isOpenElement_le h_nonneg h_posType h_vf

/-- Let the filling `S` over the CM field `E` be admissible (`IsAdmissible`) and assume Weil data on
`E`, which include a primitive `5040`-th root of unity. If `s ↦ ‖P_s‖²` has positive type, that is,
`‖P_(x⁻¹ y)‖² = ⟪u x, u y⟫` for vectors `u x` of an inner product space, and `‖P_1‖² ≤ 2 D_X`, then
`∑ ‖P_s‖² ≤ (1 + 9 b⁻⁴) 𝒟_main`. -/
theorem sum_secondMoment_le
    (h_posType : ∀ a b : S.ResidueGL,
      ⟪u a, u b⟫_ℂ = (secondMoment (S.amplitudeSum .full Set.univ) {a⁻¹ * b} :
      ℝ))
    (h_one : secondMoment (S.amplitudeSum .full Set.univ) {1} ≤ 2 * S.sourceDim) :
    ∑ s : S.ResidueGL, secondMoment (S.amplitudeSum .full Set.univ) {s} ≤
      (1 + 9 / S.b ^ 4) * S.mainSecondMoment := by
  classical
  have hb : 1000 ≤ S.b := S.thousand_le_b
  let β (s : S.ResidueGL) : ℝ := secondMoment (S.amplitudeSum .full Set.univ) {s}
  have h_nonneg (s : S.ResidueGL) : 0 ≤ β s := secondMoment_nonneg
  set stabFactor : ℝ := S.b ^ (6 * 𝔰.k)
  let U : Finset S.ResidueGL := univ.filter S.IsOpenElement
  refine TauCeti.Bessel.sum_secondMoment_le S.vectorFixerFinset U β
    (sum_nonneg fun s _ ↦ h_nonneg s)
    (r := stabFactor) (b := S.b) (C := S.mainSecondMoment) (by positivity)
    (by grw [← hb]; norm_num) (fun v hv ↦ ?_) (fun v _ _ ↦ ?_) (fun v w _ hlight ↦ ?_)
  · -- If every place is fixed, positive type bounds each term by its value at the identity.
    have h_univ : S.fixedPlaces v = univ :=
      eq_univ_iff_forall.2 fun w ↦ by simpa [fixedPlaces] using Option.isSome_iff_ne_none.2 (hv w)
    have h_le : ∑ s ∈ univ.partialIntersection S.vectorFixerFinset v, β s ≤
        stabFactor⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment := by
      rw [S.partialIntersection_vectorFixerFinset, h_univ,
        show ∑ s with s ∈ S.fixer univ (S.fixedVectors v), β s =
          secondMoment (S.amplitudeSum .full Set.univ) (S.fixer univ (S.fixedVectors v)) from
        (secondMoment_eq_sum_secondMoment_singleton _
          (S.fixer univ (S.fixedVectors v) : Set S.ResidueGL)).symm]
      exact secondMoment_fixer_univ_le (S.fixedVectors v) fun s ↦
        (le_apply_one_of_inner_eq (β := β) h_posType s).trans h_one
    calc stabFactor ^ #(S.fixedPlaces v) * ∑ s ∈ univ.partialIntersection S.vectorFixerFinset v, β s
        ≤ stabFactor ^ #(univ : Finset (S.chosenPlaces 0)) *
            (stabFactor⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment) := by
          rw [h_univ]; gcongr
      _ = S.mainSecondMoment := by rw [inv_pow]; field
  · -- On the open elements, use the open-cell second-moment estimate for `S.fixer`.
    have h_open : ∑ s ∈ univ.partialIntersection S.vectorFixerFinset v ∩ U, β s ≤
        (1 + 4 / S.b ^ 4) * (stabFactor⁻¹ ^ #(S.fixedPlaces v) * S.mainSecondMoment) := by
      refine le_trans (le_of_eq ?_)
        (secondMoment_fixer_isOpenElement_le (S.fixedPlaces v) (S.fixedVectors v))
      rw [S.partialIntersection_vectorFixerFinset, secondMoment_eq_sum_secondMoment_singleton]
      refine sum_congr (by ext s; simp [U]) fun _ _ ↦ rfl
    calc stabFactor ^ #(S.fixedPlaces v) *
          ∑ s ∈ univ.partialIntersection S.vectorFixerFinset v ∩ U, β s
        ≤ stabFactor ^ #(S.fixedPlaces v) *
            ((1 + 4 / S.b ^ 4) * (stabFactor⁻¹ ^ #(S.fixedPlaces v) * S.mainSecondMoment)) := by
          gcongr
      _ = (1 + 4 / S.b ^ 4) * S.mainSecondMoment := by rw [inv_pow]; field
  · -- Off the open elements, bound the complement via the smallness of stabilizers at `w`.
    exact S.sum_sdiff_isOpenElement_le_of_light u h_nonneg h_posType v w hlight

end PositiveType

end Filling

end New
