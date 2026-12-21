module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.NumberField.Countable
public import New.Spanning.Unfolding.Moments
public import Lib.General.Groups.CharacterTheory
public import Lib.Shimura.ComplexTheta.AppellHumbertData
public import New.Spanning.Frames.FixedLines
import New.Spanning.Frames.FiniteDepth
import New.Spanning.Frames.FiniteShells
import New.Spanning.MainTerm.GlobalToLocal

/-!
# Good forms and near isometry of `e₀ P`

For admissible filling data `S` with size parameter `b = S.b`, the finite group `Ḡ = S.ResidueGL`
has one factor for each of the two level primes `p_i = S.levelPrime i`, and
`R̄₀ = S.reducedImage besselS` is the image of the Bessel subgroup in it. Given a map `P` with
amplitude blocks (`New.Filling.HasAmplitudeBlocks`, defined in `New.Spanning.Unfolding.Moments`,
which this module publicly imports) and `P_s = P* ρ(s) P`, this file bounds the trace of `r_ψ`
(`New.Filling.besselTranslate`) against a central idempotent of one factor of `Ḡ` and deduces
that `e₀ P` is almost an isometry in mean square for the projection `e₀` onto the target forms.

## Main definitions and results

* `New.Filling.sum_norm_reducedCharMean_sq_le`: bound on the squared `L²` norm of the averaged
  reduced Bessel character over `Ḡ`.
* `New.Filling.re_sum_coeff_mul_trace_besselTranslate_le`: upper bound on the trace of `r_ψ`
  against a central idempotent of one factor of `Ḡ`.
* `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le`: bound on
  the Hilbert–Schmidt norm of `(1 - e₀) P` for a tensor product `e₀` of central idempotents on
  the two factors.
* `New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`: `e₀ P` is almost an isometry
  in mean square, with the error `5 b⁻⁴`.

## Relation to the literature

See `New.Spanning.Unfolding.Moments` and `New.Spanning.SecondMoment.SpanningTheorem` for related
work.
-/

@[expose] public section

namespace New.Filling

/-! ## Good forms: the trace of `r_ψ` against a central idempotent of one factor -/

section BesselTrace

open NumberField Pi MeasureTheory Floors IntegralPlace Finset ENNReal Complex
open scoped Classical

open scoped BigOperators

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- For a finite group `G` and a central idempotent `x` of the complex group algebra
`MonoidAlgebra ℂ G` (`IsCentralProj x`), `∑ s, ‖x.coeff s‖² = (x.coeff 1).re`. -/
lemma sum_norm_sq_coeff_of_isCentralProj {G : Type*} [Group G] [Fintype G] {x : MonoidAlgebra ℂ G}
    (hx : IsCentralProj x) :
    ∑ s : G, ‖x.coeff s‖ ^ 2 = (x.coeff 1).re := by
  -- `x s⁻¹ = conj (x s)` as `|G| x` is a character; compare the coefficients of `1` in `x * x = x`.
  have h_inv (s : G) : x.coeff s⁻¹ = starRingEnd ℂ (x.coeff s) := by
    simpa using hx.isChar_card_mul_coeff.apply_inv s
  simpa [h_inv, x.coeff_mul_apply_left, Complex.sq_norm, Finsupp.sum_fintype, mul_conj] using
    congr_arg (fun y ↦ (y.coeff 1).re) hx.1

/-- Let `S` be filling data over a CM field `E`. Let `γ` be in the Bessel
subgroup and `k = translateByClassReps c c γ`, that is `h_c⁻¹ γ h_c` for the representative `h_c` of
the class `c`. If `k` lies in the stabilizer `latticeStabilizer` of the lattice and reduces to `1`
at the chosen places above the level prime `p_j`, then `k` lies in the unipotent subgroup
`besselU`. -/
lemma mem_besselU_of_reduction_eq_one {c : S.Classes} {γ : S.G E} {j : Fin 2}
    {k : S.latticeStabilizer}
    (hγ : γ ∈ (S.ratMiddle E).besselS) (hk : k.val = S.translateByClassReps c c γ)
    (hk_red : S.reduction k j = 1) :
    k.val ∈ (S.latticeMiddle (𝔸f E)).besselU := by
  -- Write `γ = u δ` with `u` unipotent and `δ` in `U(X₀)`; then `k = u' y` with `y = h_c⁻¹ δ h_c`
  -- and `u'` unipotent. It remains to see that `δ = 1`.
  obtain ⟨u, hu, δ, rfl⟩ : ∃ u ∈ besselU, ∃ g : U 1, γ = u * toBesselH 𝔰 (S.N : E) g :=
    exists_besselU_mul_toBesselH hγ
  let y : Gf E 𝔰.κ := c.out⁻¹ * stdEmbFin δ * c.out
  have hy : k * (S.inclHFin y)⁻¹ ∈ besselU := by
    simpa [y, hk, translateByClassReps, ratToFin_toBesselH, mul_assoc] using
      hu.translateByClassReps_mem_besselU c
  -- The `H`-part of an integral element of `𝖴 H` is integral.
  have hyK : S.inclHFin y ∈ S.latticeStabilizer :=
    (mem_unitaryLevel_of_besselU_mul hy (inclHFin_mem_besselH y)
      (unitaryLevel_one.ge (by simpa [latticeStabilizer] using k.prop))).1
  -- Each entry of `y` is the entry of `k` or of `1`, so `y` reduces to `1` where `k` does.
  have h_red (w : S.chosenPlaces j) : S.reduction ⟨S.inclHFin y, hyK⟩ j w = 1 := by
    ext a b
    rcases besselH_apply_eq_or hy (inclHFin_mem_besselH y) a b with h_entry | h_entry
    · rw [reduction_apply_congr k j w (by simpa using h_entry), hk_red, Pi.one_apply]
    · rw [reduction_apply_congr 1 j w h_entry, map_one, Pi.one_apply, Pi.one_apply]
  -- Freeness: a rational `δ` whose conjugate `y` is integral and reduces to `1` is `1`.
  obtain rfl := eq_one_of_reduceAt_eq_one le_rfl j _ fun w ↦
    (S.reduction_inclHFin_eq_one_iff hyK j w).mp (h_red w)
  -- Now `δ = 1`, hence `y = 1` and `k = k y⁻¹`.
  simpa [y] using hy

/-- The character `ψ_U` on the image `Ū₀` of the integral unipotent elements in the finite group
`S.ResidueGL`, extended by `0`. Its value at `s` is `S.unipotentChar k` for a unipotent `k` that
reduces to `s`; the choice does not matter (`extendedBesselChar_toPlaces_eq_reducedChar`). -/
noncomputable def reducedChar (s : S.ResidueGL) : ℂ :=
  if h : ∃ k : S.latticeStabilizer, k.val ∈ (S.latticeMiddle (𝔸f E)).besselU ∧ S.reduction k = s
    then
    S.unipotentChar h.choose
  else
    0

/-- The mean `ψ_U^♮(s)` of `ψ_U = reducedChar`, extended by `0`, over the conjugates of `s` in the
finite group `S.ResidueGL`. -/
noncomputable def reducedCharMean (s : S.ResidueGL) : ℂ := 𝔼 g : S.ResidueGL,
  S.reducedChar (g * s * g⁻¹)

/-- The mean `ψ_U^♮` of `ψ_U` over conjugates is a class function. -/
lemma reducedCharMean_conj (g s : S.ResidueGL) :
    S.reducedCharMean (g * s * g⁻¹) = S.reducedCharMean s :=
  expect_equiv (.mulRight g) (by simp) fun t _ ↦ by simp [mul_assoc]

/-- Let `S` be admissible filling data over a CM field `E` with Weil data, and let `s` in
`S.ResidueGL` be `1` above the level prime `p_j`. The trace of `r_ψ(s) = S.besselTranslate s`, the
translation of the source by `s` twisted by the Bessel character, is `D_X ψ_U(s)`. Here
`D_X = S.sourceDim` and `ψ_U = S.reducedChar` is the character of the integral unipotent group, read
on reductions and extended by `0` off its image. -/
lemma trace_besselTranslate_eq_mul_reducedChar [WeilData E] [S.IsAdmissible] {j : Fin 2}
    {s : S.ResidueGL} (hs : s j = 1) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (S.besselTranslate s) =
      S.sourceDim * S.reducedChar s := by
  rw [trace_besselTranslate, reducedChar]
  split_ifs with h
  · -- If `s` is the reduction of a unipotent `k`, the block at `s⁻¹` is `ψ_U(k)` times the block at
    -- `1`, which is the covolume times the identity.
    obtain ⟨hk_unip, hk_red⟩ := h.choose_spec
    have h_move (c : S.Classes) :=
      amplitudeSum_besselU_mul (side := .full) isStable_besselS (u := 1) (one_mem _) hk_unip c 1 c
    simp [hk_red] at h_move
    simp [h_move, amplitudeSum_besselS_one_eq_ite, S.unipotentCovolume_pos.ne', sourceDim]
  · -- Otherwise there is no term: its translate `k` by the class representatives would be unipotent
    -- with the reduction `s⁻¹`.
    have (c : S.Classes) : IsEmpty ↥(↑(S.ratMiddle E).besselS ∩ S.termsOver c s⁻¹ c) :=
      ⟨fun ⟨_, hγ, k, hk_red, hk⟩ ↦ h ⟨k⁻¹, inv_mem <|
        S.mem_besselU_of_reduction_eq_one (j := j) hγ hk (by simp [hk_red, hs]), by simp [hk_red]⟩⟩
    simp [amplitudeSum, tsum_empty]

/-- Let `S` be filling data for a unitary group `G` over the CM field `E`, with level primes `p₀`,
`p₁`, and let `Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields
at the chosen places above them. Let `M = p₀ p₁`, and let `T` be a finite conjugation-stable set of
finite places off which `M⁻¹` is integral, so that `T` contains the places above `M`. Over the
product `LocProd T` of the completions at `T`, let `K` be the group of integral points of `G` and
`K(M)` its principal congruence subgroup of level `M`. Let `F` be a filling datum (`IsFillingData`):
a large lattice datum with `3ϱ + 6` hyperbolic pairs and `k - (6ϱ + 13)` orthonormal vectors, for
the ranks `ϱ = 𝔰.ϱ` and `k = 𝔰.k` of the shape, with modulus `F.levelUnit = M` and local character
`ψ(x) = ψ_f(-x / ϖ)`, where `ϖ` generates the different. The function
`χ_M = extendedBesselChar F.levelUnit` is `ψ(σ(u) / M)` on `u K(M)` for `u` in the block
unitriangular group `𝖴 = besselU`, with `σ(u)` the sum of the entries at the simple roots, and `0`
off `𝖴 K(M)`. Then for `l` in the stabilizer of the lattice, `χ_M` at the component of `l` at `T` is
`ψ_U` at the reduction of `l`, where `ψ_U = S.reducedChar` is the character `u ↦ ψ_f(-σ(u) / (M ϖ))`
of the integral points of `𝖴`, read on their reductions in `Ḡ` and extended by `0`. -/
lemma extendedBesselChar_toPlaces_eq_reducedChar {T : Finset (FinPlace E)} [T.StarStable]
    [Fact (S.ideleM⁻¹.val ∈ integralOff T)] [hInt : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (l : S.latticeStabilizer) :
    extendedBesselChar F.levelUnit (S.toPlaces T l) = S.reducedChar (S.reduction l) := by
  rw [reducedChar]
  split_ifs with h
  · obtain ⟨hk_unip, hk_red⟩ :
        h.choose.val ∈ (S.latticeMiddle (𝔸f E)).besselU ∧ S.reduction h.choose = S.reduction l :=
      h.choose_spec
    have h_local : S.toPlaces T h.choose ∈ (S.latticeMiddle (LocProd T)).besselU :=
      hk_unip.map_mem_agreeWithOneOn _
    have h_cong : (S.toPlaces T h.choose)⁻¹ * S.toPlaces T l ∈
        unitaryLevel hInt.integers F.levelUnit (S.latticeMiddle (LocProd T)).splitGram :=
      (hF.reduction_eq_iff _ l).mp hk_red
    rw [extendedBesselChar_eq h_local h_cong,
      hF.psi_simpleRootSum_eq_unipotentChar (mem_latticeStabilizer_iff.mp h.choose.prop).1]
  · -- If `l ∈ u K(M)` at `T` with `u` unipotent, lift `u` to an integral unipotent element.
    by_contra h_ne
    obtain ⟨u, hu, hul⟩ : ∃ u ∈ (S.latticeMiddle (LocProd T)).besselU,
        u⁻¹ * S.toPlaces T l ∈ unitaryLevel hInt.integers F.levelUnit
          (S.latticeMiddle (LocProd T)).splitGram :=
      exists_besselU_of_extendedBesselChar_ne_zero h_ne
    obtain ⟨k, rfl, hk_off, hk_unip, -⟩ := S.exists_isIntegralOff_toPlaces_eq u
    have hk_int : k ∈ S.latticeStabilizer := by
      refine mem_latticeStabilizer_iff.mpr ⟨hk_off, ?_⟩
      -- `k = l (k⁻¹ l)⁻¹`, and both factors are integral at `T`.
      simpa using
        div_mem (mem_latticeStabilizer_iff.mp l.prop).2 (unitaryLevel_le_unitaryLevel_one hul)
    exact h ⟨⟨k, hk_int⟩, hk_unip hu, (hF.reduction_eq_iff ⟨k, hk_int⟩ l).mpr hul⟩

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, and let
`Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields at the chosen
places above the two level primes `p₀`, `p₁`. Let `M = p₀ p₁`, and let `T` be a finite
conjugation-stable set of finite places off which `M⁻¹` is integral, so that `T` contains the places
above `M`. Over the product `LocProd T` of the completions at `T`, let `K` be the group of integral
points of `G` and `K(M)` its principal congruence subgroup of level `M`. Let `F` be a filling datum
(`IsFillingData`): a large lattice datum with `3ϱ + 6` hyperbolic pairs and `k - (6ϱ + 13)`
orthonormal vectors, for the ranks `ϱ = 𝔰.ϱ` and `k = 𝔰.k` of the shape, with modulus
`F.levelUnit = M` and local character `ψ(x) = ψ_f(-x / ϖ)`, where `ϖ` generates the different. The
function `χ_M = extendedBesselChar F.levelUnit` is `ψ(σ(u) / M)` on `u K(M)` for `u` in the block
unitriangular group `𝖴 = besselU`, with `σ(u)` the sum of the entries at the simple roots, and `0`
off `𝖴 K(M)`. Then for `l` in the stabilizer of the lattice, `∫_K χ_M(y l y⁻¹) dy` for the measure
`dy = F.groupMeasure` is `vol(K)` times the value at the reduction of `l` of `S.reducedCharMean`,
the mean of `ψ_U` over conjugates. Here `ψ_U = S.reducedChar` is the character
`u ↦ ψ_f(-σ(u) / (M ϖ))` of the integral points of `𝖴`, read on their reductions in `Ḡ` and extended
by `0`. -/
lemma integral_extendedBesselChar_conj_eq [ok : S.IsAdmissible] {T : Finset (FinPlace E)}
    [T.StarStable] [Fact (S.ideleM⁻¹.val ∈ integralOff T)] [hInt : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (l : S.latticeStabilizer) :
    ∫ y : (S.latticeMiddle (LocProd T)).G
        in unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram,
        extendedBesselChar F.levelUnit (y * S.toPlaces T l * y⁻¹) ∂F.groupMeasure =
      F.groupMeasure.real (unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram) •
        S.reducedCharMean (S.reduction l) := by
  -- Translate `y` by a lift `σ s` of each `s` in `S.ResidueGL` and sum; the integrand becomes
  -- constant.
  set K : Subgroup (U (S.latticeMiddle (LocProd T)).splitGram) :=
    unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram
  let φ (y : (S.latticeMiddle (LocProd T)).G) : ℂ :=
    extendedBesselChar F.levelUnit (y * S.toPlaces T l * y⁻¹)
  choose σ hσ using ok.reduction_surjective
  have h_translate (g : S.ResidueGL) :
      ∫ y in K, φ (S.toPlaces T (σ g) * y) ∂F.groupMeasure = ∫ y in K, φ y ∂F.groupMeasure := by
    have h_mem : S.toPlaces T (σ g) ∈ K := (mem_latticeStabilizer_iff.mp (σ g).prop).2
    rw [← (measurePreserving_mul_left F.groupMeasure _).setIntegral_image_emb
      (measurableEmbedding_mulLeft _)]
    simp [Set.preimage, mul_mem_cancel_left, h_mem]
  have h_const (y : (S.latticeMiddle (LocProd T)).G) (hy : y ∈ K) :
      ∑ g : S.ResidueGL, φ (S.toPlaces T (σ g) * y) =
        Fintype.card S.ResidueGL * S.reducedCharMean (S.reduction l) := by
    obtain ⟨k, rfl, hk_off, -⟩ := S.exists_isIntegralOff_toPlaces_eq y
    lift k to S.latticeStabilizer using mem_latticeStabilizer_iff.2 ⟨hk_off, hy⟩
    rw [← S.reducedCharMean_conj (S.reduction k), reducedCharMean, Fintype.card_mul_expect]
    refine sum_congr rfl fun g _ ↦ ?_
    -- The integrand is `extendedBesselChar F.levelUnit` at the integral element
    -- `(σ g k) l (σ g k)⁻¹`.
    simpa [φ, hσ, mul_assoc] using
      S.extendedBesselChar_toPlaces_eq_reducedChar hF (σ g * k * l * (σ g * k)⁻¹)
  refine mul_left_cancel₀ (a := (Fintype.card S.ResidueGL : ℂ)) (by simp) ?_
  calc Fintype.card S.ResidueGL * ∫ y in K, φ y ∂F.groupMeasure
      = ∑ g : S.ResidueGL, ∫ y in K, φ (S.toPlaces T (σ g) * y) ∂F.groupMeasure := by
        simp only [h_translate, sum_const, card_univ, nsmul_eq_mul]
    _ = ∫ y in K, ∑ g : S.ResidueGL, φ (S.toPlaces T (σ g) * y) ∂F.groupMeasure :=
        (integral_finsetSum _ fun g _ ↦
          ContinuousOn.integrableOn_compact unitaryLevel_open_compact.2
            (continuous_extendedBesselChar.comp (((continuous_const.mul continuous_id).mul
              continuous_const).mul (continuous_const.mul continuous_id).inv)).continuousOn).symm
    _ = Fintype.card S.ResidueGL * F.groupMeasure.real K • S.reducedCharMean (S.reduction l) := by
        rw [setIntegral_congr_fun measurableSet_unitaryLevel h_const, setIntegral_const,
          mul_smul_comm]

/-- The `ℝ≥0∞` lintegral bound underlying `sum_sq_norm_integral_extendedBesselChar_conjugate_le`:
integrating `|a|²` over the disjoint cosets `σ(s) K(M)` and bounding by `F.massIntegral K` gives
`(∑ ‖a (σ s)‖ₑ ^ 2) * μ(K(M)) ≤ 2 * μ(K) ^ 2 * μ(K(M))`. -/
private lemma sum_enorm_sq_integral_extendedBesselChar_mul_le {T : Finset (FinPlace E)}
    [T.StarStable] [Fact (S.ideleM⁻¹.val ∈ integralOff T)] (hT : T ⊆ S.chosenPlacesAndConj)
    [hInt : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) {ι : Type*} [Fintype ι] {σ : ι → S.latticeStabilizer}
    (hσ : Function.Injective fun s : ι ↦ S.reduction (σ s)) :
    (∑ s : ι,
        ‖∫ y : (S.latticeMiddle (LocProd T)).G
            in unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram,
          extendedBesselChar F.levelUnit (y * S.toPlaces T (σ s) * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2) *
        F.groupMeasure F.congruenceSubgroup ≤
      2 * F.groupMeasure (unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram) ^ 2
        * F.groupMeasure F.congruenceSubgroup := by
  set K : Subgroup (U (S.latticeMiddle (LocProd T)).splitGram) :=
    unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram
  let a (z : (S.latticeMiddle (LocProd T)).G) : ℂ := ∫ y in K,
    extendedBesselChar F.levelUnit (y * z * y⁻¹) ∂F.groupMeasure
  -- `a` is constant on the cosets `C s = σ(s) K(M)`: `K` normalises `K(M)`, and `χ_M` is right
  -- invariant under `K(M)`.
  let C (s : ι) : Set (U (S.latticeMiddle (LocProd T)).splitGram) :=
    ((S.toPlaces T (σ s))⁻¹ * ·) ⁻¹' F.congruenceSubgroup
  have hC_meas (s : ι) : MeasurableSet (C s) := measurable_const_mul _ measurableSet_unitaryLevel
  have ha_const (s : ι) : ∀ z ∈ C s, a z = a (S.toPlaces T (σ s)) := fun z hz ↦
    setIntegral_congr_fun measurableSet_unitaryLevel fun y hy ↦ by
      simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left] using
        extendedBesselChar_mul_of_mem_unitaryLevel (y := y * S.toPlaces T (σ s) * y⁻¹)
          (conj_mem_unitaryLevel hy hz)
  -- The cosets are disjoint, since the `σ s` have different reductions.
  have hC_disj : Pairwise (Function.onFun Disjoint C) := by
    intro s t hst
    refine Set.disjoint_left.mpr fun z hs ht ↦ hst <| hσ <| (hF.reduction_eq_iff _ _).2 ?_
    have h := mul_mem hs.out (inv_mem ht.out)
    rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h
  -- The integral of `|a|²` over these cosets is at most `massIntegral K = ∫ |a|²`; bound this by
  -- `IsLargeLatticeData.massIntegral_le_main_add_error` with `Q = 2`, and by
  -- `2⁻¹ ^ n ≤ groupMeasure(K)`.
  have h_coset (s : ι) : ∫⁻ z in C s, ‖a z‖ₑ ^ 2 ∂F.groupMeasure =
      ‖a (S.toPlaces T (σ s))‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup := by
    rw [setLIntegral_congr_fun (hC_meas s) fun z hz ↦ by rw [ha_const s z hz]]
    rw [setLIntegral_const, measure_preimage_mul]
  have h_rank : 𝔰.n + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k := by
    obtain ⟨_, _, _⟩ := S.pow_chain
    linarith [Nat.le_self_pow (n := 4) (by norm_num) 𝔰.n]
  calc (∑ s : ι, ‖a (S.toPlaces T (σ s))‖ₑ ^ 2) * F.groupMeasure F.congruenceSubgroup
      = ∑' s : ι, ∫⁻ z in C s, ‖a z‖ₑ ^ 2 ∂F.groupMeasure := by
        simp only [h_coset, sum_mul, tsum_fintype]
    _ = ∫⁻ z in ⋃ s, C s, ‖a z‖ₑ ^ 2 ∂F.groupMeasure := (lintegral_iUnion hC_meas hC_disj _).symm
    _ ≤ F.massIntegral K := setLIntegral_le_lintegral ..
    _ ≤ F.groupMeasure K * F.groupMeasure F.congruenceSubgroup * (F.groupMeasure K + 2⁻¹ ^ 𝔰.n) :=
        hF.massIntegral_le_main_add_error ⟨_, unitaryLevel_le_unitaryLevel_one, le_rfl⟩ le_rfl
          IsLargeLatticeData.modulus_le_half h_rank
    _ ≤ 2 * F.groupMeasure K ^ 2 * F.groupMeasure F.congruenceSubgroup := by
        grw [hF.inv_two_pow_le_groupMeasure (volume_integers_diff_intUnits_le hT)]
        exact le_of_eq (by ring)

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which carries
Weil data, and let `Ḡ = S.ResidueGL` be the product of the general linear groups over the residue
fields at the chosen places above the two level primes `p₀`, `p₁`. Let `M = p₀ p₁`, and let `T` be a
finite conjugation-stable set of finite places off which `M⁻¹` is integral, so that `T` contains the
places above `M`. Over the product `LocProd T` of the completions at `T`, let `K` be the group of
integral points of `G` and `K(M)` its principal congruence subgroup of level `M`. Let `F` be a
filling datum (`IsFillingData`): a large lattice datum with `3ϱ + 6` hyperbolic pairs and
`k - (6ϱ + 13)` orthonormal vectors, for the ranks `ϱ = 𝔰.ϱ` and `k = 𝔰.k` of the shape, with
modulus `F.levelUnit = M` and local character `ψ(x) = ψ_f(-x / ϖ)`, where `ϖ` generates the
different. The function `χ_M = extendedBesselChar F.levelUnit` is `ψ(τ(u) / M)` on `u K(M)` for `u`
in the block unitriangular group `𝖴 = besselU`, with `τ(u)` the sum of the entries at the simple
roots, and `0` off `𝖴 K(M)`. Suppose that `T` consists of chosen places and their conjugates, and
put `a z = ∫_K χ_M(y z y⁻¹) dy` for the measure `dy = F.groupMeasure`. For a finite family `σ` in
the stabilizer of the lattice whose members have different reductions in `Ḡ` we have
`∑ |a (σ s)|² ≤ 2 vol(K)²`, where `a` is evaluated at the component of `σ s` at `T`. -/
lemma sum_sq_norm_integral_extendedBesselChar_conjugate_le {T : Finset (FinPlace E)} [T.StarStable]
    [Fact (S.ideleM⁻¹.val ∈ integralOff T)] (hT : T ⊆ S.chosenPlacesAndConj)
    [hInt : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) {ι : Type*} [Fintype ι] {σ : ι → S.latticeStabilizer}
    (hσ : Function.Injective fun s : ι ↦ S.reduction (σ s)) :
    ∑ s : ι,
        ‖∫ y : (S.latticeMiddle (LocProd T)).G
            in unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram,
          extendedBesselChar F.levelUnit (y * S.toPlaces T (σ s) * y⁻¹) ∂F.groupMeasure‖ ^ 2 ≤
      2 * F.groupMeasure.real
        (unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram) ^ 2 := by
  -- Pass to real numbers and cancel `groupMeasure(K(M)) > 0`.
  have h_pos : 0 < F.groupMeasure.real F.congruenceSubgroup :=
    toReal_pos ((unitaryLevel_open_compact.1 (g := F.levelUnit)).measure_ne_zero _ (by simp))
      (hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one)
  refine le_of_mul_le_mul_right ?_ h_pos
  simpa [toReal_sum, Measure.real] using
    toReal_mono (by simp [mul_eq_top, hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one])
      (S.sum_enorm_sq_integral_extendedBesselChar_mul_le hT hF hσ)

/-- Let `S` be filling data over the CM field `E`, with level primes `p₀`, `p₁` and, for each `p_i`,
a chosen set `S.chosenPlaces i` of places of norm `p_i`, such that the chosen places and their
conjugates have product `M = p₀ p₁`. If a finite set `T` of finite places contains all of these,
then the inverse of the finite idele `S.ideleM` of `M` is integral off `T`. -/
lemma inv_ideleM_mem_integralOff {T : Finset (FinPlace E)}
    (hT_mem : ∀ (i : Fin 2) (w : S.chosenPlaces i), w.val ∈ T ∧ star w.val ∈ T) :
    S.ideleM⁻¹.val ∈ integralOff T := by
  -- `M` divides the idempotent of the places off `T`, as it vanishes at the places of `T`.
  let r : Ô E := ⟨idem (↑T : Set (FinPlace E))ᶜ, idem_mem_Ô _⟩
  have h_vanish (i : Fin 2) (w : S.chosenPlaces i) :
      reduceAt w.val r = 0 ∧ reduceAt w.val (star r) = 0 := by
    grind [reduceAt_idem, star_idem, coe_star_Ô]
  have h_idem : S.ideleM⁻¹ • idem Tᶜ ∈ Ô E := by
    refine (S.inv_ideleM_smul_mem_iff r).2 ?_
    rintro ⟨⟨i, w⟩, _ | _⟩
    · rw [reduceAboveM_false, (h_vanish i w).1]
    · rw [reduceAboveM_true, RingHom.comp_apply, starRingEnd_apply, (h_vanish i w).2]
  exact (mem_integralOff T).2 (idem_mul_mem_Ô.1 (by rwa [mul_comm]))

/-- **The induced character.** Let `S` be admissible filling data for a unitary group `G` over the
CM field `E`, which carries Weil data, and let `Ḡ = S.ResidueGL` be the product of the general
linear groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`.
Let `ψ_U = S.reducedChar` be the additive character (`unipotentChar`) of the integral block
unitriangular elements of `G`, read on their reductions in `Ḡ` and extended by `0`, and let
`ψ_U^♮(s) = S.reducedCharMean s` be its mean over the conjugates of `s`. Then `∑ |ψ_U^♮(s)|² ≤ 2`,
the sum being over all `s` in `Ḡ`. -/
theorem sum_norm_reducedCharMean_sq_le [WeilData E] [ok : S.IsAdmissible] :
    ∑ s : S.ResidueGL, ‖S.reducedCharMean s‖ ^ 2 ≤ 2 := by
  -- Work at the set `T` of the chosen places and their conjugates, with a lift `σ s` of each `s`.
  choose σ hσ using ok.reduction_surjective
  let T : Finset (FinPlace E) := S.chosenPlacesAndConj
  have : T.StarStable := by
    refine ⟨fun w hw ↦ ?_⟩
    obtain ⟨i, s, hs, rfl | rfl⟩ := mem_chosenPlacesAndConj.1 hw
    · exact mem_chosenPlacesAndConj.2 ⟨i, w, hs, .inr rfl⟩
    · exact mem_chosenPlacesAndConj.2 ⟨i, s, hs, .inl (star_star s)⟩
  have hT_mem (i : Fin 2) (w : S.chosenPlaces i) : w.val ∈ T ∧ star w.val ∈ T :=
    ⟨mem_chosenPlacesAndConj.2 ⟨i, w, w.prop, .inl rfl⟩,
      mem_chosenPlacesAndConj.2 ⟨i, w, w.prop, .inr rfl⟩⟩
  have : Fact (S.ideleM⁻¹.val ∈ integralOff T) := ⟨S.inv_ideleM_mem_integralOff hT_mem⟩
  -- The product of the completions at `T` has a large lattice datum `F` of modulus `M`.
  obtain ⟨hInt, F, hF⟩ := S.exists_isFillingData T
  set K : Subgroup (U (S.latticeMiddle (LocProd T)).splitGram) :=
    unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram
  have hK_pos : 0 < F.groupMeasure.real K :=
    toReal_pos ((unitaryLevel_open_compact.1 (g := 1)).measure_ne_zero _ (by simp))
      (hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one)
  -- The integrals in `sum_sq_norm_integral_extendedBesselChar_conjugate_le` are the measure of `K`
  -- times `ψ_U^♮(s)`.
  have h_sq : F.groupMeasure.real K ^ 2 * ∑ s, ‖S.reducedCharMean s‖ ^ 2 ≤
      F.groupMeasure.real K ^ 2 * 2 := by
    have h_inj : Function.Injective fun s : S.ResidueGL ↦ S.reduction (σ s) := fun s t hst ↦ by
      simpa [hσ] using hst
    simpa only [S.integral_extendedBesselChar_conj_eq hF, hσ,
      norm_smul_of_nonneg measureReal_nonneg, mul_pow,
      ← mul_sum, mul_comm (2 : ℝ)] using S.sum_sq_norm_integral_extendedBesselChar_conjugate_le
        (T := T) subset_rfl hF h_inj
  exact le_of_mul_le_mul_left h_sq (pow_pos hK_pos 2)

attribute [local instance low] Fintype.ofFinite in
/-- **The trace.** Let `S` be admissible filling data for a unitary group `G` over the CM field `E`,
which carries Weil data, and let `Ḡ = S.ResidueGL` be the product of the general linear groups over
the residue fields at the chosen places above the two level primes `p₀`, `p₁`. Let
`r_ψ(s) = S.besselTranslate s` be the operator on the source `ℂ^(classes × Bessel coordinates)`
whose blocks are the complex conjugates of the normalised amplitude sums of the rational elements of
the Bessel subgroup `besselS`. Let `x` be a central idempotent of the group algebra of the factor of
`Ḡ` above `p_i`, made of matrices indexed by the basis `𝔰.BesselIndex` of the hermitian space, with
`Re x(1) ≤ b⁻⁸ / 2`. Then the trace of `r_ψ(x) = ∑ x(s) r_ψ(s)` has real part at most `b⁻⁴ D_X`. -/
lemma re_sum_coeff_mul_trace_besselTranslate_le [WeilData E] [S.IsAdmissible] {i : Fin 2}
    {x : MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}
    (hx : IsCentralProj x) (hx_small : (x.coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) :
    (∑ s : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val), x.coeff s *
        LinearMap.trace ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord))
          (S.besselTranslate (mulSingle i s))).re ≤
      (S.b ^ 4)⁻¹ * S.sourceDim := by
  -- The element `mulSingle i s` is `1` above the other prime, so the trace is `D_X ψ_U(s)`.
  have h_trace (s : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val)) :
      LinearMap.trace ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord))
        (S.besselTranslate (mulSingle i s)) = S.sourceDim * S.reducedChar (mulSingle i s) :=
    S.trace_besselTranslate_eq_mul_reducedChar (j := i + 1) (by simp)
  -- As `x` is a class function, `ψ_U` may be replaced by its mean over conjugates.
  have h_mean : ∑ s, x.coeff s * S.reducedChar (mulSingle i s) =
      ∑ s, x.coeff s * S.reducedCharMean (mulSingle i s) := by
    have h_conj (g : S.ResidueGL) : ∑ s, x.coeff s * S.reducedChar (g * mulSingle i s * g⁻¹) =
        ∑ s, x.coeff s * S.reducedChar (mulSingle i s) := by
      refine Fintype.sum_equiv (MulAut.conj (g i)) _ _ fun s ↦ ?_
      have h_single : g * mulSingle i s * g⁻¹ = mulSingle i (g i * s * (g i)⁻¹) :=
        Function.eq_update_iff.2 (by simp +contextual)
      rw [h_single, EquivLike.coe_coe, MulAut.conj_apply, hx.2]
    simp only [reducedCharMean, mul_expect, ← expect_sum_comm, h_conj, Fintype.expect_const]
  have h_sq : ∑ s, ‖S.reducedCharMean (mulSingle i s)‖ ^ 2 ≤ 2 := by
    refine .trans ?_ S.sum_norm_reducedCharMean_sq_le
    rw [← sum_image (f := fun s ↦ ‖S.reducedCharMean s‖ ^ 2) (mulSingle_injective i).injOn]
    exact sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  -- Cauchy–Schwarz, with `∑ |x s|² = Re x(1) ≤ b⁻⁸ / 2` and `∑ |ψ_U^♮|² ≤ 2`.
  have h_bound : ‖∑ s, x.coeff s * S.reducedCharMean (mulSingle i s)‖ ≤ (S.b ^ 4)⁻¹ := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc ‖∑ s, x.coeff s * S.reducedCharMean (mulSingle i s)‖ ^ 2
        ≤ (∑ s, ‖x.coeff s‖ * ‖S.reducedCharMean (mulSingle i s)‖) ^ 2 := by
          grw [norm_sum_le, norm_mul_le]
      _ ≤ (S.b ^ 8)⁻¹ / 2 * 2 := by
          grw [sum_mul_sq_le_sq_mul_sq, sum_norm_sq_coeff_of_isCentralProj hx, hx_small, h_sq]
      _ = (S.b ^ 4)⁻¹ ^ 2 := by ring
  calc (∑ s, x.coeff s * LinearMap.trace ℂ _ (S.besselTranslate (mulSingle i s))).re
      = (S.sourceDim * ∑ s, x.coeff s * S.reducedCharMean (mulSingle i s)).re := by
        simp only [← h_mean, h_trace, mul_left_comm (x.coeff _), mul_sum]
    _ ≤ S.sourceDim * ‖∑ s, x.coeff s * S.reducedCharMean (mulSingle i s)‖ := by
        grw [re_le_norm, norm_mul, norm_natCast]
    _ ≤ (S.b ^ 4)⁻¹ * S.sourceDim := by
        grw [h_bound, mul_comm]

end BesselTrace

/-! ## Good forms: one prime and both primes -/

section GoodForms

open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [ok : S.IsAdmissible]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ S.ResidueGL V} {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}

open scoped Classical in
/-- **One prime.** Let `S` be admissible filling data (`Filling`, `IsAdmissible`) for a unitary
group `G` over the CM field `E`, which carries Weil data (a primitive `5040`-th root of unity and a
splitting character, see `WeilData`), and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a double coset of the
definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the Bessel function `W` at
the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V` and `P` a linear map from the
source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the
conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum,
over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral
of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Let `x` be a central
idempotent (an idempotent whose coefficients form a class function; it is then self-adjoint) of the
group algebra of the factor of `Ḡ` above `p_i`, made of matrices indexed by the basis
`𝔰.BesselIndex` of the hermitian space, with `Re x(1) ≤ b⁻⁸ / 2`, where `b = S.b ≥ 1000` is the size
parameter of `S`. Then `‖x P‖² ≤ 2 b⁻⁴ D_X` in Hilbert–Schmidt norm, where `x` acts on `V` through
`ρ` and `D_X = S.sourceDim` is the dimension of the source. -/
lemma HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le [WeilData E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (v v' : V), ⟪ρ s v, ρ s v'⟫_ℂ = ⟪v, v'⟫_ℂ) (i : Fin 2)
    {x : MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}
    (hx : IsCentralProj x) (hx_small : (x.coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) :
    hilbertSchmidtNorm
        (Representation.asAlgebraHom (ρ.comp (MonoidHom.mulSingle
          (fun j : Fin 2 ↦ ∀ w : S.chosenPlaces j, GL 𝔰.BesselIndex (ResField w.val)) i)) x ∘ₗ
          P) ^ 2 ≤
      2 * (S.b ^ 4)⁻¹ * S.sourceDim := by
  have hb : 1000 ≤ S.b := S.thousand_le_b
  set e : End ℂ V := Representation.asAlgebraHom (ρ.comp (.mulSingle _ i)) x with he_def
  have he : e.IsSymmetricProjection :=
    hx.isSymmetricProjection (ρ := ρ.comp (.mulSingle _ i)) fun _ ↦ hρ _
  set P' : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) := ∑ t, x.coeff t •
    (P.adjoint ∘ₗ ρ (Pi.mulSingle i t) ∘ₗ P - S.besselTranslate (Pi.mulSingle i t)) with hP'
  -- `‖x P‖² = tr (P* x P) = tr r_ψ(x) + tr P'_x`, with `r_ψ(x) = ∑ x(t) r_ψ(t)`, `P'_x = P'`.
  have h_trace : hilbertSchmidtNorm (e ∘ₗ P) ^ 2 =
      (∑ t, x.coeff t * LinearMap.trace ℂ _ (S.besselTranslate (Pi.mulSingle i t))).re +
        (LinearMap.trace ℂ _ P').re := by
    have h_proj : (e ∘ₗ P).adjoint ∘ₗ e ∘ₗ P = P.adjoint ∘ₗ e ∘ₗ P := by
      rw [LinearMap.adjoint_comp, he.isSymmetric.adjoint_eq, LinearMap.comp_assoc,
        ← LinearMap.comp_assoc P e e, ← End.mul_eq_comp, he.isIdempotentElem.eq]
    have h_sum : P.adjoint ∘ₗ e ∘ₗ P =
        ∑ t, x.coeff t • (P.adjoint ∘ₗ ρ (Pi.mulSingle i t) ∘ₗ P) := by
      ext1 v
      simp [he_def, Representation.asAlgebraHom_eq_sum]
    rw [← ofReal_re (_ ^ 2), hilbertSchmidtNorm_sq_eq_trace, h_proj, h_sum, ← add_re, hP']
    simp [mul_sub]
  have h_bessel :
      (∑ t, x.coeff t * LinearMap.trace ℂ _ (S.besselTranslate (Pi.mulSingle i t))).re ≤
        (S.b ^ 4)⁻¹ * S.sourceDim :=
    S.re_sum_coeff_mul_trace_besselTranslate_le hx hx_small
  -- `|tr P'_x| ≤ ‖1‖ ‖P'_x‖`
  have h_rest : (LinearMap.trace ℂ _ P').re ≤ (S.b ^ 4)⁻¹ * S.sourceDim := by
    have h_inner : LinearMap.trace ℂ _ P' = ⟪hilbertSchmidtVector 1,
      hilbertSchmidtVector P'⟫_ℂ := by
      rw [inner_hilbertSchmidtVector, End.one_eq_id, LinearMap.adjoint_id, LinearMap.id_comp]
    rw [h_inner]
    refine (re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
    calc
      _ = S.sourceDim * hilbertSchmidtNorm P' ^ 2 := by
        rw [mul_pow, norm_hilbertSchmidtVector, norm_hilbertSchmidtVector,
          hilbertSchmidtNorm_one_sq_eq_sourceDim]
      _ ≤ S.sourceDim * (S.sourceDim / S.b ^ 12) := by
        grw [hP.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le hρ i hx]
      _ ≤ S.sourceDim * (S.sourceDim / S.b ^ 8) := by gcongr <;> linarith
      _ = ((S.b ^ 4)⁻¹ * S.sourceDim) ^ 2 := by ring
  linarith

variable {g : ∀ i : Fin 2,
  MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}

omit ok [FiniteDimensional ℂ V] in
/-- The source has dimension `D_X = S.sourceDim`. -/
lemma finrank_source_eq_sourceDim :
    (finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) : ℝ) = S.sourceDim := by
  simp [sourceDim]

/-- **Both primes.** Let `S` be admissible filling data (`Filling`, `IsAdmissible`) for a unitary
group `G` over the CM field `E`, which carries Weil data (a primitive `5040`-th root of unity and a
splitting character, see `WeilData`), and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a double coset of the
definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the Bessel function `W` at
the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V` and `P` a linear map from the
source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the
conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum,
over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral
of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Let `g_i` be a central
idempotent (an idempotent whose coefficients form a class function; it is then self-adjoint) of the
group algebra of the factor of `Ḡ` above `p_i`, such that the coefficient of `1 - g_i` at `1` has
real part at most `b⁻⁸ / 2`, where `b = S.b ≥ 1000` is the size parameter of `S`. Let
`e₀ = piTensorElem g` be the tensor product `g₀ ⊗ g₁` in `ℂ[Ḡ]`, acting on `V` through `ρ`. Then
`‖(1 - e₀) P‖² ≤ 4 b⁻⁴ D_X` in Hilbert–Schmidt norm, where `D_X = S.sourceDim` is the dimension of
the source. -/
theorem HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le [WeilData E]
    (hP : S.HasAmplitudeBlocks ρ P) (hρ : ∀ (s : S.ResidueGL) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,
      y⟫_ℂ)
    (hg : ∀ i : Fin 2, IsCentralProj (g i))
    (hg_small : ∀ i : Fin 2, ((1 - g i).coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) :
    hilbertSchmidtNorm ((1 - ρ.asAlgebraHom (piTensorElem g)) ∘ₗ P) ^ 2 ≤
      4 * (S.b ^ 4)⁻¹ * S.sourceDim := by
  let e (i : Fin 2) : End ℂ V := Representation.asAlgebraHom (ρ.comp (.mulSingle _ i)) (g i)
  have h_factor : ρ.asAlgebraHom (piTensorElem g) = e 0 * e 1 := by
    have h_split : g = Pi.mulSingle 0 (g 0) * Pi.mulSingle 1 (g 1) := by
      ext i : 1
      fin_cases i <;> simp
    rw [h_split, map_mul, map_mul, asAlgebraHom_piTensorElem_mulSingle,
      asAlgebraHom_piTensorElem_mulSingle]
  have h_proj : (e 0).IsSymmetricProjection :=
    (hg 0).isSymmetricProjection (ρ := ρ.comp (.mulSingle _ 0)) fun _ ↦ hρ _
  have h_prime (i : Fin 2) : hilbertSchmidtNorm ((1 - e i) ∘ₗ P) ^ 2 ≤ 2 * (S.b ^ 4)⁻¹ *
    S.sourceDim := by
    simpa [e] using hP.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le hρ i (hg i).one_sub (hg_small i)
  rw [h_factor]
  calc hilbertSchmidtNorm ((1 - e 0 * e 1) ∘ₗ P) ^ 2
      ≤ hilbertSchmidtNorm ((1 - e 0) ∘ₗ P) ^ 2 + hilbertSchmidtNorm ((1 - e 1) ∘ₗ P) ^ 2 :=
        hilbertSchmidtNorm_one_sub_mul_comp_sq_le h_proj (e 1) P
    _ ≤ 4 * (S.b ^ 4)⁻¹ * S.sourceDim := by linarith [h_prime 0, h_prime 1]

/-- **Good forms.** Let `S` be admissible filling data (`Filling`, `IsAdmissible`) for a unitary
group `G` over the CM field `E`, which carries Weil data (a primitive `5040`-th root of unity and a
splitting character, see `WeilData`), and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a double coset of the
definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the Bessel function `W` at
the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V` and `P` a linear map from the
source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the
conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum,
over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral
of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Let `g_i` be a central
idempotent (an idempotent whose coefficients form a class function; it is then self-adjoint) of the
group algebra of the factor of `Ḡ` above `p_i`, such that the coefficient of `1 - g_i` at `1` has
real part at most `b⁻⁸ / 2`, where `b = S.b ≥ 1000` is the size parameter of `S`. Let
`e₀ = piTensorElem g` be the tensor product `g₀ ⊗ g₁` in `ℂ[Ḡ]`, acting on `V` through `ρ`. Then
`e₀ P` is almost an isometry from below in mean square (`IsNearIsometry`) with error `5 b⁻⁴`:
`‖e₀ P pr_U‖² ≥ dim U - 5 b⁻⁴ D_X` in Hilbert–Schmidt norm for every subspace `U` of the source,
where `pr_U` is the orthogonal projection onto `U` and `D_X` is the dimension of the source. -/
theorem HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp [WeilData E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hg : ∀ i : Fin 2, IsCentralProj (g i))
    (hg_small : ∀ i : Fin 2, ((1 - g i).coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) :
    IsNearIsometry (ρ.asAlgebraHom (piTensorElem g) ∘ₗ P) (5 * (S.b ^ 4)⁻¹) := by
  have hb : 1000 ≤ S.b := S.thousand_le_b
  -- `P` itself is almost an isometry, as `‖P* P - 1‖² ≤ b⁻¹² D_X`.
  have h_isom : IsNearIsometry P (S.b ^ 4)⁻¹ := by
    refine isNearIsometry_of_hilbertSchmidtNorm_le (by positivity)
      (hP.hilbertSchmidtNorm_sub_one_sq_le.trans ?_)
    rw [finrank_source_eq_sourceDim, inv_pow, ← pow_mul, ← div_eq_inv_mul]
    gcongr <;> linarith
  have h_bad : hilbertSchmidtNorm ((1 - ρ.asAlgebraHom (piTensorElem g)) ∘ₗ P) ^ 2 ≤
      4 * (S.b ^ 4)⁻¹ * finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) := by
    simpa only [finrank_source_eq_sourceDim] using
      hP.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le hρ hg hg_small
  have h_proj : (ρ.asAlgebraHom (piTensorElem g)).IsSymmetricProjection :=
    (IsCentralProj.piTensorElem hg).isSymmetricProjection hρ
  exact (h_isom.proj_comp h_proj h_bad).mono (le_of_eq (by ring))

end GoodForms

end New.Filling
