module

public import Lib.PadicHodge.Kisin.Bicommutant
public import Lib.General.NumberTheory.CoefficientRings
public import Lib.PadicHodge.TateSen
import Lib.General.Groups.ProfiniteCharacters
import Lib.PadicHodge.Kisin.KummerChartExistence
import TauCeti.Algebra.Polynomial.NewtonLift
import TauCeti.RingTheory.DiscreteValuationRing.AlgebraicRatio
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Ratio
import TauCeti.RingTheory.Localization.Away.FiltrationDescent

/-!
# Bounded poles, φ-fixed elements of B_max, and ratios of periods fixed near 1

The period ring `B = B⁺[1/μ]` (`New.Period.Bmax`, `New.Period.BPlus`) lies inside `B_dR`, and `φ`
denotes its Frobenius. This file shows that bounded poles of the `φ^n y` control the denominators
of `y` in `μ`, and that a `φ`-fixed element of `B` lying in `B_dR⁺` is in `ℚ_[p]`. Using charts
(`New.Lift.Chart`), it shows that a ratio of two periods that is fixed by an open subgroup of `G_p`
lies in `W(𝔽_q)[1/p]` for some `q`.

## Main definitions and results

* `New.Period.pow_smul_mem_range_BPlus`: if the image of `φ^n(y)` in `B_dR` lies in
  `t^(−a)B_dR⁺` for every `n ≥ 0`, then `ν^a y` lies in the image of `B⁺` for every `ν` in `A_inf`
  divisible by `μ`.
* `New.Period.Bmax.exists_padic_eq_of_frobEnd_fixed`: kernel in the fundamental exact sequence: an
  element `y` of `B` with `φ(y) = y` whose image in `B_dR` lies in `B_dR⁺` belongs to `ℚ_[p]`.
* `New.Period.exists_pow_mul_eq_wittFq_mul_of_isChartOf`, `New.Period.Bmax.exists_witt_ratio`: a
  ratio of two periods that is fixed by an open subgroup of `G_p` lies in `W(𝔽_q)[1/p]` for some
  `q`, for a given chart and in general.

Notions from other files:
* `New.Period.BdRPlus`: the ξ-adic completion of B⁺, with fraction field `New.Period.BdR`.
* `New.Period.BPlus`, `New.Period.Bmax`: B⁺ = A_max[1/p] and B = B⁺[1/μ], μ = [ε] − 1.
* `New.Lift.Chart.bicommutant`: the S-algebra S_B of the y in B⁺ whose multiplication commutes with
  every S-linear endomorphism of B⁺ that keeps the image of A_max.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity` for sources.
-/

@[expose] public section

/-! ## Bounded poles and φ-fixed elements of B in B_dR⁺ -/

namespace New.Period

open Algebra IsScalarTower IsLocalization.Away algebraMap Function

variable {p : ℕ} [ThePrime p]

/-- Let y ∈ B, a ∈ ℕ, and let ν ∈ A_inf be divisible by μ. If the image of φ^n(y) in B_dR lies
in t^(−a)B_dR^+ for every n ≥ 0, then ν^a y lies in the image of B^+.

Here φ^n(y) is the action of `(ofAdd n, 1)` in `FrobGal`, and `hodgeFil (-a)` is t^(−a)B_dR^+. -/
lemma pow_smul_mem_range_BPlus (y : Bmax) (a : ℕ) {ν : Ainf} (hν : mu ∣ ν)
    (hy : ∀ n : ℕ, ↑((⟨Multiplicative.ofAdd n, 1⟩ : FrobGal) • y) ∈ hodgeFil (-a)) :
    ∃ c : BPlus, c = ν ^ a • y := by
  -- Apply bounded-pole denominator cancellation to the Hodge filtration on `B_dR`.
  rw [← _root_.algebraMap_smul BPlus, map_pow]
  exact exists_algebraMap_eq_pow_smul_of_mem_filtration
    (F := fun k ↦ (hodgeFil k).restrictScalars BPlus) (φR := frobEnd) (φS := frobEnd)
    (μ := (mu : BPlus)) frobEnd_algebraMap (fun _ _ _ hx _ hz ↦ mul_mem_hodgeFil hx hz)
    (fun n ↦ by
      rw [BPlus.iterate_frobEnd_algebraMap, algebraMap_apply BPlus BdRPlus BdR]
      exact algebraMap_mem_hodgeFil_one_iff.mpr <| by
        simp [thetaBdR_algebraMap_BPlus, theta_iterate_frobEnd_mu])
    (fun c hc ↦ c.dvd_of_thetaBPlus_frobEnd_eq_zero mu_dvd_of_theta_frobEnd fun n ↦
      thetaBdR_algebraMap_BPlus.symm.trans (algebraMap_mem_hodgeFil_one_iff.mp (hc n)))
    (map_dvd (algebraMap Ainf BPlus) hν)
    (fun n ↦ by rw [← one_smul (Gp p) y, ← FrobGal.smul_def]; exact hy n)

/-- Kernel in the fundamental exact sequence: an element y of B with φ(y) = y whose image in
B_dR lies in B_dR^+ belongs to Q_p. -/
lemma Bmax.exists_padic_eq_of_frobEnd_fixed {y : Bmax} (hy : frobEnd y = y) {x : BdRPlus}
    (hx : (y : BdR) = x) :
    ∃ a : ℚ_[p], a = y := by
  -- All `φ^n y = y` lie in `hodgeFil 0`, so `y` comes from a `φ`-fixed `c` in `BPlus`. A multiple
  -- `p ^ m c` comes from `Amax`, so by contraction `p ^ (m + 1) c` comes from `Ainf`, where the
  -- fixed points of `φ` lie in `ℤ_[p]`.
  obtain ⟨c, rfl⟩ : ∃ c : BPlus, c = y := by
    simpa using pow_smul_mem_range_BPlus y 0 dvd_rfl fun n ↦ by
      simp [FrobGal.smul_def, iterate_fixed hy, hx]
  have hc : frobEnd c = c := by simpa [injective_BPlus_Bmax.eq_iff] using hy
  obtain ⟨m, w, hw⟩ := c.exists_p_pow_mul_eq_amax
  obtain ⟨a, ha⟩ := exists_Ainf_eq_of_contraction {p ^ m * c} 0 1
    (fun _ hv ↦ ⟨w, hw.symm.trans hv.symm⟩) (by simp [hc]) _ rfl
  have ha_fixed : frobEnd a = a := (coe_inj _ BPlus).mp (by simp [← frobEnd_algebraMap, ha, hc])
  obtain ⟨b, rfl⟩ : ∃ b : ℤ_[p], algebraMap ℤ_[p] Ainf b = a :=
    exists_algebraMap_eq_of_frobenius_eq a (by rwa [← frobEnd_eq_frobenius])
  refine ⟨b / (p * p ^ m), (coe_inj _ BdR).mp ?_⟩
  -- after clearing the denominator this is the image of `ha` in `BdR`
  simpa [field, algebraMap_apply _ ℚ_[p] BdR b, NeZero.ne, ← algebraMap_apply] using
    congrArg (algebraMap BPlus BdR) ha

end New.Period

/-!
## Regularity of the period ring B

A chart (`New.Lift.Chart`) is a map `W(𝔽_q)⟦X⟧ → A_inf` with image `S = c.S`, sending `X` to
`z = c.z`. For `j : Γ → G_p`, `c.IsChartOf j` says that every `g` in `G_p` that fixes `θ(S)`
pointwise lies in `j Γ`. `c.extendToBPlus f` extends an `S`-linear map `f` of `A_inf` to `B⁺`,
linearly over `c.bicommutant`. `New.Period.localFieldOf Γ` is the subfield of `Q̄_p` fixed by `j Γ`,
and `New.Lift.WittFq f` is `W(𝔽_{p^f})`.
-/

namespace New

open Period BPlus BdRPlus Lift Polynomial IsLocalization IsScalarTower Algebra IsSeparable
  algebraMap

variable {p : ℕ} [ThePrime p] {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] {c : Chart}

/-- Newton's iteration: if `x` is a root of a separable polynomial over `K` and lies in the image
of `T` modulo `π`, then it lies in the image of `T` modulo every power of `π`. -/
lemma exists_pow_dvd_sub_of_separable {K T R : Type*} [Field K] [CommRing T] [CommRing R]
    [Algebra K T] [Algebra K R] [Algebra T R] [IsScalarTower K T R] {P : K[X]} (hP : P.Separable)
    {x π : R} (hx : aeval x P = 0) {t : T} (ht : π ∣ algebraMap T R t - x) (m : ℕ) :
    ∃ s : T, π ^ m ∣ algebraMap T R s - x :=
  (IsScalarTower.toAlgHom K T R).exists_pow_dvd_map_sub_of_separable hP hx ht m

/-- The bicommutant `c.bicommutant` viewed as a `ℚ_[p]`-subalgebra of `BPlus`, since `ℤ_[p]`-linear
maps on `BPlus` are `ℚ_[p]`-linear. -/
private noncomputable def Lift.Chart.bicommutantSubalgebra (c : Chart) :
    Subalgebra ℚ_[p] BPlus where
  toSubsemiring := c.bicommutant.toSubsemiring
  algebraMap_mem' r G _ :=
    LinearMap.ext
      ((linearMap_compatibleSMul (nonZeroDivisors ℤ_[p]) ..).map_smul (G.restrictScalars ℤ_[p]) r)

/-- For a chart `c` of `𝒥.toGp`, any element `a` of `localFieldOf Γ` lies in the image of
`c.bicommutantSubalgebra` under `thetaBPlus`: any `g : Gp p` fixing `θ(c.S)` lies in `𝒥.toGp Γ`,
so fixes `a`. -/
private lemma Lift.Chart.IsChartOf.mem_map_thetaBPlus_bicommutantSubalgebra
    (hc : c.IsChartOf 𝒥.toGp) {a : PadicAlgCl p} (ha : a ∈ localFieldOf Γ) :
    (a : ℂ_[p]) ∈ c.bicommutantSubalgebra.map thetaBPlus := by
  -- by Galois theory `a = θ t` with `t` in `c.bicommutantSubalgebra`: what fixes `θ` of `c.S`
  -- lies in `toGp Γ`
  have ha_fixed (g : Gp p)
      (hg : ∀ n : ℕ, ∀ x ∈ (c.thetaPhiInvS n).range,
        x ∈ c.bicommutantSubalgebra.map thetaBPlus → g • x = x) :
      g a = a := by
    have h_fix (s : c.S) : g • c.thetaPhiInvS 0 s = c.thetaPhiInvS 0 s :=
      hg 0 _ ⟨s, rfl⟩ ⟨_, Chart.ainfToBPlus_mem_bicommutant _, thetaBPlus_ainf _⟩
    have h_const : FixesLambda c.f g := fun b ↦ by
      simpa [smul_algebraMap_wittFq_eq_iff, thetaPhiInv_zero, ← coe_wittToQpBar] using
        h_fix ⟨_, c.S.algebraMap_mem b⟩
    exact ha ⟨g, hc g ⟨h_const, Subtype.ext (h_fix c.z)⟩⟩
  exact c.mem_of_fixed_thetaPhiInvS ha_fixed

/-- Let `c` be a chart for `toGp` (`hc`) and let `a` lie in the field fixed by `toGp Γ`. Then for
every `m` some `t` in `c.bicommutant` is congruent to `a` modulo `ξ ^ m` in `B_dR⁺`. -/
lemma Lift.Chart.IsChartOf.exists_mem_bicommutant_xi_pow_dvd_sub (hc : c.IsChartOf 𝒥.toGp)
    {a : PadicAlgCl p} (ha : a ∈ localFieldOf Γ) (m : ℕ) :
    ∃ t ∈ c.bicommutant, (xi : BdRPlus) ^ m ∣ t - a := by
  let T : Subalgebra ℚ_[p] BPlus := c.bicommutantSubalgebra
  obtain ⟨t, ht, _⟩ : (a : ℂ_[p]) ∈ T.map thetaBPlus :=
    hc.mem_map_thetaBPlus_bicommutantSubalgebra ha
  -- so `ξ ∣ t - a`, which Newton's iteration improves to `ξ ^ m`
  have h_xi_dvd : (xi : BdRPlus) ∣ algebraMap T BdRPlus ⟨t, ht⟩ - a := by
    simpa [← thetaBdR_eq_zero_iff, sub_eq_zero]
  obtain ⟨s, hs⟩ := exists_pow_dvd_sub_of_separable (isSeparable ℚ_[p] a)
    (by simp [aeval_algebraMap_apply]) h_xi_dvd m
  exact ⟨s, s.prop, hs⟩

/-- Let `c` be a chart for `toGp` (`hc`): `c` is a Λ-algebra map Λ[[X]] → A_inf sending X to a
Teichmüller lift z, and every g in G_p fixing Λ pointwise and fixing θ(z) lies in the image of
`toGp`. Let `a l` be finitely many elements of the field fixed by `toGp Γ`, `y l ∈ B⁺`, and `f` a
`c.S`-linear endomorphism of `A_inf`, with chosen `c.S`-linear extension `c.extendToBPlus f` to
`B⁺`. Then `∑ l, a l * y l` divides `∑ l, a l * c.extendToBPlus f (y l)` in `B_dR⁺`. In particular
the second sum vanishes if the first does. -/
lemma Lift.Chart.IsChartOf.dvd_extendToBPlus (hc : c.IsChartOf 𝒥.toGp) {ι : Type*} [Fintype ι]
    (a : ι → PadicAlgCl p) (ha : ∀ l : ι, a l ∈ localFieldOf Γ) (f : Ainf →ₗ[c.S] Ainf)
    (y : ι → BPlus) :
    ∑ l : ι, a l * algebraMap BPlus BdRPlus (y l) ∣
      ∑ l : ι, (a l : BdRPlus) * c.extendToBPlus f (y l) := by
  -- `c.extendToBPlus f` is `c.bicommutant`-linear and preserves `ξ ^ m`-divisibility via `c.E`.
  refine RingHom.sum_mul_dvd_sum_mul_of_forall_pow_dvd (algebraMap BPlus BdRPlus)
    prime_xi.irreducible c.bicommutant.toSubmonoid (c.extendToBPlus f).toAddMonoidHom
    (fun _ ht ↦ c.extendToBPlus_mul f ht) (fun m x hx ↦ ?_) Finset.univ
    (fun l ↦ (a l : BdRPlus)) (fun m l _ ↦ hc.exists_mem_bicommutant_xi_pow_dvd_sub (ha l) m) y
  rw [xi_pow_dvd_iff, ← (c.associated_E_xi.map _).pow_pow.dvd_iff_dvd_left] at hx ⊢
  obtain ⟨u, rfl⟩ := hx
  exact ⟨_, c.extendToBPlus_mul f (pow_mem (Chart.ainfToBPlus_mem_bicommutant _) m) u⟩

/-- If a nonzero `x` algebraic over the field `K ⊆ R` equals `z * v` with `z` in `R` and `v`
integral over `R`, then `z` is a unit of `R`. -/
lemma isUnit_of_isIntegral_eq_mul {K R L : Type*} [Field K] [CommRing R] [Field L] [Algebra K R]
    [Algebra R L] [Algebra K L] [IsScalarTower K R L] [FaithfulSMul R L] {x v : L} {z : R}
    (hx : IsIntegral K x) (hx₀ : x ≠ 0) (hv : IsIntegral R v) (hx_eq : x = algebraMap R L z * v) :
    IsUnit z :=
  hx.isUnit_of_isIntegral_eq_mul hx₀ hv hx_eq

/-- Let `c` be a chart for `j = 𝒥.toGp`, let `a` lie in the field fixed by `j Γ`, and let
`B, C ∈ B⁺` satisfy `B = a C` in `B_dR`. Then the `i`-th extended coordinates of the chart satisfy
the same relation: `extendedCoord i B = a * extendedCoord i C` in `B_dR`. -/
lemma Lift.Chart.IsChartOf.extendedCoord_eq_mul_of_eq_mul (hc : c.IsChartOf 𝒥.toGp)
    {a : PadicAlgCl p} (ha : a ∈ localFieldOf Γ) {B C : BPlus}
    (hBC : algebraMap BPlus BdR B = algebraMap (PadicAlgCl p) BdR a * algebraMap BPlus BdR C)
    (i : c.adicBasis.Index) :
    algebraMap BPlus BdR (c.extendedCoord i B) =
      algebraMap (PadicAlgCl p) BdR a * algebraMap BPlus BdR (c.extendedCoord i C) := by
  -- `B - a C` divides `extendedCoord i B - a extendedCoord i C` in `B_dR⁺`, and it is zero
  obtain ⟨q, h_coord⟩ := hc.dvd_extendToBPlus ![1, -a] (by simpa using ha)
    (Algebra.linearMap c.S Ainf ∘ₗ c.adicBasis.coord i) ![B, C]
  have h_coord_BdR : algebraMap BPlus BdR (c.extendedCoord i B) -
        algebraMap (PadicAlgCl p) BdR a * algebraMap BPlus BdR (c.extendedCoord i C) =
      (algebraMap BPlus BdR B - algebraMap (PadicAlgCl p) BdR a * algebraMap BPlus BdR C) * q := by
    simpa [← coe_inj _ BdR, ← IsScalarTower.algebraMap_apply, sub_eq_add_neg] using h_coord
  rwa [hBC, sub_self, zero_mul, sub_eq_zero] at h_coord_BdR

/-- Let `b, b' ∈ B` and `α ∈ B_dR` with `b = α b'` in `B_dR`, and let `w₀, w₁ ∈ W(𝔽_{p^f})` with
`w₁ ≠ 0` and `α w₁ = w₀`. Then `p ^ r b = w b'` for some `r` and some `w ∈ W(𝔽_{p^f})`. -/
lemma Period.exists_pow_mul_eq_wittFq_mul_of_mul_eq {f : ℕ+} {b b' : Bmax} {α : BdR}
    (hab : algebraMap Bmax BdR b = α * algebraMap Bmax BdR b') {w₀ w₁ : WittFq f} (hw₁ : w₁ ≠ 0)
    (h_mul : α * algebraMap Ainf BdR (algebraMap (WittFq f) Ainf w₁) =
      algebraMap Ainf BdR (algebraMap (WittFq f) Ainf w₀)) :
    ∃ r : ℕ, ∃ w : WittFq f, p ^ r * b = (w : Ainf) * b' := by
  let _ : Algebra (WittFq f) Bmax := ((algebraMap Ainf Bmax).comp (algebraMap _ _)).toAlgebra
  let _ : Algebra (WittFq f) BdR := ((algebraMap Ainf BdR).comp (algebraMap _ _)).toAlgebra
  have h := (WittVector.irreducible p (k := flatFq f)).exists_pow_smul_eq_smul_of_mul_eq
    (j := { toRingHom := _, commutes' := fun _ ↦ (algebraMap_apply Ainf Bmax BdR _).symm })
    (FaithfulSMul.algebraMap_injective Bmax BdR) hw₁ hab h_mul
  simp only [Algebra.smul_def, map_pow, map_natCast] at h; exact h

namespace Lift.Chart

variable {a : PadicAlgCl p} {γ : Fin 2 → BPlus}

/-- Let `γ 0, γ 1` lie in `c.bicommutant`, not both divisible by `z = c.z`, with `γ 0 = a γ 1` in
`B_dR` for some `a ∈ Q̄_p`. Here `c.bicommutant` is the ring S_B of elements of `B⁺` commuting with
every `c.S`-linear map of `B⁺` that keeps the image of A_max, and `z` is the image of `X` under the
chart. Then `a w₁ = w₀` in `B_dR` for some `w₀, w₁ ∈ W(𝔽_{p^f})`, `f = c.f`, with `w₁ ≠ 0`. -/
lemma exists_wittFq_mul_eq_of_eq_mul
    (hγ_mem : ∀ l : Fin 2, γ l ∈ c.bicommutant)
    (h_not_dvd : ¬(fun _ : Fin 2 ↦ Chart.ainfToBPlus c.z : Fin 2 → BPlus) ∣ γ)
    (hγa : algebraMap BPlus BdR (γ 0) =
      algebraMap (PadicAlgCl p) BdR a * algebraMap BPlus BdR (γ 1)) :
    ∃ w₀ w₁ : WittFq c.f, w₁ ≠ 0 ∧
      (a : BdR) * algebraMap Ainf BdR (algebraMap (WittFq c.f) Ainf w₁) =
        algebraMap Ainf BdR (algebraMap (WittFq c.f) Ainf w₀) := by
  -- Reduce `p ^ m * γ l` modulo `z` and apply integral ratio descent over `ℚ_[p]`.
  obtain ⟨m, ⟨w₀, u₀, -, h₀⟩, ⟨w₁, u₁, -, h₁⟩⟩ :=
    ((c.eventually_exists_pow_mul_eq_add_z_mul (hγ_mem 0)).and
      (c.eventually_exists_pow_mul_eq_add_z_mul (hγ_mem 1))).exists
  have hw (v : WittFq c.f) : IsIntegral ℚ_[p] ((v : Ainf) : BdR) :=
    (IsIntegral.of_finite ℤ_[p] _).algebraMap.algebraMap.tower_top
  have hnd : ¬(Chart.ainfToBPlus c.z ∣ γ 0 ∧ Chart.ainfToBPlus c.z ∣ γ 1) :=
    fun h ↦ h_not_dvd (pi_dvd_iff.mpr (Fin.forall_fin_two.mpr h))
  have ha := (isIntegral ℚ_[p] a).algebraMap (B := BdR)
  refine ⟨w₀, w₁, fun h ↦ IsIntegral.ne_zero_of_isIntegral_of_mul_eq_add_mul (K := ℚ_[p]) ha
      (by rw [← algebraMap_apply Ainf BPlus BdR]; exact hw w₀)
      ⟨0, ↑(isUnit_p.pow m).unit⁻¹, by simp⟩ hnd hγa h₀ h₁ (by rw [h, map_zero, map_zero]),
    IsIntegral.mul_eq_of_isIntegral_of_mul_eq_add_mul (K := ℚ_[p]) ha (hw w₀) (hw w₁)
      (fun hu ↦ hnd ⟨hu.dvd, hu.dvd⟩) hγa
      (by rw [h₀, map_add, ← algebraMap_apply Ainf BPlus BdR]; rfl)
      (by rw [h₁, map_add, ← algebraMap_apply Ainf BPlus BdR]; rfl)⟩

end Lift.Chart

/-- Let `j = 𝒥.toGp : Γ → G_p` have open image, and let `c` be a chart for j (`c.IsChartOf`: every g
that fixes θ(S) pointwise lies in j Γ), S the ring of the chart over W(F_{p^f}), f = `c.f`. If b,
b' ∈ B, b' ≠ 0 and g(b)b' = b·g(b') for all g in Γ, then p^m b = wb' for some m and some
w ∈ W(F_{p^f}).

Part of Fontaine's theorem on Galois invariants of the fraction field of the crystalline period
ring: only the nontrivial inclusion, with denominators cleared. -/
lemma Period.exists_pow_mul_eq_wittFq_mul_of_isChartOf (hc : c.IsChartOf 𝒥.toGp) {b b' : Bmax}
    (hb' : b' ≠ 0) (h_ratio : ∀ g : Γ, b' * 𝒥.toGp g • b = toGp g • b' * b) :
    ∃ m : ℕ, ∃ w : WittFq c.f, p ^ m * b = (w : Ainf) * b' := by
  -- The quotient `b / b'` in `BdR` is fixed by `toGp Γ`, so it is some `a` in `localFieldOf Γ`
  -- (the invariants of `BdR` under an open subgroup). Descend the ratio along chart coordinates.
  obtain ⟨a, ha, hab⟩ : ∃ a ∈ localFieldOf Γ,
      algebraMap Bmax BdR b = algebraMap (PadicAlgCl p) BdR a * algebraMap Bmax BdR b' := by
    simpa [Subtype.exists, div_eq_iff, hb'] using
      BdR.exists_eq_of_forall_smul_eq Γ (x := (b : BdR) / (b' : BdR)) fun g ↦ by
        have h_ne : toGp g • b' ≠ 0 := by simpa [smul_eq_zero_iff_eq] using hb'
        simp_all [smul_div₀', ← map_mul, field, mul_comm]
  let _ : Algebra (WittFq c.f) BPlus := ((algebraMap Ainf BPlus).comp (algebraMap _ _)).toAlgebra
  have h := (WittVector.irreducible p).exists_pow_smul_eq_smul_of_localization_ratio
    (F := ℚ_[p]) (W := WittFq c.f) (M := .powers (mu : BPlus))
    (fun w ↦ ((IsIntegral.of_finite ℤ_[p] w).algebraMap (B := Ainf)).algebraMap.tower_top)
    (z := Chart.ainfToBPlus c.z) ⟨0, ↑isUnit_p.unit⁻¹, by simp⟩ (fun _ ↦ c.eq_zero_of_z_pow_dvd)
    (S_B := c.bicommutant) (fun _ _ hzn ↦ c.mem_bicommutant_of_mul (by bound) hzn)
    (fun _ hx ↦ (c.eventually_exists_pow_mul_eq_add_z_mul hx).mono fun _ ⟨w, u, _, hu⟩ ↦
      ⟨w, u, by rw [Algebra.smul_def, map_pow, map_natCast]; exact hu⟩)
    (isIntegral ℚ_[p] a).algebraMap (fun i x ↦ c.extendedCoord i x) c.extendedCoord_mem_bicommutant
    (fun x hx ↦ eq_zero_of_p_pow_amaxImage fun m ↦
      let ⟨_, w, hw, h⟩ := (c.eventually_approx_sum_extendedCoord x m).exists
      ⟨w, hw, by simp only [hx, smul_zero, Finset.sum_const_zero, sub_zero] at h; exact h⟩)
    (fun i _ _ h ↦ hc.extendedCoord_eq_mul_of_eq_mul ha h i) hb' hab
  simp only [Algebra.smul_def, map_pow, map_natCast] at h; exact h

/-- If a, b ∈ B, b ≠ 0 and g(a)b = a·g(b) for all g near 1 in G_p, then p^n a = wb for some n, some
f and some w ∈ W(F_{p^f}).

A form of Fontaine's computation of the Galois invariants of the fraction field of the crystalline
period ring: a quotient a/b fixed by all g near 1 lies in W(F_{p^f})[1/p] for some unspecified
degree f. -/
lemma Period.Bmax.exists_witt_ratio {a b : Bmax} (hb : b ≠ 0)
    (h_ratio : ∀ᶠ g : Gp p in nhds 1, b * g • a = g • b * a) :
    ∃ (f : ℕ+) (n : ℕ), ∃ w : WittFq f, p ^ n * a = (w : Ainf) * b := by
  -- The relation holds on an open subgroup `U`; apply `exists_pow_mul_eq_wittFq_mul_of_isChartOf`
  -- to a chart for `U`.
  obtain ⟨U, hU⟩ := NonarchimedeanGroup.is_nonarchimedean _ h_ratio
  let instU : OverGp U.toSubgroup p := ⟨U.toSubgroup.subtype, ⟨by simpa using U.isOpen⟩⟩
  obtain ⟨k, -⟩ := exists_kummerChart U.toSubgroup
  exact ⟨_, exists_pow_mul_eq_wittFq_mul_of_isChartOf k.chart_isChartOf hb fun g ↦ hU g.property⟩

end New
