module

import TauCeti.NumberTheory.Padics.Complex.DeRhamInvariants
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Basic
import TauCeti.NumberTheory.Padics.Complex.TateTwist
public import Lib.PadicHodge.Crystalline.Basic
public import Lib.PadicHodge.PeriodRings.DeRhamPeriods

/-!
# Tate's vanishing theorem, Hodge–Tate elimination and the filtration of B_dR

Let `χ` be the cyclotomic character `New.cyclotomicGp` of `New.Gp p = Gal(ℚ̄_p/ℚ_p)`, where the
class `[ThePrime p]` says that `p` is prime. The file also defines the filtration tⁿ B_dR⁺ of the de
Rham period field B_dR = `New.Period.BdR`.

## Main definitions and results

* `New.Period.tate_eq_zero_of_cyclotomicGp_twist`: the only `x` in `ℂ_p` with
  `χ(g) ^ u g x = χ(g) ^ v x` for all `g` near `1` is `0` when `u ≠ v`.
* `New.Period.le_of_hodgeTate_stable`: for a subspace of `ℂ_p ^ ι` stable under the Galois action
  twisted by `χ ^ u i` in the coordinate `i`, the vectors of minimal support can be taken algebraic,
  fixed and supported on one weight, by the theorems of Tate and Ax.
* `New.Period.hodgeFil`: the step tⁿ B_dR⁺, with t = `New.Period.tPeriod` a uniformiser of the
  discrete valuation ring B_dR⁺ = `New.Period.BdRPlus`, on which g acts by g t = χ(g) t
  (`New.Period.smul_tUnit_zpow`).
* `New.Period.exists_mem_localFieldOf_of_forall_smul_eq`: an element of ℂ_p fixed by an open
  subgroup lies in its fixed field K in Q̄_p.
* `New.Period.BdR.exists_sub_mem_of_smul_sub_mem`: an element of B_dR that is invariant modulo a
  B_dR⁺-submodule S is congruent modulo S to an element of K; S = 0 gives the invariants of B_dR.

Notions from other files:
* `New.Period.OverGp`, `New.Period.localFieldOf Γ`: a homomorphism j = `toGp` from a group `Γ` to
  `New.Gp p` with open image, and the subfield of Q̄_p fixed by that image.

## Relation to the literature

Known result: The Ax–Sen–Tate theorem and Tate's vanishing of the invariants of C_p(i). Ax's theorem
is not proved in this file; it comes from an imported file, as `ax_mem_closure_fixedField` and
`exists_algebraic_of_fixed_near_one`, without the constant. Tate's theorem for H⁰ on an open
subgroup follows from Tau Ceti's vanishing theorem over its finite fixed field. A consequence
is that invariants of B_dR modulo a submodule come from the base field. Source: J. Ax, Zeros of
polynomials over local fields: the Galois action, J. Algebra 15 (1970); J. Tate, p-divisible groups
(1967), §3; proofs in Fontaine–Ouyang 3.3-3.5 and Brinon–Conrad §14.

See also `Lib.PadicHodge.Crystalline.Regularity` and `Lib.PadicHodge.PeriodRings.DeRhamPeriods`.
-/

@[expose] public section

namespace New.Period

/-! ## Tate's vanishing theorem for cyclotomic twists of ℂ_p -/

/-- Tate's theorem: if `χ(g) ^ u • g • x = χ(g) ^ v • x` for all `g` near `1` in `Gal(ℚ̄_p/ℚ_p)`,
with `χ` the cyclotomic character and integers `u ≠ v`, then `x = 0` in `ℂ_p`. This is
`H⁰(U, ℂ_p(u - v)) = 0` for every open subgroup `U`, as the relation is asked only near `1`.

This is a special case of [Brinon and Conrad, *CMI Summer School notes on p-adic Hodge theory
(preliminary version)* (Theorem 2.2.7 (Tate–Sen), p. 15)][brinon-conrad2009]. -/
lemma tate_eq_zero_of_cyclotomicGp_twist {p : ℕ} [ThePrime p] {x : ℂ_[p]} {u v : ℤ}
    (hu : u ≠ v)
    (hx : ∀ᶠ g : Gp p in nhds 1, (cyclotomicGp g ^ u).val • g • x = (cyclotomicGp g ^ v).val • x) :
    x = 0 :=
  PadicComplex.eq_zero_of_eventually_cyclotomicCharacter_zpow_mul_smul_eq hu <|
    hx.mono fun g hg ↦ by
      simp only [← Algebra.smul_def, ← PadicInt.algebraMap_apply, IsScalarTower.algebraMap_smul]
      exact hg

/-!
## Elimination by vectors of minimal support

Elimination: a submodule `W` of a free module is contained in `W'` as soon as `W'` contains enough
vectors of `W` of minimal support.

* `New.Period.le_of_echelon`: the linear algebra, by induction on the support.
-/

section Elimination

open UniformSpace.Completion Submodule

/-- Ordering vectors by inclusion of their coordinate supports is well-founded. -/
private lemma wellFounded_support_lt {A V ι : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    (b : V ≃ₗ[A] ι →₀ A) :
    WellFounded (InvImage (· < ·) fun v : V ↦ (b v).support) :=
  InvImage.wf (fun v : V ↦ (b v).support) (wellFounded_lt (α := Finset ι))

/-- If `y` is supported within `w` and `b w k ≠ 0`, eliminating the `k`-th coordinate strictly
shrinks the support. -/
private lemma support_elim_lt {A V ι : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    (b : V ≃ₗ[A] ι →₀ A) {w y : V} {k : ι} (hy : ∀ i : ι, b w i = 0 → b y i = 0)
    (hk : b w k ≠ 0) :
    (b (b y k • w - b w k • y)).support < (b w).support := by
  refine ⟨fun i ↦ not_imp_not.mp (by simp +contextual [hy]), fun h_sub ↦ ?_⟩
  -- the `k`-th coordinate of the combination vanishes, but that of `w` does not
  simpa [mul_comm] using h_sub (Finsupp.mem_support_iff.mpr hk)

/-- If every nonzero `v ∈ W` to which all vectors of `W` supported within `v` are proportional has
a vector `u ∈ W ⊓ W'` supported within `v` with a coordinate equal to `1`, then every nonzero
`w ∈ W` has such a `u`. -/
private lemma exists_pivot_of_proportional {A V ι : Type*} [CommRing A] [AddCommGroup V]
    [Module A V] (b : V ≃ₗ[A] ι →₀ A) {W W' : Submodule A V}
    (h_exists_pivot : ∀ v ∈ W, v ≠ 0 →
      (∀ y ∈ W, (∀ i : ι, b v i = 0 → b y i = 0) → ∀ k : ι, b v k • y = b y k • v) →
      ∃ u ∈ W ⊓ W', (∃ k : ι, b u k = 1) ∧ ∀ i : ι, b v i = 0 → b u i = 0)
    {w : V} (hw : w ∈ W) (hw₀ : w ≠ 0) :
    ∃ u ∈ W ⊓ W', (∃ k : ι, b u k = 1) ∧ ∀ i : ι, b w i = 0 → b u i = 0 := by
  induction w using (wellFounded_support_lt b).induction with | _ w ih =>
    by_contra h_none
    -- Every `y ∈ W` supported within `w` is proportional to `w`: otherwise eliminating a
    -- coordinate gives a smaller nonzero vector of `W`, whose `u` would serve for `w`.
    have h_prop : ∀ y ∈ W, (∀ i : ι, b w i = 0 → b y i = 0) →
        ∀ k : ι, b w k • y = b y k • w := by
      intro y hy h_supp k
      by_contra h_ne
      apply h_none
      have hk : b w k ≠ 0 := fun hk_zero ↦ h_ne (by simp [hk_zero, h_supp k hk_zero])
      obtain ⟨u, hu, h_one, hu_supp⟩ := ih _ (support_elim_lt b h_supp hk)
        (sub_mem (W.smul_mem _ hw) (W.smul_mem _ hy)) (sub_ne_zero.mpr (Ne.symm h_ne))
      exact ⟨u, hu, h_one, fun i hi ↦ hu_supp i (by simp [hi, h_supp i hi])⟩
    exact h_none (h_exists_pivot w hw hw₀ h_prop)

/-- Let `b` give coordinates on `V`. Suppose that for each nonzero `v ∈ W` to which all vectors of
`W` supported within `v` are proportional, some `u ∈ W ⊓ W'` supported within `v` has a
coordinate equal to `1`. Then `W ≤ W'`. -/
lemma le_of_echelon {A V ι : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    (b : V ≃ₗ[A] ι →₀ A) {W W' : Submodule A V}
    (h_exists_pivot : ∀ v ∈ W, v ≠ 0 →
      (∀ y ∈ W, (∀ i : ι, b v i = 0 → b y i = 0) → ∀ k : ι, b v k • y = b y k • v) →
      ∃ u ∈ W ⊓ W', (∃ k : ι, b u k = 1) ∧ ∀ i : ι, b v i = 0 → b u i = 0) :
    W ≤ W' := by
  -- Subtracting `b w k • u` from `w` gives an element of `W` of smaller support.
  intro w hw
  induction w using (wellFounded_support_lt b).induction with | _ w ih =>
    obtain rfl | hw₀ := eq_or_ne w 0
    · exact zero_mem _
    obtain ⟨u, ⟨huW, huW'⟩, ⟨k, hk⟩, h_supp⟩ :=
      exists_pivot_of_proportional b h_exists_pivot hw hw₀
    -- If `b w k = 0` then `1 = b u k = 0` in `A`, which would force `w = 0`.
    have hwk : b w k ≠ 0 := fun h_zero ↦
      hw₀ (by rw [← one_smul A w, ← hk, h_supp k h_zero, zero_smul])
    have h_diff : b u k • w - b w k • u ∈ W' :=
      ih _ (support_elim_lt b h_supp hwk) (sub_mem (W.smul_mem _ hw) (W.smul_mem _ huW))
    rwa [hk, one_smul, sub_mem_iff_left _ (smul_mem _ _ huW')] at h_diff

variable {p : ℕ} [ThePrime p] {F : Filter (Gp p)}
/-- Let `ι` be finite and let `F` be a filter on `Gal(ℚ̄_p/ℚ_p)` with `nhds 1 ≤ F` (`hF`). Let the
subspace `W` of `ℂ_p ^ ι` be stable along `F` under `a ↦ (χ(g) ^ u i • g • a i)ᵢ` (`hW`). Suppose
that `W'` contains every vector `a` of `W` with coordinates in `ℚ̄_p` such that, for some `k`,
(a) `‖a i‖ ≤ 1`, (b) `a i = 0` whenever `u i ≠ u k`, (c) `a k = 1` and (d) each `a i` is fixed
along `F` (`h_pure`). Then `W ≤ W'`. -/
lemma le_of_hodgeTate_stable {ι : Type*} [Finite ι]
    (hF : nhds 1 ≤ F) (u : ι → ℤ) (W W' : Submodule ℂ_[p] (ι → ℂ_[p]))
    (hW : ∀ a ∈ W, ∀ᶠ g : Gp p in F, (fun i : ι ↦ (cyclotomicGp g ^ u i).val • g • a i) ∈ W)
    (h_pure : ∀ (a : ι → PadicAlgCl p) (k : ι), (↑) ∘ a ∈ W →
      -- (a) the coordinates are integral
      (∀ i : ι, ‖a i‖ ≤ 1) →
      -- (b) those of another weight than `u k` vanish
      (∀ i : ι, u i = u k ∨ a i = 0) →
      -- (c) the `k`-th one is `1`
      a k = 1 →
      -- (d) each is fixed by `g`, eventually along `F`
      (∀ i : ι, ∀ᶠ g : Gp p in F, g (a i) = a i) →
      (↑) ∘ a ∈ W') :
    W ≤ W' := by
  have hW' : ∀ a ∈ W, ∀ᶠ g : Gp p in F, (fun i ↦ algebraMap ℚ_[p] ℂ_[p]
      (((cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv ^ u i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
        g • a i) ∈ W := fun a ha ↦ (hW a ha).mono fun g hg ↦ by
    simp only [← Algebra.smul_def, ← PadicInt.algebraMap_apply, IsScalarTower.algebraMap_smul]
    exact hg
  rw [PadicComplex.eq_span_of_forall_eventually_cyclotomicCharacter_zpow_mul_smul_mem hF hW',
    Submodule.span_le]
  rintro x ⟨hxW, hxfix, k, hxk, hxi⟩
  choose a ha using fun i ↦ (hxi i).1
  have hxa : (↑) ∘ a = x := funext ha
  rw [← hxa] at hxW ⊢
  refine h_pure a k hxW (fun i ↦ ?_) (fun i ↦ ?_) ?_ (fun i ↦ ?_)
  · simpa [← norm_coe (a i), ha i] using (hxi i).2.1
  · exact (eq_or_ne (u i) (u k)).imp_right fun hne ↦
      coe_eq_zero_iff.mp ((ha i).trans ((hxi i).2.2 hne))
  · exact coe_inj.mp (by simpa [ha k, coe_one] using hxk)
  · exact hxfix.mono fun g hg ↦
      coe_inj.mp (by simpa [← ha i, algEquiv_smul_coe] using congrFun hg i)

end Elimination

/-!
## The filtration of B_dR and its Galois invariants

The relevant subgroup of `Gal(ℚ̄_p/ℚ_p)` is the image of `j = toGp : Γ → Gp p`, and K is
`New.Period.localFieldOf Γ`.
-/

variable {p : ℕ} [ThePrime p] (Γ : Type*) [Group Γ] [𝒥 : OverGp Γ p] {m n : ℤ} {x : BdR}
  {y : BdRPlus}

/-- A nonzero cyclotomic twist of `ℂ_p` has no nonzero vector fixed near the identity in `Γ`. -/
lemma eq_zero_of_twist_fixed_nearOne {x : ℂ_[p]} {u : ℤ} (hu : u ≠ 0)
    (hx : ∀ᶠ g in nearOne Γ, (cyclotomicGp (toGp g) ^ u).val • toGp g • x = x) : x = 0 :=
  tate_eq_zero_of_cyclotomicGp_twist hu (nhds_one_le_map_nearOne Γ
    (Filter.eventually_map.mpr (hx.mono fun g hg ↦ by
      rw [zpow_zero, Units.val_one, one_smul]
      exact hg)))

/-- Ax–Sen–Tate: if `j : Γ → G_p` has open image, an element of `ℂ_p` fixed by every `j(g)` lies
in the subfield `K` of `ℚ̄_p` fixed by that image.

This is a special case of [Brinon and Conrad, *CMI Summer School notes on p-adic Hodge theory
(preliminary version)* (Theorem 2.2.7 (Tate–Sen), p. 15)][brinon-conrad2009]; [Fontaine and
Ouyang, *Theory of p-adic Galois representations* (Proposition 3.8, p. 43)][fontaine-ouyang]. -/
lemma exists_mem_localFieldOf_of_forall_smul_eq {x : ℂ_[p]}
    (hx : ∀ g : Γ, 𝒥.toGp g • x = x) : ∃ a ∈ localFieldOf Γ, x = a := by
  -- by Ax's theorem `x` is algebraic
  have h_near : ∀ᶠ g : Gp p in Filter.map toGp (nearOne Γ), g • x = x := by simp [hx]
  obtain ⟨a, rfl⟩ := exists_algebraic_of_fixed_near_one (nhds_one_le_map_nearOne Γ h_near)
  exact ⟨a, by simpa using hx, rfl⟩

open BdRPlus Algebra IsFractionRing Submodule algebraMap

/-- The period `tPeriod` is a prime element of B_dR⁺: it is associated to the prime `ξ = xi` of
B_dR⁺, which divides exactly the `y` with `thetaBdR y = 0`.

Reference: [Brinon and Conrad, *CMI Summer School notes on p-adic Hodge theory (preliminary
version)* (Proposition 4.4.8, p. 62)][brinon-conrad2009]. -/
lemma prime_tPeriod : Prime tPeriod := associated_xi_tPeriod.prime prime_xi

/-- The period `tPeriod` as a unit of the field `B_dR`. -/
noncomputable def tUnit : BdRˣ := Units.mk0 tPeriod (mod_cast prime_tPeriod.ne_zero)

/-- The step `tⁿ B_dR⁺` of the filtration of B_dR, a B_dR⁺-submodule, for any integer `n`. -/
noncomputable def hodgeFil (n : ℤ) : Submodule BdRPlus BdR := BdRPlus ∙ (tUnit ^ n).val

/-- An element `x` of `B_dR` lies in `hodgeFil n` if and only if `x = y * tUnit ^ n` for some
`y : BdRPlus`. -/
lemma mem_hodgeFil : x ∈ hodgeFil n ↔ ∃ y : BdRPlus, y * (tUnit ^ n).val = x := by
  simp [hodgeFil, mem_span_singleton, smul_def']

/-- Every element of `B_dR⁺` lies in the zeroth filtration step `hodgeFil 0` of `B_dR`. -/
@[simp]
lemma algebraMap_mem_hodgeFil_zero : algebraMap BdRPlus BdR y ∈ hodgeFil 0 := by
  simp [hodgeFil, mem_span_singleton, smul_def']

/-- The filtration decreases: `tⁿ B_dR⁺ ≤ tᵐ B_dR⁺` for `m ≤ n`. -/
lemma hodgeFil_anti : Antitone hodgeFil := by
  refine antitone_int_of_succ_le fun k ↦ ?_
  -- `tᵏ⁺¹ = tᵏ · t` with `t` in B_dR⁺
  simp [← mul_self_zpow, hodgeFil, tUnit, mem_span_singleton, smul_def']

/-- The filtration is multiplicative: `tᵐ B_dR⁺ · tⁿ B_dR⁺ ⊆ tᵐ⁺ⁿ B_dR⁺`. -/
lemma mul_mem_hodgeFil {y : BdR} : x ∈ hodgeFil m → y ∈ hodgeFil n → x * y ∈ hodgeFil (m + n) := by
  intro hx hy
  simpa [span_mul_span, zpow_add, hodgeFil] using mul_mem_mul hx hy

/-- An element `y` of B_dR⁺ lies in `tᴹ B_dR⁺` if and only if `ξ ^ M` divides `y`, where `ξ = xi` is
the prime of B_dR⁺ dividing exactly the kernel of `thetaBdR`. -/
lemma algebraMap_mem_hodgeFil_iff_xi_pow_dvd {M : ℕ} :
    ↑y ∈ hodgeFil M ↔ (xi : BdRPlus) ^ M ∣ y := by
  -- `t = tPeriod` and `ξ` are associated, so their powers divide the same elements; an identity
  -- `y = c tᴹ` holds in B_dR⁺ if and only if it holds in B_dR.
  have h_cast (c : BdRPlus) :
      (y : BdR) = algebraMap BdRPlus BdR c * (tPeriod : BdR) ^ M ↔ y = c * tPeriod ^ M := by
    norm_cast
  simp [associated_xi_tPeriod.pow_pow.dvd_iff_dvd_left, dvd_def, eq_comm, mul_comm, hodgeFil, tUnit,
    mem_span_singleton, smul_def', h_cast]

/-- An element `y` of B_dR⁺ lies in `t B_dR⁺` if and only if its residue `θ(y)` vanishes. -/
lemma algebraMap_mem_hodgeFil_one_iff : ↑y ∈ hodgeFil 1 ↔ thetaBdR y = 0 := by
  simpa [thetaBdR_eq_zero_iff] using algebraMap_mem_hodgeFil_iff_xi_pow_dvd (y := y) (M := 1)

/-- An element of Q̄_p lies in every step `n ≤ 0` of the filtration, and in a step `n > 0` if and
only if it is zero. -/
lemma coe_mem_hodgeFil_iff {x : PadicAlgCl p} : ↑x ∈ hodgeFil n ↔ 0 < n → x = 0 := by
  refine ⟨fun hx hn ↦ ?_, fun hx ↦ ?_⟩
  · -- `x` lies in `hodgeFil 1`, so its residue `x` vanishes
    simpa using algebraMap_mem_hodgeFil_one_iff.mp (hodgeFil_anti hn hx)
  · by_cases! hn : 0 < n
    · simp [hx hn]
    · exact hodgeFil_anti hn algebraMap_mem_hodgeFil_zero

/-! ### Galois action and invariants -/

/-- An element `g` of `G_p` acts on `tᵏ` by `χ(g) ^ k`, for every integer `k`. -/
lemma smul_tUnit_zpow (g : Gp p) (k : ℤ) :
    g • ((tUnit ^ k : BdRˣ) : BdR) =
      ((cyclotomicGp g ^ k : ℤ_[p]ˣ) : ℤ_[p]) • ((tUnit ^ k : BdRˣ) : BdR) := by
  -- `g • t = χ(g) • t`, raised to a nonnegative or a negative power
  cases k <;>
    simp [smul_tPeriod, mul_pow, mul_comm, ← IsScalarTower.algebraMap_apply, tUnit, smul_def']

/-- Let `j = toGp : Γ → Gal(ℚ̄_p/ℚ_p)` have open image (`OverGp Γ p`, `p` prime) and let
`K = localFieldOf Γ` be the subfield of `ℚ̄_p` fixed by `j(Γ)`. If `x ∈ B_dR` and `j(g) • x - x`
lies in the B_dR⁺-submodule `S` of B_dR for every `g`, then `x - a ∈ S` for some `a ∈ K`. This is a
B_dR form of the Ax–Sen–Tate theorem; the case `S = 0` says that every element of B_dR fixed by
`j(Γ)` lies in `K`. -/
lemma BdR.exists_sub_mem_of_smul_sub_mem (S : Submodule BdRPlus BdR) {x : BdR}
    (hx : ∀ g : Γ, toGp g • x - x ∈ S) :
    ∃ a : localFieldOf Γ, x - a.val ∈ S := by
  obtain ⟨a, ha, hmem⟩ := TauCeti.PadicComplex.exists_sub_algebraMap_mem_of_smul_sub_mem
    𝒥.toGp.range.subtype (Subtype.range_coe.symm ▸ 𝒥.isOpen_range.out.mem_nhds (one_mem _))
    (fun g r ↦ smul_algebraMap_eq_algebraMap_smul g.1 r) thetaBdR.toRingHom
    (fun g r ↦ thetaBdR_smul g.1 r) (algebraMap _ BdRPlus) thetaBdR_algebraMap_padicAlgCl
    (fun g a ↦ IsFractionRing.injective BdRPlus BdR <| by
      simp only [Subgroup.smul_def, Subgroup.coe_subtype, ← smul_algebraMap_eq_algebraMap_smul,
        ← IsScalarTower.algebraMap_apply, BdR.smul_algebraMap_padicAlgCl])
    prime_tPeriod.irreducible (fun g ↦ by
      simp only [Subgroup.smul_def, Subgroup.coe_subtype, smul_tPeriod, Algebra.smul_def,
        ← PadicInt.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; rfl)
    S fun ⟨_, g, hg⟩ ↦ hg ▸ hx g
  rw [← IsScalarTower.algebraMap_apply (PadicAlgCl p) BdRPlus BdR] at hmem
  exact ⟨⟨a, mem_localFieldOf.mpr fun g ↦ ha ⟨toGp g, 𝒥.toGp.rangeRestrict g, rfl⟩⟩, hmem⟩

/-- The `toGp : Γ →* G_p` invariants in `B_dR` are images from `localFieldOf Γ`, the fixed field
of `toGp Γ` in `ℚ̄_p`.

Reference: [Brinon and Conrad, *CMI Summer School notes on p-adic Hodge theory (preliminary
version)* (Theorem 4.4.13, p. 64)][brinon-conrad2009]. -/
lemma BdR.exists_eq_of_forall_smul_eq (hx : ∀ g : Γ, toGp g • x = x) :
    ∃ a : localFieldOf Γ, x = (a.val : BdR) :=
  (BdR.exists_sub_mem_of_smul_sub_mem Γ ⊥ fun g ↦ sub_eq_zero.mpr (hx g)).imp
    fun _ ↦ sub_eq_zero.mp

end New.Period
