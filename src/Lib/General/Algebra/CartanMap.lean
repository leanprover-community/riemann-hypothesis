module

import Mathlib.GroupTheory.Nilpotent
import TauCeti.RepresentationTheory.Induction.Artin.HigmanProjective
public import Lib.ClassField.GaloisCohomology.ContinuousCocycles

/-!
# Higman's criterion, dévissage and multiplicative functions on finite modules (Cartan map)

Tools that reduce a statement about finite `l`-power-torsion discrete `G`-modules to simple cases;
they serve the inequality of local duality (`Lib.ClassField.LocalDuality.DualityInequality`) and the
cocycle counts of `Lib.ClassField.GreenbergWiles.CocycleCounts`.

* `New.DiscreteModule.IsHigmanProjective`: Higman's criterion, some additive `τ` has `∑ g τ g⁻¹ = 1`
  over `G ⧸ Q`.
* `New.DiscreteModule.FiniteKilledFixedInj`: the module is finite, killed by `n` and fixed by `Q`,
  and `ρ z - m` is injective on it.
* `New.DiscreteModule.diagonalPermModule`: the functions `Y → A` with the diagonal action of `G`.
* `New.DiscreteModule.devissage_induction`: dévissage to modules killed by `l` and fixed by a normal
  subgroup `P`.
* `New.DiscreteModule.exists_open_sylow`: an open `P ≥ U` of index prime to `l` whose elements have
  an `l`-power power in `U`.
* `New.DiscreteModule.IsMultiplicative.eq_one_of_eq_one_on_isHigmanProjective`: on the finite
  modules killed by `l` and fixed by `U` with `ρ z - 1` injective, `z` central modulo `U`, a
  function with values in `ℚ≥0` that is multiplicative in short exact sequences is `1` as soon as it
  is `1` on the modules with Higman's property.

Notions from other files:
* `New.DiscreteModule R G`: an `R`-module with the discrete topology and a continuous `R`-linear
  action `ρ` of the topological group `G`.

## Relation to the literature

Known result: The Cartan map has finite cokernel. It is stated for multiplicative functions with
nonnegative rational values on finite modules killed by a prime on which one element, central modulo
the level, fixes no nonzero vector, with projectivity read as Higman's property. It is proved by
passing to `R[G ⧸ U]`-modules and applying `TauCeti.eq_one_of_multiplicative_of_eq_one_of_higman`.
Source: J.-P. Serre, Linear Representations of Finite Groups (1977), Thm 35; for the route by
induction from cyclic subgroups in the local Euler characteristic formula, Milne, Arithmetic Duality
Theorems, I 2.10-2.12.
-/

@[expose] public section

namespace New.DiscreteModule

open MulAction Equiv QuotientGroup Finset Finite Submonoid Function commutatorElement Subgroup
  Module.End Fintype

attribute [local instance low] Fintype.ofFinite

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]

/-! ### Finite modules, Higman's criterion and function modules -/

section SubgroupAction

variable (Q : Subgroup G)

/-- Higman's criterion for the discrete `G`-module `A` relative to a subgroup `Q` of finite index:
some additive `τ : A → A` has `∑ g τ g⁻¹ = 1`, summed over the chosen representatives `g.out` of the
cosets in `G ⧸ Q`. The map `τ` is not asked to commute with `Q`. If `Q` acts trivially on `A`, the
choice of representatives does not matter. -/
def IsHigmanProjective [Finite (G ⧸ Q)] (A : DiscreteModule R G) : Prop :=
  ∃ τ : A →+ A, ∀ a : A.V, ∑ g : G ⧸ Q, A.ρ g.out (τ (A.ρ g.out⁻¹ a)) = a

/-- The subgroup `Q` of `G` acts trivially on the discrete `G`-module `A`. -/
abbrev TrivialOn (A : DiscreteModule R G) : Prop := ∀ g ∈ Q, ∀ m : A.V, A.ρ g m = m

end SubgroupAction

/-- For a discrete `G`-module `A` and a finite set `Y` with an action of a discrete group `Δ`, the
`G × Δ`-module of functions `f : Y → A`, with `((g, δ) f) x = g (f (δ⁻¹ x))`. -/
abbrev permModule (A : DiscreteModule R G) {Δ : Type} [Group Δ] [TopologicalSpace Δ]
    [DiscreteTopology Δ] (Y : Type) [Finite Y] [MulAction Δ Y] : DiscreteModule R (G × Δ) :=
  of (V := Y → A)
    { toFun g := LinearMap.pi fun x : Y ↦ A.ρ g.1 ∘ₗ LinearMap.proj (g.2⁻¹ • x)
      map_one' := by aesop
      map_mul' := by aesop (add simp mul_smul) }

/-- The discrete `G`-module `A` is finite and killed by `n`, the subgroup `Q` acts trivially on it,
and `ρ z - m` is injective on it. -/
structure FiniteKilledFixedInj (n : ℕ) (Q : Subgroup G) (z : G) (m : ℕ) (A : DiscreteModule R G) :
    Prop where
  /-- The module is finite. -/
  finite : Finite A
  /-- The module is killed by `n`. -/
  nsmul_eq_zero : ∀ a : A, n • a = 0
  /-- The subgroup `Q` acts trivially. -/
  trivialOn : A.TrivialOn Q
  /-- The endomorphism `ρ z - m` is injective. -/
  injective : Injective ⇑(A.ρ z - m)

section FiniteKilledFixedInj
variable {n : ℕ} {Q : Subgroup G} {z : G} {m : ℕ}

/-- Being finite, killed by `n`, fixed by `Q` and with `ρ z - m` injective passes from the middle
term `B` of a short exact sequence `0 → A → B → M → 0` to `A`. -/
lemma FiniteKilledFixedInj.left_of_isShortExact {A B M : DiscreteModule R G} {ι : A.Hom B}
    {π : B.Hom M} (h_exact : IsShortExact ι π) (hB : B.FiniteKilledFixedInj n Q z m) :
    A.FiniteKilledFixedInj n Q z m := by
  -- test the properties of `A` after the injective `ι`
  obtain ⟨h_fin, h_killed, h_triv, h_inj⟩ := hB
  obtain ⟨ι_inj, -, -⟩ := h_exact
  refine ⟨of_injective ι ι_inj, fun a ↦ ι_inj ?_, fun g hg a ↦ ι_inj ?_, fun a b hab ↦ ?_⟩
  · simp [h_killed]
  · simp [ι.isIntertwining, h_triv g hg]
  · refine ι_inj (h_inj (?_ : (B.ρ z - m) (ι a) = (B.ρ z - m) (ι b)))
    simpa [ι.isIntertwining] using congrArg ι hab

/-- Being finite, killed by `n`, fixed by `Q` and with `ρ z - m` injective passes from the middle
term `B` of a short exact sequence `0 → A → B → M → 0` to `M`. -/
lemma FiniteKilledFixedInj.right_of_isShortExact {A B M : DiscreteModule R G} {ι : A.Hom B}
    {π : B.Hom M} (h_exact : IsShortExact ι π) (hB : B.FiniteKilledFixedInj n Q z m) :
    M.FiniteKilledFixedInj n Q z m := by
  -- test the properties of `M` on the image of the surjective `π`
  obtain ⟨h_fin, h_killed, h_triv, h_inj⟩ := hB
  obtain ⟨-, -, π_surj⟩ := h_exact
  have hM : Finite M := of_surjective π π_surj
  refine ⟨hM, π_surj.forall.2 fun b ↦ ?_, fun g hg ↦ π_surj.forall.2 fun b ↦ ?_,
    injective_iff_surjective.2 (π_surj.forall.2 fun b ↦ ?_)⟩
  · rw [← map_nsmul, h_killed, map_zero]
  · rw [← π.isIntertwining, h_triv g hg]
  · -- on finite modules injective means surjective, which passes from `B` to `M`
    obtain ⟨c, rfl⟩ : ∃ c : B, (B.ρ z - m) c = b := injective_iff_surjective.1 h_inj b
    exact ⟨π c, by simp [← π.isIntertwining]⟩

end FiniteKilledFixedInj

/-- Let `Q` have finite index in `G`. If `A` is killed by an integer `n` prime to the index of `Q`,
then `A` satisfies Higman's criterion relative to `Q`. -/
lemma isHigmanProjective_of_coprime_index {n : ℕ} {Q : Subgroup G} [Finite (G ⧸ Q)]
    {A : DiscreteModule R G} (h_killed : ∀ a : A, n • a = 0) (h_coprime : n.Coprime Q.index) :
    A.IsHigmanProjective Q := by
  -- with `a * n + b * [G : Q] = 1`, take `b` times the identity; `n` kills `A`
  obtain ⟨a, b, bezout⟩ : ∃ a b : ℤ, a * n + b * Q.index = 1 := h_coprime.isCoprime
  refine ⟨b • AddMonoidHom.id A, fun x ↦ ?_⟩
  have h_smul : (a * n + b * Q.index) • x = x := by rw [bezout, one_smul]
  simpa [add_smul, mul_smul, h_killed, mul_comm b, Subgroup.index] using h_smul

/-- Let `Q` have finite index in `G`, and let `A` be finite, killed by `n` and fixed by `Q`, with
`ρ z - m` injective. If `n` is prime to the index of `Q`, then `A` satisfies Higman's criterion
relative to `Q`. -/
lemma FiniteKilledFixedInj.isHigmanProjective_of_coprime {n : ℕ} {Q : Subgroup G} [Finite (G ⧸ Q)]
    {z : G} {m : ℕ} {A : DiscreteModule R G} (hA : A.FiniteKilledFixedInj n Q z m)
    (h_coprime : n.Coprime Q.index) : A.IsHigmanProjective Q :=
  isHigmanProjective_of_coprime_index hA.nsmul_eq_zero h_coprime

/-! ### Dévissage and Sylow subgroups -/

/-- If `B` is a finite discrete `G`-module whose cardinality is divisible by a prime `l`, `Q` acts
trivially on `B`, and every element of a normal subgroup `P` has an `l`-power power in `Q`, then
`B` has a nonzero `G`-stable submodule fixed by `P` and killed by `l`. -/
private lemma exists_submodule_ne_bot_fixed_killed {l : ℕ} [hl : Fact l.Prime]
    {P Q : Subgroup G} [P.Normal] {B : DiscreteModule R G} [Finite B]
    (h_triv : B.TrivialOn Q) (h_pow : ∀ g ∈ P, ∃ i : ℕ, g ^ l ^ i ∈ Q) (h_dvd : l ∣ Nat.card B) :
    ∃ (W : Submodule R B) (_ : ∀ g : G, W ≤ W.comap (B.ρ g)),
      W ≠ ⊥ ∧ (∀ x ∈ W, l • x = 0) ∧ ∀ g ∈ P, ∀ x ∈ W, B.ρ g x = x := by
  -- `P` acts through an `l`-group, as `Q` acts trivially. So `l` divides the number of fixed
  -- vectors, and by Cauchy's theorem one of them, `b`, has order `l`.
  have h_image : IsPGroup l (P.map B.ρ.toHomUnits) := by
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨i, hi⟩ := h_pow g hg
    exact ⟨i, by simp [Subtype.ext_iff, Units.ext_iff, LinearMap.ext_iff, ← map_pow, h_triv _ hi]⟩
  have h_fixed : l ∣ Nat.card (FixedPoints.addSubgroup (P.map B.ρ.toHomUnits) B) :=
    ((h_image.card_modEq_card_fixedPoints B).dvd_iff dvd_rfl).1 h_dvd
  obtain ⟨⟨b, hb_fixed⟩, hb_order⟩ := exists_prime_addOrderOf_dvd_card' l h_fixed
  rw [AddSubgroup.addOrderOf_mk] at hb_order
  let W : Submodule R B := (B.restrictTo P).H0 ⊓ (l • LinearMap.id : B →ₗ[R] B).ker
  have mem_W {x : B} : x ∈ W ↔ (∀ g : P, B.ρ g x = x) ∧ l • x = 0 := Iff.rfl
  -- `W` is stable under `G` because `P` is normal.
  have hW_stable (g : G) : W ≤ W.comap (B.ρ g) := fun x hx ↦
    mem_W.2 ⟨B.ρ.le_comap_invariants P g (mem_W.1 hx).1, by simp [← map_nsmul, (mem_W.1 hx).2]⟩
  have hb_mem : b ∈ W :=
    mem_W.2 ⟨fun g ↦ hb_fixed ⟨_, P.mem_map_of_mem _ g.property⟩, by simp [← hb_order]⟩
  have hb_ne : b ≠ 0 := fun hb ↦ hl.out.ne_one (by rw [← hb_order, hb, addOrderOf_zero])
  exact ⟨W, hW_stable, W.ne_bot_iff.2 ⟨b, hb_mem, hb_ne⟩,
    fun x hx ↦ (mem_W.1 hx).2, fun g hg x hx ↦ (mem_W.1 hx).1 ⟨g, hg⟩⟩

/-- Dévissage. Let `l` be prime, `n = l ^ j`, and let `p` be a property of the modules that are
finite, killed by `n`, fixed by `Q` and on which `ρ z - m` is injective. Let `P` be a normal
subgroup each of whose elements `g` has a power `g ^ l ^ i` in `Q`. If `p` holds for the modules
that are also killed by `l` and fixed by `P`, and is stable under extensions, then it always
holds. -/
@[elab_as_elim]
lemma devissage_induction {l n : ℕ} [hl : Fact l.Prime] {z : G} {m j : ℕ} (hn : l ^ j = n)
    (P Q : Subgroup G) [P.Normal]
    {p : ∀ A : DiscreteModule R G, FiniteKilledFixedInj n Q z m A → Prop}
    (h_pow : ∀ g ∈ P, ∃ i : ℕ, g ^ l ^ i ∈ Q)
    (h_base : ∀ (A : DiscreteModule R G) (hA : FiniteKilledFixedInj n Q z m A),
      FiniteKilledFixedInj l P z m A → p A hA)
    (h_ext : ∀ {A B C : DiscreteModule R G} {ι : Hom A B} {π : Hom B C}
      (h_exact : IsShortExact ι π) (hB : FiniteKilledFixedInj n Q z m B),
      p A (hB.left_of_isShortExact h_exact) → p C (hB.right_of_isShortExact h_exact) → p B hB) :
    ∀ (B : DiscreteModule R G) (hB : FiniteKilledFixedInj n Q z m B), p B hB := by
  -- Induction on the length of `B`. If `B ≠ 0`, the submodule `W` of the vectors fixed by `P` and
  -- killed by `l` is not zero; `W` is a base case, `B ⧸ W` is shorter, and `B` is their extension.
  subst hn
  refine (wellFounded_lt.onFun (f := fun B : DiscreteModule R G ↦ Module.length R B)).fix ?_
  intro B ih ⟨h_fin, h_killed, h_triv, h_inj⟩
  have h_group : IsPGroup l (Multiplicative B) := fun x ↦ ⟨j, h_killed x⟩
  obtain h_one | h_dvd := h_group.card_eq_or_dvd
  · -- The zero module is a base case.
    have : Subsingleton B := card_le_one_iff_subsingleton.1 h_one.le
    exact h_base B _ ⟨h_fin, fun _ ↦ Subsingleton.elim .., fun _ _ _ ↦ Subsingleton.elim .., h_inj⟩
  obtain ⟨W, hW_stable, hW_ne, hW_killed, hW_fixed⟩ :=
    exists_submodule_ne_bot_fixed_killed h_triv h_pow h_dvd
  have hW_base : (B.submodule W hW_stable).FiniteKilledFixedInj l P z m :=
    ⟨inferInstance, fun x ↦ Subtype.ext (hW_killed x x.property),
      fun g hg x ↦ Subtype.ext (hW_fixed g hg x x.property),
      fun x y hxy ↦ Subtype.ext (h_inj (by simpa using Subtype.ext_iff.1 hxy))⟩
  exact h_ext (B.isShortExact_submodule W hW_stable) _ (h_base _ _ hW_base)
    (ih _ (W.length_quotient_lt hW_ne) _)

/-- For a prime `l` and `U` open normal in a compact group there is an open subgroup `P ≥ U` of
index prime to `l` each of whose elements `g` has a power `g ^ l ^ k` in `U`. -/
lemma exists_open_sylow (l : ℕ) [hl : Fact l.Prime] (U : OpenNormalSubgroup G)
    [IsTopologicalGroup G] [CompactSpace G] :
    ∃ P : OpenSubgroup G,
      (U : Subgroup G) ≤ P ∧ l.Coprime P.toSubgroup.index ∧ ∀ g ∈ P, ∃ k : ℕ, g ^ l ^ k ∈ U := by
  -- `P` is the preimage in `G` of a Sylow `l`-subgroup `T` of the finite quotient `G ⧸ U`; the
  -- image of `g ∈ P` lies in that `l`-group, so it is killed by a power of `l`.
  obtain ⟨T⟩ : Nonempty (Sylow l (G ⧸ (U : Subgroup G))) := Sylow.nonempty
  let P : Subgroup G := T.toSubgroup.comap (mk' (U : Subgroup G))
  have hU_le : (U : Subgroup G) ≤ P := le_comap_mk' (U : Subgroup G) T.toSubgroup
  refine ⟨⟨P, isOpen_mono hU_le U.toOpenSubgroup.isOpen⟩, hU_le, ?_, fun g hg ↦ ?_⟩
  · simp [P, T.not_dvd_index, T.index_comap, hl.out.coprime_iff_not_dvd]
  · obtain ⟨k, hk⟩ := T.isPGroup ⟨g, hg⟩
    exact ⟨k, (eq_one_iff _).1 (by simpa [Subtype.ext_iff] using hk)⟩

/-! ### Function modules and multiplicative functions -/

/-- Let `U` be open normal in `G`, let `S` be normal in `G ⧸ U` and let `Y` be a finite
`(G ⧸ U) ⧸ S`-set. The `G`-module of functions `f : Y → A` with the diagonal action
`(g f) y = g (f (g⁻¹ y))`, where `g` acts on `Y` through its image in `(G ⧸ U) ⧸ S`. -/
abbrev diagonalPermModule [IsTopologicalGroup G] (A : DiscreteModule R G)
    (U : OpenNormalSubgroup G) (S : Subgroup (G ⧸ (U : Subgroup G))) [S.Normal] (Y : Type)
    [Finite Y] [MulAction ((G ⧸ (U : Subgroup G)) ⧸ S) Y] : DiscreteModule R G :=
  letI : MulAction (G ⧸ (U : Subgroup G)) Y := compHom Y (mk' S)
  (A.permModule Y).restrictAlong ⟨(MonoidHom.id G).prod (mk' (U : Subgroup G)),
    Continuous.prodMk continuous_id continuous_mk⟩

/-- Let `l` be prime, `U` open normal in the compact group `G`, and suppose every commutator
`⁅z, g⁆` lies in `U`. Then `G ⧸ U` has a normal subgroup of order prime to `l` that contains the
image of some power `z ^ l ^ j`. -/
lemma exists_normal_pow_mem_not_dvd_card (l : ℕ) [hl : Fact l.Prime] (U : OpenNormalSubgroup G)
    {z : G} [IsTopologicalGroup G] [CompactSpace G] (hz_central : ∀ g : G, ⁅z, g⁆ ∈ U) :
    ∃ (S : Subgroup (G ⧸ (U : Subgroup G))) (j : ℕ),
      S.Normal ∧ (z : G ⧸ (U : Subgroup G)) ^ l ^ j ∈ S ∧ ¬l ∣ Nat.card S := by
  -- The image of `z` in `G ⧸ U` has order `l ^ j * n` with `n` prime to `l`. Its power `z ^ l ^ j`
  -- generates a central subgroup `S` of order `n`.
  obtain ⟨j, n, hn, h_order⟩ :
      ∃ j n : ℕ, ¬l ∣ n ∧ orderOf (z : G ⧸ (U : Subgroup G)) = l ^ j * n :=
    WfDvdMonoid.max_power_factor (orderOf_pos _).ne' hl.out
  let S : Subgroup (G ⧸ (U : Subgroup G)) := zpowers (z ^ l ^ j)
  have hS_card : Nat.card S = n := by
    simp [S, Fintype.card_zpowers, orderOf_pow, h_order, hl.out.pos]
  have hz : (z : G ⧸ (U : Subgroup G)) ∈ Subgroup.center (G ⧸ (U : Subgroup G)) :=
    (upperCentralSeriesStep_eq_comap_center (U : Subgroup G)).le hz_central
  exact ⟨S, j, normal_of_le_center (zpowers_le.2 (pow_mem hz _)), mem_zpowers _, by rwa [hS_card]⟩

/-- Let `l` be prime and let `A` be finite, killed by `l` and fixed by `U`, with `ρ z - 1`
injective. If `S` contains the image of a power `z ^ l ^ j`, the functions `Y → A` on a finite
`(G ⧸ U) ⧸ S`-set `Y`, with the diagonal action of `G`, have the same properties. -/
lemma FiniteKilledFixedInj.diagonalPermModule [IsTopologicalGroup G] {l : ℕ} [hl : Fact l.Prime]
    {U : OpenNormalSubgroup G} {z : G} {A : DiscreteModule R G}
    (hA : A.FiniteKilledFixedInj l U z 1) {S : Subgroup (G ⧸ (U : Subgroup G))} [S.Normal] {j : ℕ}
    (hz_mem : (z : G ⧸ (U : Subgroup G)) ^ l ^ j ∈ S) (Y : Type) [Finite Y]
    [MulAction ((G ⧸ (U : Subgroup G)) ⧸ S) Y] :
    (A.diagonalPermModule U S Y).FiniteKilledFixedInj l U z 1 := by
  obtain ⟨h_fin, h_killed, h_triv, h_inj⟩ := hA
  let B : DiscreteModule R G := A.diagonalPermModule U S Y
  refine ⟨Pi.finite, fun f ↦ funext fun y ↦ h_killed (f y), fun g hg f ↦ funext fun y ↦ ?_,
    (injective_iff_map_eq_zero _).2 fun f hf ↦ funext fun y ↦ ?_⟩
  · simpa [(eq_one_iff g).2 hg] using h_triv g hg (f y)
  · -- A function fixed by `z` is fixed by `z ^ l ^ j`, which acts trivially on `Y`.
    have hf_fixed : B.ρ z f = f := by simpa [B, sub_eq_zero] using hf
    have h_fixed : B.ρ (z ^ l ^ j) f = f := by simp [pow_apply_eq_iterate, iterate_fixed hf_fixed]
    have h_value : (A.ρ z ^ l ^ j) (f y) = f y := by
      simpa [B, (eq_one_iff _).2 hz_mem, compHom_smul_def] using congrFun h_fixed y
    -- As `l` kills `A`, `z ^ l ^ j - 1` acts as `(z - 1) ^ l ^ j`, which is injective.
    have frobenius (x : A) : (A.ρ z ^ l ^ j) x = ((A.ρ z - 1) ^ l ^ j) x + x := by
      simpa [h_killed] using LinearMap.congr_fun
        ((Commute.one_right (A.ρ z - 1)).add_pow_prime_pow_eq hl.out j) x
    exact iterate_injective h_inj (l ^ j) (a₂ := 0) (by simpa [frobenius] using h_value)

open scoped Classical in
/-- Let the prime `l` kill `A` and not divide the order of `S`. The functions `Y → A` on a finite
`(G ⧸ U) ⧸ S`-set `Y`, with the diagonal action of `G`, satisfy Higman's criterion relative to `U`
if some `a : Y → ZMod l` has `∑ g, a (g⁻¹ • y) = 1` for every `y`, the sum running over
`(G ⧸ U) ⧸ S`. -/
lemma isHigmanProjective_diagonalPermModule [IsTopologicalGroup G] [CompactSpace G] {l : ℕ}
    [Fact l.Prime] {U : OpenNormalSubgroup G} {A : DiscreteModule R G}
    (h_killed : ∀ x : A, l • x = 0) {S : Subgroup (G ⧸ (U : Subgroup G))} [S.Normal]
    (hS_card : ¬l ∣ Nat.card S) {Y : Type} [Finite Y] [MulAction ((G ⧸ (U : Subgroup G)) ⧸ S) Y]
    (a : Y → ZMod l) (h_sum : ∀ y : Y, ∑ g : (G ⧸ (U : Subgroup G)) ⧸ S, a (g⁻¹ • y) = 1) :
    (A.diagonalPermModule U S Y).IsHigmanProjective U := by
  -- Higman's map multiplies the value at `y` by `a y / #S`. In the sum of its conjugates over
  -- `G ⧸ U` each coset of `S` occurs `#S` times, so the sum is the trace of `a`, which is `1`.
  let : Module (ZMod l) A := AddCommGroup.zmodModule h_killed
  let : MulAction (G ⧸ (U : Subgroup G)) Y := compHom Y (mk' S)
  refine ⟨.pi fun y ↦ (a y / Nat.card S) • Pi.evalAddMonoidHom (fun _ ↦ A) y,
    fun f ↦ funext fun y ↦ ?_⟩
  have h_trace : ∑ g : G ⧸ (U : Subgroup G), a (g⁻¹ • y) = Nat.card S :=
    calc _ = ∑ p : ((G ⧸ (U : Subgroup G)) ⧸ S) × S, a (p.1⁻¹ • y) :=
          S.groupEquivQuotientProdSubgroup.sum_comp fun p ↦ a (p.1⁻¹ • y)
      _ = Nat.card S := by simp [sum_prod_type_right, h_sum y]
  have h_card_ne : (Nat.card S : ZMod l) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  simp [-Nat.card_eq_fintype_card, ZMod.map_smul, ← sum_smul, ← sum_div, h_trace, h_card_ne]

variable (R) in
open scoped Classical in
/-- Let `l` be prime, `U` open normal in the compact group `G`, and suppose every commutator
`⁅z, g⁆` lies in `U`. Then there is a normal subgroup `S` of `G ⧸ U` with the following property.
Let `A` be finite, killed by `l` and fixed by `U`, with `ρ z - 1` injective, and let `Y` be a finite
`(G ⧸ U) ⧸ S`-set. Then the module of functions `Y → A` with the diagonal action of `G` has the
same properties. It satisfies Higman's criterion relative to `U` if some `a : Y → ZMod l` has
`∑ g, a (g⁻¹ • y) = 1` for every `y`, the sum running over `(G ⧸ U) ⧸ S`. -/
lemma exists_diagonalPermModule_isHigmanProjective (l : ℕ) [Fact l.Prime] (U : OpenNormalSubgroup G)
    {z : G} [IsTopologicalGroup G] [CompactSpace G] (hz_central : ∀ g : G, ⁅z, g⁆ ∈ U) :
    ∃ (S : Subgroup (G ⧸ (U : Subgroup G))) (_hS : S.Normal),
      ∀ {A : DiscreteModule R G}, A.FiniteKilledFixedInj l U z 1 →
      ∀ (Y : Type) [Finite Y] [MulAction ((G ⧸ (U : Subgroup G)) ⧸ S) Y],
        (A.diagonalPermModule U S Y).FiniteKilledFixedInj l U z 1 ∧
        ∀ a : Y → ZMod l, (∀ y : Y, ∑ g : (G ⧸ (U : Subgroup G)) ⧸ S, a (g⁻¹ • y) = 1) →
          (A.diagonalPermModule U S Y).IsHigmanProjective U := by
  obtain ⟨S, j, hS, hz_mem, hS_card⟩ := exists_normal_pow_mem_not_dvd_card l U hz_central
  exact ⟨S, hS, fun hA Y _ _ ↦ ⟨hA.diagonalPermModule hz_mem Y,
    isHigmanProjective_diagonalPermModule hA.nsmul_eq_zero hS_card⟩⟩

/-- A function `φ` of the modules that are finite, killed by `n` and fixed by `Q`, with `ρ z - m`
injective, is multiplicative: `φ B = φ A * φ D` for every short exact `0 → A → B → D → 0` with `B`
of this kind. -/
def IsMultiplicative {n : ℕ} {Q : Subgroup G} {z : G} {m : ℕ}
    (φ : ∀ A : DiscreteModule R G, A.FiniteKilledFixedInj n Q z m → ℚ≥0) : Prop :=
  ∀ {A B D : DiscreteModule R G} {ι : A.Hom B} {π : B.Hom D} (h_exact : IsShortExact ι π)
    (hB : B.FiniteKilledFixedInj n Q z m),
    φ B hB = φ A (hB.left_of_isShortExact h_exact) * φ D (hB.right_of_isShortExact h_exact)

section QuotientBridge

open CategoryTheory
open scoped MonoidAlgebra

variable [IsTopologicalGroup G] (U : OpenNormalSubgroup G)

/-- View an `R[G ⧸ U]`-module as a discrete `G`-module over `R`, with `G` acting through the
quotient `G ⧸ U`. -/
private noncomputable def ofQuotientModule (M : ModuleCat.{0} R[G ⧸ (U : Subgroup G)]) :
    DiscreteModule R G :=
  letI : TopologicalSpace M := ⊥
  haveI : DiscreteTopology M := ⟨rfl⟩
  letI : Module R M := Module.compHom M (algebraMap R R[G ⧸ (U : Subgroup G)])
  have hsmul (g : G) (r : R) (m : M) :
      MonoidAlgebra.of R (G ⧸ (U : Subgroup G)) (g : G ⧸ (U : Subgroup G)) •
          (algebraMap R R[G ⧸ (U : Subgroup G)] r • m) =
        algebraMap R R[G ⧸ (U : Subgroup G)] r •
          (MonoidAlgebra.of R (G ⧸ (U : Subgroup G)) (g : G ⧸ (U : Subgroup G)) • m) := by
    rw [smul_smul, smul_smul, Algebra.commutes]
  of (V := M)
    { toFun g :=
        { toFun m := MonoidAlgebra.of R (G ⧸ (U : Subgroup G)) (g : G ⧸ (U : Subgroup G)) • m
          map_add' := smul_add _
          map_smul' := hsmul g }
      map_one' := by
        ext m
        show MonoidAlgebra.of R (G ⧸ (U : Subgroup G)) (1 : G ⧸ (U : Subgroup G)) • m = m
        rw [map_one, one_smul]
      map_mul' g h := by
        ext m
        show MonoidAlgebra.of R (G ⧸ (U : Subgroup G)) ((g : G ⧸ (U : Subgroup G)) * h) • m =
          MonoidAlgebra.of R (G ⧸ (U : Subgroup G)) (g : G ⧸ (U : Subgroup G)) •
            (MonoidAlgebra.of R (G ⧸ (U : Subgroup G)) (h : G ⧸ (U : Subgroup G)) • m)
        rw [map_mul, mul_smul] }
    (by
      rw [continuous_prod_of_discrete_right]
      intro m
      exact (continuous_of_discreteTopology (f := fun d : G ⧸ (U : Subgroup G) ↦
        MonoidAlgebra.of R (G ⧸ (U : Subgroup G)) d • m)).comp continuous_mk)

/-- An `R[G ⧸ U]`-linear map induces a morphism of the associated discrete `G`-modules. -/
private noncomputable def mapOfQuotientModule {M N : ModuleCat.{0} R[G ⧸ (U : Subgroup G)]}
    (f : M ⟶ N) : (ofQuotientModule U M).Hom (ofQuotientModule U N) :=
  { toFun := f
    map_add' := map_add f.hom
    map_smul' r (m : M) := map_smul f.hom (algebraMap R R[G ⧸ (U : Subgroup G)] r) m
    isIntertwining' g := LinearMap.ext fun (m : M) ↦
      map_smul f.hom (MonoidAlgebra.of R (G ⧸ (U : Subgroup G)) (g : G ⧸ (U : Subgroup G))) m }

/-- A finite `R[G ⧸ U]`-module killed by `l` on which `z` fixes no nonzero vector satisfies
`FiniteKilledFixedInj l U z 1` as a discrete `G`-module. -/
private lemma finiteKilledFixedInj_ofQuotientModule {l : ℕ} {z : G}
    (M : ModuleCat.{0} R[G ⧸ (U : Subgroup G)]) (h_fin : Finite M) (h_killed : ∀ m : M, l • m = 0)
    (hz : ∀ m : M, MonoidAlgebra.of R (G ⧸ (U : Subgroup G)) (z : G ⧸ (U : Subgroup G)) • m = m →
      m = 0) :
    (ofQuotientModule U M).FiniteKilledFixedInj l U z 1 :=
  ⟨h_fin, h_killed,
    fun g hg (m : M) ↦ by
      show MonoidAlgebra.of R (G ⧸ (U : Subgroup G)) (g : G ⧸ (U : Subgroup G)) • m = m
      rw [(eq_one_iff g).2 hg, map_one, one_smul],
    (injective_iff_map_eq_zero _).2 fun m hm ↦
      have hmz : (ofQuotientModule U M).ρ z m = m := by simpa [sub_eq_zero] using hm
      hz m hmz⟩

end QuotientBridge

open CategoryTheory in
open scoped MonoidAlgebra in
variable (R) in
/-- Let `l` be prime, `G` a compact topological group and `U` open normal, and let every commutator
`⁅z, g⁆` lie in `U`. Consider the discrete `G`-modules over `R` that are finite, killed by `l` and
fixed by `U`, with `ρ z - 1` injective, and let `φ`, with values in `ℚ≥0`, satisfy `φ B = φ A * φ D`
for every short exact `A → B → D` with `B` of this kind. If `φ B = 1` for every such `B` satisfying
Higman's criterion relative to `U`, that is some additive `τ : B → B` has `∑ g τ g⁻¹ = 1` summed
over representatives `g` of the cosets in `G ⧸ U`, then `φ A = 1` for every such `A`. This is a form
of the known result that the Cartan map has finite cokernel (Serre, Linear Representations of Finite
Groups, §16.1, Theorem 35). -/
lemma IsMultiplicative.eq_one_of_eq_one_on_isHigmanProjective (l : ℕ) [Fact l.Prime]
    (U : OpenNormalSubgroup G) {z : G} {A : DiscreteModule R G}
    (φ : ∀ A : DiscreteModule R G, A.FiniteKilledFixedInj l U z 1 → ℚ≥0)
    [IsTopologicalGroup G] [CompactSpace G] (hz_central : ∀ g : G, ⁅z, g⁆ ∈ U)
    (h_mul : IsMultiplicative φ) (hA : A.FiniteKilledFixedInj l U z 1)
    (h_higman : ∀ {B : DiscreteModule R G} (hB : B.FiniteKilledFixedInj l U z 1),
      B.IsHigmanProjective U → φ B hB = 1) :
    φ A hA = 1 := by
  classical
  let Δ : Type := G ⧸ (U : Subgroup G)
  let ψ (M : ModuleCat.{0} R[Δ]) : ℚ≥0 :=
    if h : (ofQuotientModule U M).FiniteKilledFixedInj l U z 1 then
      φ (ofQuotientModule U M) h
    else 1
  -- Transport `φ` to `R[Δ]`-modules and apply Tau Ceti's Cartan-map theorem.
  have hψ_mul : ∀ S : CategoryTheory.ShortComplex (ModuleCat.{0} R[Δ]), S.ShortExact →
      Finite S.X₂ → (∀ m : S.X₂, l • m = 0) →
      (∀ m : S.X₂, MonoidAlgebra.of R Δ (z : Δ) • m = m → m = 0) →
      ψ S.X₂ = ψ S.X₁ * ψ S.X₃ := by
    intro S hS h_fin h_killed hz
    have h₂ : (ofQuotientModule U S.X₂).FiniteKilledFixedInj l U z 1 :=
      finiteKilledFixedInj_ofQuotientModule U S.X₂ h_fin h_killed hz
    have h_exact : IsShortExact (mapOfQuotientModule U S.f) (mapOfQuotientModule U S.g) :=
      ⟨by exact hS.moduleCat_injective_f,
        by exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact,
        by exact hS.moduleCat_surjective_g⟩
    have h₁ := h₂.left_of_isShortExact h_exact
    have h₃ := h₂.right_of_isShortExact h_exact
    simp only [ψ, h₂, h₁, h₃, ↓reduceDIte]
    exact h_mul h_exact h₂
  have hψ_higman : ∀ P : ModuleCat.{0} R[Δ], Finite P → (∀ m : P, l • m = 0) →
      (∀ m : P, MonoidAlgebra.of R Δ (z : Δ) • m = m → m = 0) →
      TauCeti.IsHigmanProjective R Δ P → ψ P = 1 := by
    intro P h_fin h_killed hz h_proj
    obtain ⟨τ, hτ⟩ := (TauCeti.isHigmanProjective_iff R Δ P).1 h_proj
    have hP := finiteKilledFixedInj_ofQuotientModule U P h_fin h_killed hz
    simp only [ψ, hP, ↓reduceDIte]
    refine h_higman hP ⟨τ, fun (x : P) ↦ ?_⟩
    show ∑ g : Δ, MonoidAlgebra.of R Δ ((g.out : G) : Δ) •
      τ (MonoidAlgebra.of R Δ ((g.out⁻¹ : G) : Δ) • x) = x
    simpa using hτ x
  have hz_comm (g : Δ) : (z : Δ) * g = g * (z : Δ) := by
    have hz : (z : Δ) ∈ Subgroup.center Δ :=
      (upperCentralSeriesStep_eq_comap_center (U : Subgroup G)).le hz_central
    exact (Subgroup.mem_center_iff.1 hz g).symm
  -- Give `A` the `R[Δ]`-module structure from `A.ρ` and compare it with `ofQuotientModule`.
  let ρΔ : Δ →* Module.End R A :=
    QuotientGroup.lift (U : Subgroup G) A.ρ fun g hg ↦
      LinearMap.ext (hA.trivialOn g hg)
  let : Module R[Δ] A :=
    Module.compHom A (MonoidAlgebra.lift R (Module.End R A) Δ ρΔ).toRingHom
  let M : ModuleCat.{0} R[Δ] := ModuleCat.of R[Δ] A
  have hM_smul (g : G) (a : A) :
      MonoidAlgebra.of R Δ (g : Δ) • (a : M) = A.ρ g a := by
    change (MonoidAlgebra.lift R (Module.End R A) Δ ρΔ) (MonoidAlgebra.of R Δ (g : Δ)) a = A.ρ g a
    simp [ρΔ]
    rfl
  have hM_eq : ψ M = 1 := by
    have : Finite M := hA.finite
    refine TauCeti.eq_one_of_multiplicative_of_eq_one_of_higman hz_comm Fact.out ψ hψ_mul
      hψ_higman M hA.nsmul_eq_zero fun m hm ↦ ?_
    exact (injective_iff_map_eq_zero _).1 hA.injective m
      (sub_eq_zero.2 (by simpa [← hM_smul] using hm))
  -- `A` and `ofQuotientModule U M` are isomorphic discrete `G`-modules, so `φ` agrees on them.
  let Z : DiscreteModule R G := of (V := Unit) 1
  let u : A.Hom (ofQuotientModule U M) :=
    { toFun := id
      map_add' _ _ := rfl
      map_smul' r a := by
        change r • a = (MonoidAlgebra.lift R (Module.End R A) Δ ρΔ) (algebraMap R R[Δ] r) a
        simp
      isIntertwining' g := LinearMap.ext fun a ↦ (hM_smul g a).symm }
  have h_exact : IsShortExact (0 : Z.Hom A) u :=
    ⟨injective_of_subsingleton _, fun a ↦ by simp [u]; exact Iff.rfl, Function.surjective_id⟩
  have hM_fin : (ofQuotientModule U M).FiniteKilledFixedInj l U z 1 :=
    hA.right_of_isShortExact h_exact
  rw [h_mul h_exact hA, h_higman (hA.left_of_isShortExact h_exact) ⟨0, fun _ ↦ rfl⟩, one_mul]
  simpa [ψ, hM_fin] using hM_eq

end New.DiscreteModule
