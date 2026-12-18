module

public import TauCeti.Algebra.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import Mathlib.Topology.Separation.Connected
public import Lib.ClassField.GaloisCohomology.ContinuousCocycles
public import Lib.General.Topology
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.Algebra.Module.CharacterModule
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Dual

/-!
# ℚ/ℤ, characters of profinite groups, and extension of homomorphisms

`New.QZ` is `ℚ/ℤ` with the discrete topology, and a character of a profinite group `G`
(`New.QZChar G`) is a continuous homomorphism `G → ℚ/ℤ`. The file first proves elementary facts:
the exponential embedding of `ℚ/ℤ` into `ℂˣ`, the embedding of `ZMod n` into `ℚ/ℤ`, extension of
homomorphisms into divisible groups, and equality of the orders of a finite abelian group and its
dual. It then shows that characters separate points of the topological abelianisation of `G`, and
that additive maps from characters to `ℚ/ℤ` are evaluations at its points; these facts are used to
build Artin maps from their values on characters. `New.QZChar.abelianLift χ` denotes the map
induced by `χ` on the abelianisation, with values written multiplicatively.

## Main definitions and results

* `New.QZ.exists_extend`: for abelian groups, homomorphisms to a divisible group extend along any
  homomorphism whose kernel they kill.
* `New.exists_zmod_log_of_dvd_orderOf`: logarithms modulo divisors of a cyclic generator’s order.
* `New.card_hom_QZ`: a finite abelian group and its dual have the same order.
* `New.QZChar.mem_of_forall_abelianLift`, `New.QZChar.abelianization_ext`: characters separate a
  point from a closed subgroup of the abelianisation, and hence separate points.
* `New.QZChar.exists_hom_abelianLift_eq`: every additive map from characters to `ℚ/ℤ` is evaluation
  at a point of the abelianisation, in a form that is multiplicative in a parameter.
* `New.QZChar.continuous_iff_forall_isOpen_ker_comp`: a homomorphism from a commutative group with
  continuous multiplication to the abelianisation is continuous exactly when its composite with each
  character has open kernel.
* `New.exists_monoidHom_extend`, deduced from `New.QZ.exists_extend`: a homomorphism
  `θ` from a commutative group into a divisible commutative group, trivial on the preimage of a
  subgroup `H` under a homomorphism `f` of commutative groups, factors through `f` by a homomorphism
  trivial on `H`.

Notions from other files:
* `New.Z1 ρ`: the continuous 1-cocycles of `ρ`, that is the continuous `f : G → M` with
  `f (g h) = f g + ρ g (f h)`; `New.QZChar G` is the case of the trivial action on `ℚ/ℤ`.
* `New.QZChar.toHom χ`: the character `χ` as a group homomorphism to `ℚ/ℤ` written
  multiplicatively; `New.QZChar.ker χ` is its kernel.
-/

@[expose] public section

noncomputable section

/-! ## ℚ/ℤ, embeddings of ZMod n and duals of finite abelian groups -/

section RatModInt

open Nat Function QuotientAddGroup AddCircle CharacterModule ZMod NeZero AddMonoidHom AddMonoid

variable {n : ℕ} {G A B W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup W]

namespace New.QZ

/-- Every element of `ℚ/ℤ` has finite order. -/
lemma isAddTorsion : IsAddTorsion QZ :=
  AddCircle.isAddTorsion_rat (p := (1 : ℚ))

/-- Every element of `ℚ/ℤ` is the class of a rational number. -/
lemma mk_surjective : Surjective mk := mk'_surjective (AddSubgroup.zmultiples 1)

/-- The group homomorphism from `ℚ/ℤ`, written multiplicatively, to `ℂˣ` sending the class of `x`
to `exp (2 π i x)`. -/
def expUnit : Multiplicative QZ →* ℂˣ :=
  TauCeti.expCircle.toMonoidHom.toHomUnits

/-- An element `a` of `Multiplicative QZ` satisfies `expUnit a = 1` if and only if `a = 1`. -/
lemma expUnit_eq_one_iff {a : Multiplicative QZ} : expUnit a = 1 ↔ a = 1 :=
  Units.ext_iff.trans (TauCeti.expCircle_eq_one_iff (x := a.toAdd))

/-- Let `A`, `B` and `W` be abelian groups with `W` divisible and `f : A →+ B` a homomorphism, not
necessarily injective. Every homomorphism `u : A →+ W` that kills the kernel of `f` is equal to
`v ∘ f` for some homomorphism `v : B →+ W`. -/
lemma exists_extend [hW : DivisibleBy W ℤ] (f : A →+ B) (u : A →+ W) (h_ker : f.ker ≤ u.ker) :
    ∃ v : B →+ W, ∀ a : A, v (f a) = u a :=
  let ⟨div, _, hdiv⟩ := hW
  have : IsDivisibleBy W ℤ := ⟨fun a _ hn ↦ ⟨div a _, hdiv a hn⟩⟩
  let ⟨v, hv⟩ := (f.exists_comp_eq_iff_ker_le_ker_of_isDivisibleBy u).2 h_ker
  ⟨v, DFunLike.congr_fun hv⟩

/-- An element of an abelian group that is killed by every homomorphism to `ℚ/ℤ` is zero. -/
lemma eq_zero_of_forall_hom_eq_zero {a : A} (h_eval : ∀ u : A →+ QZ, u a = 0) : a = 0 :=
  eq_zero_of_character_apply h_eval

/-! ### The embedding of `ZMod n` -/

/-- The additive homomorphism `ℤ/n → ℚ/ℤ` sending the class of `k` to the class
of `k / n`. For `n = 0`, this is the zero homomorphism. -/
def ofZMod (n : ℕ) : ZMod n →+ QZ := ZMod.toRatAddCircle n

/-- The map `ofZMod n` sends a residue `b` to the class in `ℚ/ℤ` of `b.val / n`.
For `n ≠ 0`, `b.val` is the representative of `b` below `n`. -/
lemma ofZMod_apply (b : ZMod n) : ofZMod n b = mk (b.val / n) :=
  ZMod.toRatAddCircle_apply n b

variable [NeZero n]

/-- The canonical embedding `ofZMod n : ZMod n →+ QZ` is injective. -/
@[simp]
lemma ofZMod_injective : Injective (ofZMod n) :=
  ZMod.toRatAddCircle_injective n

/-- An element of `ℚ/ℤ` killed by `n` is in the image of the embedding `ofZMod n` of `ℤ/n`. -/
lemma exists_ofZMod {a : QZ} (ha : n • a = 0) : ∃ b : ZMod n, ofZMod n b = a :=
  ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero n ha

/-- If `A` is killed by `n`, composing with `New.QZ.ofZMod n` is a bijection from the
homomorphisms `A →+ ZMod n` to the homomorphisms `A →+ ℚ/ℤ`. -/
lemma bijective_ofZMod_comp (h_exp : ∀ a : A, n • a = 0) :
    Bijective ((ofZMod n).comp (M := A)) :=
  AddMonoidHom.compHom_bijective_of_forall_nsmul_eq_zero ofZMod_injective h_exp
    (fun _ ha ↦ exists_ofZMod ha)

end QZ

/-! ### Discrete logarithms for cyclic groups -/

open Multiplicative in
/-- If a group `G` is generated by `g` and `m` divides the order of `g`, there is a discrete
logarithm modulo `m`, a group homomorphism to `ℤ/m` that sends `g` to `1`. The group
may be infinite cyclic, in which case `orderOf g = 0`. -/
lemma exists_zmod_log_of_dvd_orderOf {G : Type*} [Group G] {m : ℕ} {g : G}
    (h_gen : ∀ x : G, x ∈ Subgroup.zpowers g) (h_dvd : m ∣ orderOf g) :
    ∃ log : G →* Multiplicative (ZMod m), log g = ofAdd 1 := by
  have h_order : orderOf (ofAdd (1 : ZMod m)) ∣ orderOf g := by simpa using h_dvd
  exact ⟨monoidHomOfForallMemZpowers h_gen h_order,
    monoidHomOfForallMemZpowers_apply_gen h_gen h_order⟩

variable (A)

/-! ### Duals of finite abelian groups -/

/-- An abelian group `A` has `Nat.card (A →+ ℚ/ℤ) = Nat.card A` (for infinite `A`, both sides are
`0`). -/
@[simp]
lemma card_hom_QZ : Nat.card (A →+ QZ) = Nat.card A :=
  TauCeti.natCard_characterModule A

/-- The `ℚ/ℤ`-character dual `A →+ QZ` of a finite abelian group `A` is finite. -/
instance [Finite A] : Finite (A →+ QZ) :=
  inferInstanceAs (Finite (CharacterModule A))

end New

end RatModInt

/-! ## Characters of a profinite group and its abelianisation -/

namespace New

open Nat Subgroup Fact QuotientGroup MonoidHom QZ DFunLike

variable {G C : Type*} [Group G] [CommGroup C] [TopologicalSpace G]

attribute [instance] isClosed_topologicalClosure

namespace QZChar

/-- The additive map sending a continuous 1-cocycle of `G` with values in `ℤ/n` (trivial action)
to the character `G → ℚ/ℤ` obtained by composing with the map `ofZMod n`, which is zero when
`n = 0`. -/
noncomputable abbrev ofZModCocycle (n : ℕ) :
    Z1 (Representation.trivial ℤ G (ZMod n)) →+ QZChar G :=
  pairMapZ1 (ContinuousMonoidHom.id G) (ofZMod n).toIntLinearMap

section Character

variable (χ : QZChar G)

/-- The kernel of a continuous `ℚ/ℤ`-character `χ : QZChar G` is open. -/
instance : Fact (toHom χ).ker.IsOpen :=
  ⟨(continuous_val χ).isOpen_preimage {0} (isOpen_discrete _)⟩

/-- The kernel of a character `χ : G → ℚ/ℤ` is open. -/
lemma isOpen_ker : (ker χ).IsOpen := out

/-- The index of the kernel annihilates every character value. -/
lemma toHom_pow_index_ker (g : G) : toHom χ g ^ (ker χ).index = 1 := by
  simpa using (ker χ).pow_index_mem g

end Character

/-- Every open-kernel homomorphism `G →* ℚ/ℤ` defines a continuous character in `QZChar G`. -/
private def ofOpenKerHom [SeparatelyContinuousMul G] :
    Additive (TauCeti.openKerHom G (Multiplicative (AddCircle (1 : ℚ)))) →+ QZChar G :=
  .mk' (fun ψ ↦ ⟨fun g ↦ (ψ.toMul.val g).toAdd, continuous_toAdd.comp
    (MonoidHom.continuous_of_isOpen_ker (F := Multiplicative QZ) ψ.toMul.val
      (TauCeti.mem_openKerHom.1 ψ.toMul.property)),
    fun g h ↦ congrArg Multiplicative.toAdd (map_mul _ g h)⟩) fun _ _ ↦ rfl

/-- Let `G` be a nonarchimedean group and `f : G →* C` a homomorphism to a commutative group
with closed kernel. If `σ` is not in the kernel, some continuous character of `G` vanishes on
the kernel but not at `σ`. -/
lemma exists_apply_ne_zero_of_notMem_ker [NonarchimedeanGroup G] (f : G →* C) (σ : G)
    (hf : IsClosed (f.ker : Set G)) (hσ : σ ∉ f.ker) :
    ∃ χ : QZChar G, (∀ g ∈ f.ker, χ.val g = 0) ∧ χ.val σ ≠ 0 := by
  obtain ⟨ψ, hψ_open, hψ_ker, hψ_ne⟩ := f.exists_isOpen_ker_apply_ne_one_of_notMem_ker σ hf hσ
  exact ⟨ofOpenKerHom (.ofMul ⟨ψ, TauCeti.mem_openKerHom.2 hψ_open⟩),
    fun g hg ↦ toAdd_eq_zero.2 (hψ_ker hg), toAdd_eq_zero.ne.2 hψ_ne⟩

variable [IsTopologicalGroup G]

/-- The lift of a character to `TopologicalAbelianization G` agrees with
`TauCeti.openKerHom.lift`. -/
private lemma abelianLift_ofOpenKerHom
    (ψ : TauCeti.openKerHom G (Multiplicative (AddCircle (1 : ℚ)))) :
    abelianLift (ofOpenKerHom (.ofMul ψ)) = TauCeti.openKerHom.lift ψ :=
  QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun g ↦ (TauCeti.openKerHom.lift_mk ψ g).symm)

/-- Evaluating the abelianized lift `abelianLift χ` at the class of `g` gives `ofAdd (χ g)`. -/
@[simp]
theorem abelianLift_mk (χ : QZChar G) (g : G) :
    abelianLift χ g = Multiplicative.ofAdd (χ.val g) := rfl

/-- The lift `abelianLift χ` of a continuous character `χ` to the abelianization is continuous. -/
@[fun_prop]
lemma continuous_abelianLift (χ : QZChar G) : Continuous (abelianLift χ) :=
  (continuous_val χ).quotient_lift _

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Every compact totally disconnected topological group `G` is nonarchimedean (has a basis of
open subgroups at `1`). -/
instance : NonarchimedeanGroup G where
  is_nonarchimedean :=
    TauCeti.IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace.is_nonarchimedean

/-! ### Duality for profinite groups -/

/-- Let `G` be profinite and `H` a closed subgroup of its topological abelianisation. An element
`σ` of the abelianisation lies in `H` if it is killed by every character `χ : G → ℚ/ℤ` that kills
`H`; here `abelianLift χ` is the map induced by `χ` on the abelianisation. -/
lemma mem_of_forall_abelianLift {H : Subgroup (TopologicalAbelianization G)}
    (hH : IsClosed H.carrier) (σ : TopologicalAbelianization G)
    (hσ : ∀ χ : QZChar G, (∀ g ∈ H, abelianLift χ g = 1) → abelianLift χ σ = 1) :
    σ ∈ H :=
  TauCeti.mem_of_forall_openKerHom_lift_eq_one hH fun ψ hHψ ↦
    abelianLift_ofOpenKerHom ψ ▸ hσ _ fun _ hg ↦ (abelianLift_ofOpenKerHom ψ).symm ▸ hHψ hg

/-- For a profinite group `G`, two elements of the topological abelianisation are equal if the
map `abelianLift χ` induced by each character `χ : G → ℚ/ℤ` takes the same value on them. -/
@[ext]
lemma abelianization_ext {g g' : TopologicalAbelianization G}
    (h_lift : ∀ χ : QZChar G, abelianLift χ g = abelianLift χ g') :
    g = g' :=
  TauCeti.eq_of_forall_openKerHom_lift_eq fun ψ ↦
    abelianLift_ofOpenKerHom ψ ▸ h_lift _

/-- The existence part of Pontryagin duality for a profinite group `G`: if `s` maps a group `X`
homomorphically to the additive maps from the characters of `G` to `ℚ/ℤ`, then some homomorphism
`f` from `X` to the topological abelianisation of `G` has `χ (f x) = s x χ` for all `χ` and `x`.
Here `abelianLift χ` is the map induced by `χ` on the abelianisation. -/
lemma exists_hom_abelianLift_eq {X : Type*} [Group X] (s : Additive X →+ QZChar G →+ QZ) :
    ∃ f : X →* TopologicalAbelianization G, ∀ (χ : QZChar G) (x : X),
      abelianLift χ (f x) = Multiplicative.ofAdd (s (Additive.ofMul x) χ) := by
  obtain ⟨f, hf, -⟩ := TauCeti.existsUnique_hom_openKerHom_lift_eq
    (.mk' (fun x : X ↦ ((s (.ofMul x)).comp ofOpenKerHom).toMultiplicativeRight) fun x y ↦
      MonoidHom.ext fun ψ ↦
        (congrArg Multiplicative.ofAdd (congrArg (· (ofOpenKerHom (.ofMul ψ)))
          (map_add s (.ofMul x) (.ofMul y)))).trans (ofAdd_add _ _))
  refine ⟨f, fun χ x ↦ ?_⟩
  have h := hf ⟨toHom χ, TauCeti.mem_openKerHom.2 (isOpen_ker χ)⟩ x
  rwa [← abelianLift_ofOpenKerHom] at h

/-- Let `G` be a profinite group and `C` a commutative group with continuous multiplication. A
homomorphism `f` from `C` to the topological abelianisation of `G` is continuous exactly when its
composite with the map `abelianLift χ` induced by each character `χ : G → ℚ/ℤ` has open kernel. -/
lemma continuous_iff_forall_isOpen_ker_comp [TopologicalSpace C] [ContinuousMul C]
    {f : C →* TopologicalAbelianization G} :
    Continuous f ↔ ∀ χ : QZChar G, ((abelianLift χ).comp f).ker.IsOpen :=
  f.continuous_iff_forall_isOpen_ker_comp_topologicalAbelianization.trans
    ⟨fun h χ ↦ (abelianLift_ofOpenKerHom ⟨toHom χ, TauCeti.mem_openKerHom.2 (isOpen_ker χ)⟩).symm ▸
      h _,
    fun h ψ ↦ abelianLift_ofOpenKerHom ψ ▸ h _⟩

end QZChar

end New

/-! ## Extension of homomorphisms into a divisible group -/

section ExtendCharacter

open QuotientGroup

/-- Let `A` and `G` be commutative groups, `C` a divisible commutative group, `f : A → G` a
homomorphism and `H` a subgroup of `G`. A homomorphism `θ : A → C` that is trivial at every `a` with
`f a ∈ H` factors as `χ ∘ f` for some homomorphism `χ : G → C` trivial on `H`. -/
lemma New.exists_monoidHom_extend {A G C : Type*} [CommGroup A] [CommGroup G] [CommGroup C]
    [d : DivisibleBy (Additive C) ℤ] (f : A →* G) (θ : A →* C) (H : Subgroup G)
    (h_triv : ∀ a : A, f a ∈ H → θ a = 1) :
    ∃ χ : G →* C, H ≤ χ.ker ∧ ∀ a : A, χ (f a) = θ a := by
  -- Extend `θ` from `A` to the quotient `G ⧸ H`, then pull it back to `G`.
  have h_ker : ((mk' H).comp f).ker ≤ θ.ker := fun a ha ↦ h_triv a ((eq_one_iff (f a)).1 ha)
  obtain ⟨v, hv⟩ : ∃ v : Additive (G ⧸ H) →+ Additive C,
      ∀ a : A, v (.ofMul (f a : G ⧸ H)) = .ofMul (θ a) :=
    QZ.exists_extend ((mk' H).comp f).toAdditive θ.toAdditive h_ker
  refine ⟨v.toMultiplicative.comp (mk' H), fun g hg ↦ ?_, hv⟩
  change v (.ofMul (g : G ⧸ H)) = 0
  rw [(eq_one_iff g).2 hg, ofMul_one, map_zero]

end ExtendCharacter

end
