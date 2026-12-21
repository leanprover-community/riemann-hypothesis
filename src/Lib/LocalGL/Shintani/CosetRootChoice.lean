module

public import Mathlib.GroupTheory.SemidirectProduct
public import Lib.General.Groups.CharacterTheory
import Lib.GaloisRep.Hilbert90.TameActions
import TauCeti.RepresentationTheory.CharacterTable.InvariantExtension
public import TauCeti.GroupTheory.SemidirectProduct

/-!
# Root choices in a coset and extension of invariant characters

This file treats descent of class functions along a coset, as in Shintani descent. Given
`π : E →* Γ`, `σ ∈ Γ` and `j : G → E`, it defines root choices over `σ` and proves that
descent preserves inner products. It also proves the following for a
`Γ`-invariant irreducible character `Y` of `G` and a virtual character `Φ` of `G ⋊ Γ` with
|Γ|⟨Φ,Φ⟩ = ⟨Φ|G,Φ|G⟩+|Γ|−1 and ⟨Y,Φ|G⟩ = 1+|Γ|m for some m ∈ ℤ. Under these conditions, the
function equal to `Y` on `G` and to `Φ` off `G` is an irreducible character of `G ⋊ Γ`
(`New.IsIrreducibleChar.extend_semidirect`). Here `New.classInner` is the mean of `conj f * h`,
and `New.virtualChars` is the span of the characters.

## Main definitions and results

* `New.DescendsOnCoset`: the function `h` on `E` descends to `f` on `G` over the coset of `σ`:
  `h s = f γ` for every `s : E` with `π s = σ` and every `γ : G` with `s ^ orderOf σ = j γ`.
* `New.IsRootChoice`, `New.exists_isRootChoice`: a conjugation-equivariant choice, for each `γ`, of
  a root `r γ` over `σ` with `r γ ^ orderOf σ = j γ`, and its existence for the units of an algebra
  over a finite field with a semilinear Galois action.
* `New.IsRootChoice.index_mul_finMean_eq_classInner`: descent preserves inner products.

Notions from other files:
* `New.IsIrreducibleChar`: `f` is the character of a simple finite-dimensional complex
  representation.

## Relation to the literature

Known; see `Lib.LocalGL.Shintani.LiftingGreenCharacters` and `Lib.LocalGL.Green.CuspidalFunctions`
for sources.
-/

@[expose] public section

namespace New

section CosetRoots

open Finset Function Subgroup ComplexConjugate SemidirectProduct AddMonoidAlgebra
  ZMod

attribute [local instance low] Fintype.ofFinite

variable {E E' Γ G G' : Type*} [Group E] [Group E'] [Group Γ] [Group G] [Group G'] [Finite E]
  [Finite E'] [Finite G] [Finite G'] (π : E →* Γ) (σ : Γ)

/-- The function `h` on `E` descends to `f` on `G` over the coset of `σ`: `h s = f γ` for every
`s : E` with `π s = σ` and every `γ : G` with `s ^ orderOf σ = j γ`. -/
def DescendsOnCoset (j : G → E) (h : E → ℂ) (f : G → ℂ) : Prop :=
  ∀ (s : E) (γ : G), π s = σ → s ^ orderOf σ = j γ → h s = f γ

/-- j is injective and r(γ) is a conjugation-equivariant (ord σ)-th root of j(γ) over σ, such
that any x ∈ ker π conjugating one r(δ) to an r(γ) lies in j(G). -/
@[local grind]
structure IsRootChoice (j : G →* E) (r : G → E) where
  /-- The homomorphism `j` is injective. -/
  injective : Injective j
  /-- `r γ` lies over `σ`. -/
  map_apply (γ : G) : π (r γ) = σ
  /-- The power of `r γ` by the order of `σ` is `j γ`. -/
  pow_orderOf (γ : G) : r γ ^ orderOf σ = j γ
  /-- The choice of roots is equivariant for conjugation by `G`. -/
  map_conj (v γ : G) : r (v * γ * v⁻¹) = j v * r γ * (j v)⁻¹
  /-- An element of the kernel of `π` that conjugates a chosen root to a chosen root lies in the
  image of `j`. -/
  mem_range_of_conj (x : E) (γ δ : G) : π x = 1 → x * r δ * x⁻¹ = r γ → x ∈ j.range

variable {π σ} {j : G →* E} {r : G → E} {ρ : E' →* E} {h : E' → ℂ} {g : E → ℂ} {α : Γ →* MulAut G}
  {Y : G → ℂ}

/-! ### Semidirect products: existence of roots, extension of characters -/

/-- In the group algebra `k'[C]` of a finite commutative additive group `C` over a finite field
extension `k'/k`, every basis element `single c 1` is the twisted norm of length `orderOf σ` of a
unit under the coefficient action of `σ ∈ Gal(k'/k)`. -/
private lemma exists_twistedNorm_eq_single {k k' C : Type*} [Field k] [Field k'] [Algebra k k']
    [Finite k'] [AddCommGroup C] [Finite C] (σ : Gal(k'/k)) (c : C) :
    ∃ z : k'[C]ˣ,
      (↑((Units.map (mapAlgAut k C σ).toRingHom.toMonoidHom).twistedNorm (orderOf σ) z) : k'[C]) =
        single c (1 : k') := by
  let s : k'[C] →+* k'[C] := (mapAlgAut k C σ).toRingHom
  have h_tame : TauCeti.TameHilbert90.IsTameAtLevel s (orderOf σ) (algebraMap k' k'[C] 1) := by
    have h_semi : Semiconj (algebraMap k' k'[C]) σ s := by simp [s, Semiconj]
    refine (σ.isTameAtLevel_orderOf (isOfFinOrder_of_finite σ)).of_semiconj (algebraMap k' k'[C])
      (RingHom.ext fun x ↦ (h_semi x).symm) ?_
    -- `mapAlgAut_apply` is left out: it turns `s` into `mapAlgEquiv k C σ`, whose power simp
    -- does not evaluate
    ext <;> simp [s, ← AlgEquiv.coe_pow, ← map_pow, -mapAlgAut_apply]
  -- `IsTameAtLevel.exists_prod_range_pow_apply_eq`: a σ-fixed unit of the finite ring `k'[C]` is
  -- the norm of a unit
  obtain ⟨z, -, -, hz_norm⟩ := h_tame.exists_prod_range_pow_apply_eq
    (.inl (Module.finite_of_finite k'))
    ((of k' C).toHomUnits (.ofAdd c)).isUnit (by simp [s]) (one_dvd _)
  refine ⟨z, ?_⟩
  let sU := Units.map s.toMonoidHom
  have h := (Units.coeHom _).map_twistedNorm (τ := sU) (τ' := s.toMonoidHom)
    (fun _ ↦ rfl) (orderOf σ) z
  calc
    _ = (s : k'[C] →* k'[C]).twistedNorm (orderOf σ) (z : k'[C]) := h
    _ = ∏ i ∈ range (orderOf σ), (s ^ i) (z : k'[C]) :=
      MonoidHom.twistedNorm_ringHom_eq_prod_pow s _ _
    _ = _ := hz_norm.trans (by simp only [MonoidHom.coe_toHomUnits, of_apply, toAdd_ofAdd])

/-- Let `S` be an algebra over the finite field `k'`, let `σ ∈ Gal(k'/k)` act on `Sˣ` through a
`σ`-semilinear ring endomorphism `τ`, and let `j` embed the finite group `G` onto the units fixed by
`σ`. Then there is `r : G → Sˣ ⋊ Gal(k'/k)` such that (a) `r` is a root choice: each `r γ` lies over
`σ`, is an `(ord σ)`-th root of `j γ` and is compatible with conjugation, and any unit conjugating
some `r δ` to some `r γ` lies in `j(G)`; and (b) the unit part of `r γ` lies in every
`k'`-subalgebra that contains `j γ`. -/
theorem exists_isRootChoice {k k' S : Type*} [Field k] [Field k'] [Algebra k k'] [Ring S]
    [Finite k'] [Algebra k' S] {β : Gal(k'/k) →* MulAut Sˣ} {σ : Gal(k'/k)} (τ : S →+* S)
    (hβ : ∀ u : Sˣ, β σ u = τ u) (hτ : Semiconj (algebraMap k' S) σ τ) {j : G →* Sˣ}
    (hj : Injective j) (h_range : ∀ u : Sˣ, u ∈ j.range ↔ β σ u = u) :
    ∃ r : G → Sˣ ⋊[β] Gal(k'/k),
      -- (a)
      IsRootChoice rightHom σ (inl.comp j) r ∧
      -- (b)
      ∀ (B : Subalgebra k' S) (γ : G), ↑(j γ) ∈ B → ↑(r γ).left ∈ B := by
  -- Let R = k'[C], with C cyclic of order |G| and σ acting on the coefficients. A generator of C
  -- is the norm of a unit z of R. Evaluate the generator at j γ and put r γ = (z(γ), σ).
  let C : Type := ZMod (Nat.card G)
  let s : k'[C] →+* k'[C] := (mapAlgAut k C σ).toRingHom
  -- the evaluation map R → S that sends the generator to j γ; it turns σ on R into τ on S
  let ev (γ : G) : k'[C] →ₐ[k'] S := lift k' S C
    ⟨⟨fun c : Multiplicative C ↦ j (γ ^ c.toAdd.val), by simp⟩, by simp [C, val_add, pow_add]⟩
  have h_fix (γ : G) : β σ (j γ) = j γ := (h_range (j γ)).mp ⟨γ, rfl⟩
  have h_ev (γ : G) (z : k'[C]) : τ (ev γ z) = ev γ (s z) := by
    induction z using induction_linear with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | single c x =>
      have hs_single : s (single c x) = single c (σ x) := by simp [s]
      rw [hs_single]
      simp only [ev, lift_single, MonoidHom.coe_mk, OneHom.coe_mk, Algebra.smul_def,
        map_mul, hτ.eq, ← hβ, h_fix]
  -- The twisted norm of z is the generator of the cyclic group algebra.
  let sU := Units.map s.toMonoidHom
  obtain ⟨z, h_norm⟩ := exists_twistedNorm_eq_single σ (1 : C)
  -- Evaluation commutes with the action, so it carries this norm to j γ.
  have h_root (γ : G) : (⟨z.map ↑(ev γ), σ⟩ : Sˣ ⋊[β] Gal(k'/k)) ^ orderOf σ = inl (j γ) := by
    let ψ := Units.map (ev γ).toMonoidHom
    have hψ (u : k'[C]ˣ) : ψ (sU u) = (β σ).toMonoidHom (ψ u) :=
      Units.ext ((h_ev γ u).symm.trans (hβ (ψ u)).symm)
    rw [mk_eq_inl_mul_inr, TauCeti.inl_mul_inr_pow, pow_orderOf_eq_one, map_one, mul_one]
    apply congrArg inl
    change (β σ).toMonoidHom.twistedNorm (orderOf σ) (ψ z) = j γ
    rw [← MonoidHom.map_twistedNorm ψ hψ]
    apply Units.ext
    change ev γ (↑(sU.twistedNorm (orderOf σ) z) : k'[C]) = ↑(j γ)
    rw [h_norm]
    simp only [ev, lift_single, one_smul, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      val_one_eq_one_mod, pow_mod_natCard, pow_one]
  -- z(γ) is a polynomial in j γ, so it follows conjugation
  have h_conj {γ : G} (δ : G) (u : Sˣ) (h_eq : j γ = u * j δ * u⁻¹) :
      z.map ↑(ev γ) = u * z.map ↑(ev δ) * u⁻¹ := by
    simp [Units.ext_iff, ev, AddMonoidAlgebra.lift_apply, Finsupp.sum, h_eq, u.conj_pow, mul_sum,
      sum_mul]
  refine ⟨fun γ ↦ ⟨z.map ↑(ev γ), σ⟩,
    ⟨inl_injective.comp hj, fun γ ↦ rfl, h_root, fun v γ ↦ ?_, ?_⟩, fun B γ hγ ↦ ?_⟩
  · ext <;> simp [(h_range _).1, h_conj γ (j v)]
  · -- if u conjugates r δ to r γ, it conjugates j δ to j γ (take powers) and so z(δ) to z(γ);
    -- comparing with u z(δ) σ(u)⁻¹ = z(γ) gives σ(u) = u
    rintro ⟨u, _⟩ γ δ rfl h_conj_root
    have h_j : j γ = u * j δ * u⁻¹ := by
      -- `mk_eq_inl_mul_inr` is left out: it splits `r γ` into `inl _ * inr σ`, and the power of
      -- that product is not reduced
      simpa [h_root, -mk_eq_inl_mul_inr] using
        congrArg (fun x ↦ (x ^ orderOf σ).left) h_conj_root.symm
    have h_fixed : β σ u = u := by
      simpa [h_conj δ u h_j] using congrArg SemidirectProduct.left h_conj_root
    obtain ⟨a, ha⟩ : ∃ a : G, j a = u := (h_range u).mpr h_fixed
    exact ⟨a, congrArg inl ha⟩
  · simp [ev, AddMonoidAlgebra.lift_apply, Finsupp.sum, sum_mem, B.smul_mem, pow_mem hγ]

open scoped Classical in
/-- On a semidirect product `G ⋊ Γ`, take the function equal to `u` on `G` and to `w` off `G`. Its
mean is the mean of `w` plus the difference of the means of `u` and `w` over `G`, divided by
`|Γ|`. -/
@[simp]
lemma finMean_ite [Finite Γ] (u w : G ⋊[α] Γ → ℂ) :
    finMean (fun x : G ⋊[α] Γ ↦ if x.right = 1 then u x else w x) =
      finMean w +
        (finMean (fun g : G ↦ u (inl g)) - finMean (fun g : G ↦ w (inl g))) / Nat.card Γ := by
  -- The difference of the two sums is carried by the copy of G, and |G ⋊ Γ| = |G| |Γ|. The mean
  -- over `G ⋊ Γ` is moved to `G × Γ` (`↓`) before `finMean` is unfolded.
  simp [↓finMean_equiv equivProd.symm, finMean, ite_sub, ← sub_eq_iff_eq_add', ← sum_sub_distrib,
    field, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  rfl

/-- On virtual characters over `ℂ`, `TauCeti.ClassFunction.characterPairing` equals `classInner`. -/
private lemma characterPairing_eq_classInner {H : Type*} [Group H] [Fintype H]
    (f₁ f₂ : TauCeti.ClassFunction ℂ H)
    (hf₁ : (f₁ : H → ℂ) ∈ TauCeti.virtualCharacters ℂ H) :
    TauCeti.ClassFunction.characterPairing f₁ f₂ = classInner f₁.val f₂.val := by
  rw [TauCeti.ClassFunction.characterPairing_apply, classInner, finMean_eq, div_eq_inv_mul,
    Nat.card_eq_fintype_card]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv H) _ _ fun g ↦ by
    simp [TauCeti.conj_apply_of_mem_virtualCharacters hf₁]

open scoped Classical in
/-- Let Y be a Γ-invariant irreducible character of G, Φ a virtual character of G⋊Γ with
|Γ|⟨Φ,Φ⟩ = ⟨Φ|G,Φ|G⟩+|Γ|−1 and ⟨Y,Φ|G⟩ = 1+|Γ|m, m ∈ ℤ. Then the function equal to Y on G
and Φ off G is an irreducible character of G⋊Γ. -/
lemma IsIrreducibleChar.extend_semidirect [Finite Γ] (hY : IsIrreducibleChar Y)
    (h_stable : ∀ (σ : Γ) (g : G), Y (α σ g) = Y g)
    {Φ : G ⋊[α] Γ → ℂ} (hΦ : Φ ∈ virtualChars ℤ (G ⋊[α] Γ))
    (h_self : Nat.card Γ * classInner Φ Φ = classInner (Φ ∘ inl) (Φ ∘ inl) + (Nat.card Γ - 1))
    (m : ℤ) (h_pair : classInner Y (Φ ∘ inl) = 1 + Nat.card Γ * m) :
    IsIrreducibleChar fun x : G ⋊[α] Γ ↦ if x.right = 1 then Y x.left else Φ x := by
  -- Translate `Y` and `Φ` into Tau Ceti's `ClassFunction` and virtual-character API.
  have hY_mem : Y ∈ TauCeti.irreducibleCharacters ℂ G := by
    obtain ⟨V, hV, rfl⟩ := hY
    have : Representation.IsIrreducible V.ρ := (FDRep.simple_iff_isIrreducible V).1 hV
    exact TauCeti.character_mem_irreducibleCharacters V.ρ
  have hΦ_mem : Φ ∈ TauCeti.virtualCharacters ℂ (G ⋊[α] Γ) := by
    -- Both definitions generate virtual characters from the genuine characters over `ℤ`.
    have h_span : Submodule.span ℤ {f : (G ⋊[α] Γ) → ℂ | IsChar f} ≤
        (TauCeti.virtualCharacters ℂ (G ⋊[α] Γ)).toIntSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨V, rfl⟩
      exact TauCeti.character_mem_virtualCharacters V
    exact h_span hΦ
  let Y' : TauCeti.ClassFunction ℂ G :=
    ⟨Y, TauCeti.ClassFunction.mem_iff.2 hY.isChar.isClassFunction⟩
  let Θ : TauCeti.ClassFunction ℂ (G ⋊[α] Γ) :=
    ⟨Φ, TauCeti.ClassFunction.mem_iff.2 (isClassFunction_of_mem_virtualChars hΦ)⟩
  have hΘ_comap : (TauCeti.ClassFunction.comap inl Θ).val = Φ ∘ inl :=
    funext (TauCeti.ClassFunction.comap_apply inl Θ)
  have h_ext := TauCeti.mem_irreducibleCharacters_semidirectProduct_of_comp_inl_eq (Y := Y')
    hY_mem (fun s ↦ funext (h_stable s)) (Θ := Θ) hΦ_mem
    (by
      rw [characterPairing_eq_classInner Θ Θ hΦ_mem,
        characterPairing_eq_classInner _ _
          (TauCeti.ClassFunction.comap_mem_virtualCharacters inl hΦ_mem),
        hΘ_comap, add_sub_assoc]
      exact h_self)
    (m := m)
    (by
      rw [characterPairing_eq_classInner Y' _
        (TauCeti.irreducibleCharacters_subset_virtualCharacters hY_mem), hΘ_comap]
      exact h_pair)
    (χ := fun x : G ⋊[α] Γ ↦ if x.right = 1 then Y x.left else Φ x)
    (funext fun g ↦ by simp [Y']) (fun x hx ↦ ite_eq_right hx)
  -- Unpack Tau Ceti's irreducible character into an `FDRep` witness.
  obtain ⟨n, ρ, hρ, hchar⟩ := TauCeti.mem_irreducibleCharacters_iff.1 h_ext
  exact ⟨FDRep.of ρ, (FDRep.simple_iff_isIrreducible _).2 ((FDRep.of_ρ' ρ).symm ▸ hρ),
    funext fun x ↦ by rw [FDRep.character, FDRep.of_ρ']; exact congrFun hchar x⟩

namespace IsRootChoice

variable (R : IsRootChoice π σ j r)

include R

omit [Finite E] [Finite G] in
lemma apply_emb_eq_one (γ : G) : π (j γ) = 1 := by
  rw [← R.pow_orderOf γ, map_pow, R.map_apply, pow_orderOf_eq_one]

/-- For a choice of roots `r`, the image of `j` in the kernel of `π`. -/
private abbrev rangeInKer : Subgroup π.ker :=
  (j.codRestrict π.ker R.apply_emb_eq_one).range

/-- For a choice of roots `r`, the map `(x, γ) ↦ x r(γ) x⁻¹` from `(ker π ⧸ j(G)) × G` to the coset
of `σ`, with `x` the chosen representative of its class. -/
private noncomputable def conjRoot (z : (π.ker ⧸ R.rangeInKer) × G) : π ⁻¹' {σ} :=
  ⟨(z.fst.out : E) * r z.snd * (z.fst.out : E)⁻¹, by
    simp [π.mem_ker.mp z.fst.out.property, R.map_apply]⟩

omit [Finite E] [Finite G] in
/-- Equal chosen roots have equal powers in the injective image of `j`. -/
private lemma root_injective : Injective r :=
  fun a b h ↦ R.injective (by rw [← R.pow_orderOf a, ← R.pow_orderOf b, h])

omit [Finite E] [Finite G] in
/-- For a choice of roots, the coset of `σ` has as many elements as the kernel of `π`. -/
private lemma card_preimage_eq :
    Nat.card (π ⁻¹' {σ}) = Nat.card π.ker := by
  rw [← R.map_apply 1]
  exact Nat.card_congr (π.fiberEquivKer _)

omit [Finite E] [Finite G] in
/-- For a choice of roots, `IsRootChoice.conjRoot` is injective: conjugate roots differ by an
element of `R.rangeInKer` by `IsRootChoice.mem_range_of_conj`, and equal roots determine equal
elements of `G`. -/
private lemma injective_conjRoot : Injective R.conjRoot := by
  have h_ker (x : π.ker) : π x = 1 := π.mem_ker.mp x.property
  rintro ⟨y, δ⟩ ⟨x, γ⟩ hc
  have h_val : (R.conjRoot (x, γ) : E) = R.conjRoot (y, δ) := congrArg Subtype.val hc.symm
  have h_conj : (y.out⁻¹ * x.out : π.ker) * r γ * ((y.out⁻¹ * x.out : π.ker) : E)⁻¹ = r δ := by
    simpa [IsRootChoice.conjRoot, mul_assoc] using
      congrArg (fun t : E ↦ (y.out : E)⁻¹ * t * y.out) h_val
  obtain ⟨a, ha⟩ : ∃ a : G, j a = (y.out⁻¹ * x.out : π.ker) :=
    R.mem_range_of_conj (y.out⁻¹ * x.out : π.ker) δ γ (h_ker _) h_conj
  have h_coset : y.out⁻¹ * x.out ∈ R.rangeInKer := ⟨a, Subtype.ext ha⟩
  obtain rfl : y = x := y.out_equiv_out.mp (QuotientGroup.leftRel_apply.mpr h_coset)
  have h_root : r δ = r γ := by simpa [IsRootChoice.conjRoot] using hc
  rw [R.root_injective h_root]

omit [Finite G] in
/-- For a choice of roots, `IsRootChoice.conjRoot` is a bijection onto the coset of `σ`: it is
injective by `IsRootChoice.injective_conjRoot`, and both sides have `|ker π|` elements. -/
private lemma bijective_conjRoot : Bijective R.conjRoot := by
  let : Finite G := Finite.of_injective _ R.injective
  have h_card_le : Nat.card (π ⁻¹' {σ}) ≤ Nat.card ((π.ker ⧸ R.rangeInKer) × G) := by
    rw [R.card_preimage_eq, ← R.rangeInKer.index_mul_card, Nat.card_prod]
    exact mul_le_mul_right (Finite.card_range_le _) _
  exact R.injective_conjRoot.bijective_of_nat_card_le h_card_le

omit [Finite G] in
open scoped Classical in
/-- For a choice of roots `r`, let `h` and `g` descend on the coset of `σ` to `f` and `f'` and be
invariant under conjugation by the kernel of `π`. Then the index of the kernel times the mean of
`conj h * g` over `E`, taken as zero off the coset of `σ`, is the inner product of `f` and `f'`. -/
lemma index_mul_finMean_eq_classInner {h g : E → ℂ} {f f' : G → ℂ}
    (hh : DescendsOnCoset π σ j h f) (hg : DescendsOnCoset π σ j g f')
    (hh_conj : ∀ s x : E, π x = 1 → h (x * s * x⁻¹) = h s)
    (hg_conj : ∀ s x : E, π x = 1 → g (x * s * x⁻¹) = g s) :
    π.ker.index * finMean (fun s : E ↦ if π s = σ then conj (h s) * g s else 0) =
      classInner f f' := by
  let : Finite G := Finite.of_injective _ R.injective
  classical
  have h_index : (π.ker.index : ℂ) ≠ 0 := mod_cast index_ne_zero_of_finite
  calc
    _ = finMean (fun s : π ⁻¹' {σ} ↦ conj (h s) * g s) := by
      rw [finMean_eq, ← sum_filter, ← sum_subtype_eq_sum_filter, finMean_eq,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, R.card_preimage_eq,
        ← π.ker.index_mul_card, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ h_index]
      simp only [subtype_univ]
      congr 1
    _ = finMean (fun z : (π.ker ⧸ R.rangeInKer) × G ↦ conj (f z.2) * f' z.2) := by
      refine finMean_equiv (.ofBijective R.conjRoot R.bijective_conjRoot) fun ⟨x, γ⟩ ↦ ?_
      have hx := π.mem_ker.mp x.out.property
      change conj (h (R.conjRoot (x, γ))) * g (R.conjRoot (x, γ)) = _
      rw [IsRootChoice.conjRoot, hh_conj _ _ hx, hg_conj _ _ hx,
        hh (r γ) γ (R.map_apply γ) (R.pow_orderOf γ),
        hg (r γ) γ (R.map_apply γ) (R.pow_orderOf γ)]
    _ = _ := by
      rw [finMean_prod]
      change finMean (fun _ : π.ker ⧸ R.rangeInKer ↦ classInner f f') = _
      exact finMean_const _

end IsRootChoice

end CosetRoots

end New
