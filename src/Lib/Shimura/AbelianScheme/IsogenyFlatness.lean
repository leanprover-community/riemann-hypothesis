module

import TauCeti.AlgebraicGeometry.GroupScheme.FaithfullyFlat
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.TensorProduct
public import Aesop.BuiltinRules
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
public import Lib.Shimura.AbelianScheme.Basic
import Lib.General.Geometry.PointsOfProperSchemes

/-!
# Isogenies: factorisation of homomorphisms, finiteness and flatness

Two facts on isogenies. Over an Artinian ring, a homomorphism that kills the kernel of an isogeny
factors through it. A quasi-finite surjective homomorphism of abelian schemes is an isogeny.

* `New.Variety.exists_isAdditive_comp_eq_of_isIsogeny`: over an Artinian ring, a homomorphism that
  kills the kernel of an isogeny `f`, tested on finite local algebras, factors through `f`.
* `New.Variety.isIsogeny_of_locallyQuasiFinite`: a locally quasi-finite surjective
  homomorphism of abelian schemes is finite and flat.

Notions from other files:
* `New.specOver`: The spectrum of an R-algebra B, as a scheme over Spec R.
* `New.IsAbelianScheme`: A commutative group scheme that is smooth and proper over the base, and on
  which multiplication by every m ≠ 0 is surjective.
* `New.IsIsogeny`: A homomorphism that is finite, flat and surjective.

## Relation to the literature

Known result: Factorisation through an isogeny, and quasi-finite surjective homomorphisms of abelian
schemes are finite flat. Here an abelian scheme means a smooth and proper commutative group scheme
on which multiplication by every m ≠ 0 is surjective. The first result is over an Artinian ring.
Source: B. Edixhoven, G. van der Geer, B. Moonen, Abelian Varieties (draft), ch. IV §3; The Stacks
project, Section 0BF9; EGA IV and S. Bosch, W. Lütkebohmert, M. Raynaud, Néron Models (1990)
7.3, 8.1.
-/

@[expose] public section

open CategoryTheory Category AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
  Algebra TensorProduct HasRingHomProperty MorphismProperty RingHom Module Flat LinearMap
  IsLocalRing Over CommRingCat Ideal Scheme Spec IsLocalization AtPrime AddMonObj

namespace New.Variety

/-- A morphism from `Spec S` (for `S` finite over an Artinian ring `k`) to an abelian scheme `C`
over `Spec k` is zero if it vanishes after base change to every finite local Noetherian
`k`-algebra. -/
private lemma eq_zero_of_forall_local_eq_zero {k : Type} [CommRing k] [IsArtinianRing k]
    {S : Type} [CommRing S] [Algebra k S] [Module.Finite k S]
    {C : Over (Spec (of k))} [IsAbelianScheme C] (u : specOver k S ⟶ C)
    (h_loc : ∀ (S' : Type) [CommRing S'] [IsLocalRing S'] [Algebra k S'] [Module.Finite k S']
      [IsNoetherianRing S'] (φ : specOver k S' ⟶ specOver k S), φ ≫ u = 0) :
    u = 0 := by
  -- The ideal `I` cutting out `u = 0` vanishes in each localisation at a maximal ideal.
  obtain ⟨I, -, hI⟩ := exists_ideal_le_ker_iff_factors ζ[C].left u.left
  have I_zero : I ≤ RingHom.ker (RingHom.id S) := by
    refine fun s hs ↦ eq_zero_of_localization s fun J _ ↦ ?_
    -- Over the Artinian ring `k` the localisation `S_J` is again finite, so `h_loc` applies.
    have J_fin : Module.Finite k (Localization.AtPrime J) := .of_quasiFinite
    have J_noeth : IsNoetherianRing (Localization.AtPrime J) := EssFiniteType.isNoetherianRing k _
    let φ : specOver k (Localization.AtPrime J) ⟶ specOver k S :=
      specOver.map { toRingHom := algebraMap S _, commutes' := fun _ ↦ rfl }
    exact (hI _).mpr (eq_zero_iff_factors_zero_section.mp (h_loc _ φ)) hs
  simpa [eq_zero_iff_factors_zero_section] using (hI (.id S)).mp I_zero

/-- Over an Artinian ring `k`, if `f : A ⟶ B` is an isogeny to an abelian scheme `B` and
`g : A ⟶ C` to an abelian scheme `C` kills every point of `ker f` with values in a finite local
Noetherian `k`-algebra, then `g` kills every `T`-valued point of `ker f`. -/
private lemma comp_eq_zero_of_comp_isIsogeny_eq_zero {k : Type} [CommRing k] [IsArtinianRing k]
    {A B C : Over (Spec (of k))} [AddObj A] [IsAbelianScheme B] [IsAbelianScheme C] (f : A ⟶ B)
    [f_isog : IsIsogeny f] (g : A ⟶ C)
    (h_loc : ∀ (S : Type) [CommRing S] [IsLocalRing S] [Algebra k S] [Module.Finite k S]
      [IsNoetherianRing S] (y : specOver k S ⟶ A), y ≫ f = 0 → y ≫ g = 0)
    {T : Over (Spec (of k))} (a : T ⟶ A) (ha : a ≫ f = 0) : a ≫ g = 0 := by
  -- The kernel of `f`: a closed subscheme `ι : Spec S ⟶ A` with `S` finite over `k`.
  obtain ⟨S, ι, S_fin, -, ι_closed, ι_ker, ι_lift⟩ :=
    exists_finite_kernel_ring (f := f) inferInstance
  -- `g` kills the kernel, since it kills every local point of `Spec S`.
  have g_ker : ι ≫ g = 0 := eq_zero_of_forall_local_eq_zero (ι ≫ g) fun S' _ _ _ _ _ φ ↦ by
    rw [← assoc]
    exact h_loc S' (φ ≫ ι) (by simp [ι_ker])
  obtain ⟨z, rfl⟩ := ι_lift a ha
  simp [g_ker]

/-- Let `A` be a commutative group scheme and `B`, `C` abelian schemes over an Artinian ring `k`.
Let `f : A ⟶ B` be an isogeny and `g : A ⟶ C` a homomorphism that kills every point of the
kernel of `f` with values in a finite local Noetherian `k`-algebra `S`. Then `g` factors through `f`
by a homomorphism.

This is a special case of [Edixhoven, van der Geer and Moonen, *Abelian Varieties*
(Chapter IV, (4.37))][edixhoven-vandergeer-moonen]. -/
lemma exists_isAdditive_comp_eq_of_isIsogeny {k : Type} [CommRing k] [IsArtinianRing k]
    {A B C : Over (Spec (of k))} [AddObj A] [IsAbelianScheme B] [IsAbelianScheme C] (f : A ⟶ B)
    [f_isog : IsIsogeny f] (g : A ⟶ C) [IsAdditive g]
    (h_loc : ∀ (S : Type) [CommRing S] [IsLocalRing S] [Algebra k S] [Module.Finite k S]
      [IsNoetherianRing S] (y : specOver k S ⟶ A), y ≫ f = 0 → y ≫ g = 0) :
    ∃ j : B ⟶ C, IsAdditive j ∧ f ≫ j = g := by
  -- Descend `g` along the fpqc cover `f`; the relation, the graph `a ≫ f = b`, is stable.
  have h_nat {T' T : Over (Spec (of k))} {a : T ⟶ A} {b : T ⟶ B} (t : T' ⟶ T) (h_ab : a ≫ f = b) :
      (t ≫ a) ≫ f = t ≫ b := by rw [assoc, h_ab]
  have h_sub {T : Over (Spec (of k))} {a a' : T ⟶ A} {b b' : T ⟶ B} (h_ab : a ≫ f = b)
      (h_ab' : a' ≫ f = b') : (a - a') ≫ f = b - b' := by rw [AddGrpObj.sub_comp, h_ab, h_ab']
  have h_cover : Presieve.singleton f.left ∈ Scheme.fpqcPrecoverage B.left := by simp
  obtain ⟨j, j_add, hj⟩ := exists_hom_of_rel g (fun a b ↦ a ≫ f = b) h_nat h_sub
    (fun a ha ↦ comp_eq_zero_of_comp_isIsogeny_eq_zero f g h_loc a ha)
    (.singleton f.left) h_cover fun Z a h_mem ↦ by cases h_mem; exact ⟨homMk (𝟙 _), rfl⟩
  -- Applied to the point `𝟙 A`, related to `f`, the factorisation gives `f ≫ j = g`.
  exact ⟨j, j_add, (hj A (𝟙 A) f (id_comp f)).trans (id_comp g)⟩

/-- Use the additive identity, addition, and negation as the operations of a group object
for the multiplicative group-scheme API. -/
private abbrev grpObjOfAddGrpObj {S : Scheme.{0}} (A : Over S) [AddGrpObj A] : GrpObj A where
  one := AddMonObj.zero
  mul := AddMonObj.add
  one_mul := AddMonObj.zero_add A
  mul_one := AddMonObj.add_zero A
  mul_assoc := AddMonObj.add_assoc A
  inv := AddGrpObj.neg
  left_inv := AddGrpObj.left_neg A
  right_inv := AddGrpObj.right_neg A

variable {R : Type} [CommRing R]

/-- A locally quasi-finite surjective homomorphism of abelian schemes over a commutative ring is
finite and flat, that is, an isogeny.

This generalizes [Edixhoven, van der Geer and Moonen, *Abelian Varieties*
(Chapter V, Proposition (5.2))][edixhoven-vandergeer-moonen]. -/
lemma isIsogeny_of_locallyQuasiFinite {A B : Over (Spec ⟨R⟩)} [IsAbelianScheme A]
    [IsAbelianScheme B] (f : A ⟶ B) [IsAdditive f]
    (hf_quasi : LocallyQuasiFinite f.left) (hf_surj : Surjective f.left) :
    IsIsogeny f := by
  have f_fin : IsFinite f.left := .of_isProper_of_locallyQuasiFinite f.left
  have h_comp : LocallyOfFinitePresentation (f.left ≫ B.hom) := by
    rw [f.w]
    infer_instance
  have f_pres : LocallyOfFinitePresentation f.left :=
    locallyOfFinitePresentation_of_comp f.left B.hom
  let : GrpObj A := grpObjOfAddGrpObj A
  let : GrpObj B := grpObjOfAddGrpObj B
  have h_mul : IsMonHom f := ⟨IsAddMonHom.zero_hom f, IsAddMonHom.add_hom f⟩
  have f_flat : Flat f.left := Over.Hom.flat_left_of_finite_of_surjective f
  exact .mk

end New.Variety
