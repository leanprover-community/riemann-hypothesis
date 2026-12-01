module

public import Lib.ClassField.GaloisCohomology.SelmerComplex
public import Lib.ClassField.GreenbergWiles.SelmerClasses

/-!
# Mapping fibre for the Greenberg–Wiles Selmer classes

We index the simple local conditions by the same places and complex conjugations as
`New.selmerH1`. Projection to the global class identifies the first homology of the
resulting fibre with that submodule of continuous H¹.
-/

@[expose] public section

noncomputable section

namespace New.selmerH1

open NumberField DiscreteModule

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]

/-- An occurrence of a restriction in the definition of `selmerH1`. -/
inductive LocalIndex (S P : Set (FinPlace K)) where
  | inertia (v : FinPlace K) (hv : v ∈ (S ∪ P)ᶜ) (B : ClosurePlace) (hB : IsPlaceOver B v)
  | decomp (v : FinPlace K) (hv : v ∈ S)
  | conjugation (c : Gal(Ω/K)) (hc : IsComplexConj c)

variable (M : DiscreteModule R Gal(Ω/K)) {S : Set (FinPlace K)}
  (A : FinPlace K → ClosurePlace)
  (L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → M))
  {P : Set (FinPlace K)}

/-- The subgroup on which to restrict at a local index. -/
def LocalIndex.group : LocalIndex S P → Subgroup Gal(Ω/K)
  | .inertia _ _ B _ => inertiaGroup Gal(Ω/K) B
  | .decomp v _ => decompGroup Gal(Ω/K) (A v)
  | .conjugation c _ => Subgroup.zpowers c

/-- Only the decomposition groups at primes in `S` admit a prescribed class condition.
The restrictions to inertia away from `S ∪ P` and to complex conjugations must vanish. -/
def LocalIndex.condition : (i : LocalIndex S P) → Submodule R ((M.restrictTo (i.group A)).H 1)
  | .inertia .. => ⊥
  | .decomp v _ => classCondition M (L v)
  | .conjugation .. => ⊥

variable (S) (P)

/-- The kernel of singular localization for these local conditions is the submodule of
Greenberg–Wiles Selmer classes in global H¹. -/
theorem ker_localization_eq :
    LinearMap.ker (M.subgroupSelmerData (LocalIndex.group (S := S) (P := P) A)
      (LocalIndex.condition (S := S) (P := P) M A L)).singularLocalization =
      selmerH1 M S A L P := by
  ext x
  rw [TauCeti.SelmerData.ker_singularLocalization, TauCeti.SelmerData.mem_selmerModule_iff]
  simp only [selmerH1, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    Submodule.mem_comap]
  constructor
  · intro h
    exact ⟨⟨fun v hv B hB ↦ h (.inertia v hv B hB), fun v hv ↦ h (.decomp v hv)⟩,
      fun c hc ↦ h (.conjugation c hc)⟩
  · rintro ⟨⟨hunr, hloc⟩, hconj⟩ i
    cases i with
    | inertia v hv B hB => exact hunr v hv B hB
    | decomp v hv => exact hloc v hv
    | conjugation c hc => exact hconj c hc

/-- The first cohomology of the full homogeneous Selmer complex is the Greenberg–Wiles
Selmer group. -/
def homologyEquivSelmerH1 :
    (M.arithmeticSelmerComplex (LocalIndex.group (S := S) (P := P) A)
      (LocalIndex.condition (S := S) (P := P) M A L)).homology 1 ≃ₗ[R] selmerH1 M S A L P :=
  (M.arithmeticSelmerComplexH1Equiv (LocalIndex.group (S := S) (P := P) A)
    (LocalIndex.condition (S := S) (P := P) M A L)).trans
    (LinearEquiv.ofEq _ _ (ker_localization_eq M S A L P))

attribute [local instance] DiscreteModule.fibreCoeffTopology

/-- The underlying global H¹ class is induced by projection to the global cochains. -/
@[simp]
theorem homologyEquivSelmerH1_apply_val
    (x : (M.arithmeticSelmerComplex (LocalIndex.group (S := S) (P := P) A)
      (LocalIndex.condition (S := S) (P := P) M A L)).homology 1) :
    (homologyEquivSelmerH1 M S A L P x).val =
      M.arithmeticH1Equiv (CochainComplex.TopCochainFibre.homologyEquiv M.arithmeticCochains 1
        (HomologicalComplex.homologyMap (M.arithmeticSelmerProjection
          (LocalIndex.group (S := S) (P := P) A)
          (LocalIndex.condition (S := S) (P := P) M A L)) 1 x)) :=
  M.arithmeticSelmerComplexH1Equiv_apply_val (LocalIndex.group (S := S) (P := P) A)
    (LocalIndex.condition (S := S) (P := P) M A L) x

end New.selmerH1
