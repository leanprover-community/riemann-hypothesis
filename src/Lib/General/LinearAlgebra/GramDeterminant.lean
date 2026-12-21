module

import TauCeti.LinearAlgebra.Basis.SpanExtend
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Aesop.BuiltinRules
public import Lib.Speed

/-!
# Gram determinants

* `New.exists_extend_basis_of_span_eq_top`: an independent family is completed to a basis by members
  of a spanning set.
-/

@[expose] public section

open Module Submodule Real LinearMap Matrix Fintype NormedField InnerProductSpace

open scoped ComplexOrder

namespace New

section Basis

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- A linearly independent family `y` in a finite-dimensional space is completed to a basis by
finitely many members `z` of a given spanning set `S`. -/
lemma exists_extend_basis_of_span_eq_top {n : ℕ} {S : Set V} {y : Fin n → V}
    (hy : LinearIndependent F y) (hS : span F S = ⊤) :
    ∃ (n' : ℕ) (z : Fin n' → V),
      (∀ i : Fin n', z i ∈ S) ∧
      LinearIndependent F (Sum.elim y z) ∧
      finrank F V = n + n' := by
  obtain ⟨n', z, hz, h_indep, -, h_rank⟩ := hy.exists_sumElim_mem_of_span_eq_top hS
  exact ⟨n', z, hz, h_indep, by simpa only [Fintype.card_fin] using h_rank⟩

end Basis

end New
