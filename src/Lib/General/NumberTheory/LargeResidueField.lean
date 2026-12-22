module

import TauCeti.NumberTheory.Padics.AlgebraicClosure.LargeResidueField
public import Lib.General.NumberTheory.CoefficientRings

/-!
# Coefficient rings with a large residue field

Adjoining the roots of unity of order `ℓ ^ k - 1` to a finite extension of `ℚ_ℓ` multiplies the
degree by at most `k` and gives a residue field with at least `ℓ ^ k - 1` elements. The extension is
unramified, but this is not needed: the ramification index is at most the degree, which grows
linearly in `k`, while `ℓ ^ k` grows faster.

* `New.Selmer.frequently_lt_card_residueField`: beyond every coefficient ring there is one whose
  residue field is large compared with the ramification index, delegated to
  `TauCeti.PadicAlgCl.CoeffRing.frequently_lt_natCard_residueField`.

Notions from other files:
* `New.CoeffRing ℓ`: rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`, ordered
  by inclusion;
* `New.ThePrime ℓ`: the class saying that `ℓ` is prime.
-/

@[expose] public section

namespace New.Selmer

open IsDiscreteValuationRing IsLocalRing

variable (ℓ : ℕ) [ThePrime ℓ]

/-- For every natural number `c` and every coefficient ring, that is, the ring of integers of a
finite Galois extension of `ℚ_ℓ`, there is a coefficient ring containing it whose residue field has
more than `c · e + 1` elements, where `e`, the valuation of `ℓ`, is the ramification index of the
containing ring. -/
lemma frequently_lt_card_residueField (c : ℕ) :
    ∃ᶠ O : CoeffRing ℓ in Filter.atTop,
      c * addVal O (ℓ : ↑O) + 1 < Nat.card (ResidueField O) := by
  have h_eq : (⟨NormedField.valuation.integer.toSubsemiring, fun r : ℤ_[ℓ] ↦
      (norm_algebraMap' (PadicAlgCl ℓ) (r : ℚ_[ℓ])).trans_le r.property⟩ :
      Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ)) = TauCeti.PadicAlgCl.integerSubalgebra ℓ :=
    Subalgebra.ext fun _ ↦ TauCeti.PadicAlgCl.mem_integerSubalgebra_iff.symm
  refine Filter.frequently_atTop.2 fun O₀ ↦ ?_
  obtain ⟨O, hO_le, hO_lt⟩ := Filter.frequently_atTop.1
    (TauCeti.PadicAlgCl.CoeffRing.frequently_lt_natCard_residueField ℓ c 1)
    ⟨O₀.val, by simpa only [← h_eq] using O₀.property⟩
  exact ⟨⟨O.val, by simpa only [h_eq] using O.property⟩, hO_le, hO_lt⟩

end New.Selmer
