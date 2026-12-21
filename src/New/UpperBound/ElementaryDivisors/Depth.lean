module

import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.DeepCost
public import New.UpperBound.ElementaryDivisors.TwistingData

/-!
# Few forms have only deep translates

Let `T` be a Frobenius cycle over a field `K` of characteristic `p`. The space
`New.FrobeniusCycle.deepForms` consists of the forms all of whose translates have only monomials of
depth at least `δ`. Reindexing the coefficients by Tau Ceti's exponents preserves the action
and depth. We can therefore use its dimension bound (`New.FrobeniusCycle.sum_finrank_deepForms_le`).
With `New.FrobeniusCycle.exists_originFunctions_factorization_det_dvd`, this yields the theorem
on elementary divisors, `New.FrobeniusCycle.elementary_divisors`.

Notions from other files:
* `New.FrobeniusCycle N W K`: a prime `p` with a power `P`, ring maps `embedding s : W → K` for the
  letters `s` in `ZMod N`, which are alternately even and odd, and a residue field of `W` with
  `q = P ^ N` elements.
* `New.FrobeniusCycle.deepIndicator`: the indicator of the variables `(b, s)` that are deep for `r`,
  that is, `s` is even and `r ≤ b`, or `s` is odd and `b < r`.
* `New.Exponents N k n`, `New.polyOfCoeffs`: the exponents of the monomials in the variables
  `(b, s)` of degree `n` in each letter, and the polynomial with given coefficients at them.
* `New.FrobeniusCycle.polyAction`: the action of `GL_k(W)` on polynomials in the variables `(b, s)`.

## Main definitions and results

* `New.FrobeniusCycle.sum_finrank_deepForms_le`: the dimensions of the spaces of forms all of whose
  translates have depth at least `1, 2, …, M` add up to at most `New.FrobeniusCycle.divisorConstant`
  times the number of exponents.

## Relation to the literature

See `New.UpperBound.ElementaryDivisors.DefectCount` for related work.
-/

@[expose] public section

noncomputable section

namespace New.FrobeniusCycle

open MvPolynomial Matrix Finset Finsupp IsLocalRing Fintype Ideal Module

variable {N k : ℕ} {W K : Type} [CommRing W] [IsLocalRing W] [Field K] (T : FrobeniusCycle N W K)

/-- The local deep indicator takes value one exactly on the deep variables of the Tau Ceti cycle. -/
private theorem deepIndicator_eq_ite_isDeep (r : ℕ) (v : Fin k × ZMod N) :
    T.deepIndicator r v = if T.toTauCeti.IsDeep r v then 1 else 0 := by
  simp only [deepIndicator, TauCeti.FrobeniusCycle.isDeep_iff, toTauCeti]
  cases h_even : T.isEven v.2 <;> by_cases hr : r ≤ (v.1 : ℕ) <;> simp [hr]

variable [NeZero N]

/-- Grouping the exponents by letter identifies the two coefficient spaces. -/
private def exponentEquiv (N k n : ℕ) [NeZero N] :
    TauCeti.FrobeniusCycle.Exponent N k n ≃ Exponents N k n :=
  Equiv.symm
    { toFun := fun β ↦ ⟨exponentOf β, fun s ↦ by
        have hmem := (mem_finsuppAntidiag'.mp (β s).property).1
        simpa [exponentOf, Finsupp.sum_fintype] using hmem⟩
      invFun := fun γ ↦ fun s ↦
        ⟨Finsupp.equivFunOnFinite.symm (fun b : Fin k ↦ γ.val (b, s)),
          by
            rw [mem_finsuppAntidiag']
            refine ⟨?_, by simp⟩
            simpa [Finsupp.sum_fintype] using γ.property s⟩
      left_inv := fun β ↦ by
        ext s b
        simp [exponentOf]
      right_inv := fun γ ↦ by
        ext x
        simp [exponentOf] }

/-- Reindexing coefficients intertwines the letter actions and preserves depth, so it embeds
each space of deep forms into the corresponding space for the Tau Ceti cycle. -/
private lemma finrank_deepForms_le (n r τ : ℕ) :
    finrank K (T.deepForms k n r τ) ≤ finrank K (T.toTauCeti.deepForms k n r τ) := by
  classical
  let e := (exponentEquiv N k n).symm
  let cycle := T.toTauCeti
  let reindex := LinearMap.funLeft K K e.symm
  have hinj : Function.Injective reindex := fun _ _ h ↦ funext fun β ↦ by
    simpa [reindex] using congrFun h (e β)
  suffices h : ∀ F ∈ T.deepForms k n r τ, reindex F ∈ cycle.deepForms k n r τ from
    (reindex.restrict h).finrank_le_finrank_of_injective (fun _ _ he ↦
      Subtype.ext (hinj (congrArg Subtype.val he)))
  intro F hF
  have hInd (v : Fin k × ZMod N) :
      T.deepIndicator r v = if cycle.IsDeep r v then 1 else 0 :=
    T.deepIndicator_eq_ite_isDeep r v
  have hcoe (β : Exponents N k n) : (e β).val = exponentOf β := rfl
  -- The coefficient of the form at `β` is the coefficient of its polynomial at `x ^ β`.
  have hcoeff (H : Exponents N k n → K) (β : Exponents N k n) :
      (polyOfCoeffs H).coeff (exponentOf β) = H β := by
    simp [polyOfCoeffs, coeff_monomial, exponentOf.injective.eq_iff]
  -- Each letter matrix takes the coefficient of the same transformed monomial.
  have hvec (g : GL (Fin k) W) (H : Exponents N k n → K) (β : Exponents N k n) :
      (T.letterRep n g *ᵥ H) β = (cycle.letterRep n g *ᵥ (H ∘ e.symm)) (e β) := by
    refine Fintype.sum_equiv e _ _ fun γ ↦ ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    apply congrArg (· * H γ)
    have hsingle : polyOfCoeffs (R := K) (Pi.single γ 1) = monomial (exponentOf γ) 1 := by
      simp [polyOfCoeffs, Pi.single_apply, apply_ite]
    rw [TauCeti.FrobeniusCycle.letterRep_apply, hcoe, hcoe, T.twistedAction_toTauCeti,
      ← hsingle, T.polyAction_polyOfCoeffs, hcoeff]
    simp
  -- Depth is the degree in the deep variables, for either description of them.
  have hdepth (β : Exponents N k n) :
      T.depth k n r β = cycle.depth r (exponentOf β) := by
    rw [depth, TauCeti.FrobeniusCycle.depth_apply, Finsupp.weight_apply]
    refine Finsupp.sum_congr (fun v _ ↦ ?_)
    simp only [hInd]
    split_ifs <;> simp
  -- The constant labelling has the whole of `GL_k` as its Levi subgroup.
  have hlevi (g : GL (Fin k) W) : g ∈ levi W (0 : Fin k → ℕ) := by
    simp [levi, Subgroup.copy]
  change F ∘ e.symm ∈ cycle.deepForms k n r τ
  rw [TauCeti.FrobeniusCycle.mem_deepForms_iff]
  intro g γ
  obtain ⟨β, rfl⟩ := e.surjective γ
  rw [hcoe, ← hdepth, ← hvec]
  have hmem : ∀ g ∈ levi W (0 : Fin k → ℕ), ∀ β,
      T.depth k n r β < τ → (T.letterRep n g *ᵥ F) β = 0 := by
    simpa [deepForms, translatesIn, Ideal.mem_bot] using hF
  exact hmem g (hlevi g) β

end New.FrobeniusCycle

/-! ## Dimension counts for forms of large depth -/

section DepthCount

open Finset Module Finsupp Nat

/-- The number `N n (P ^ (-2 r) + r ^ 2 / (k P))`, for `N` letters, `k` variables and degree `n` in
each letter, the prime power `P = T.P`, and the index `r` at which deep and shallow variables change
places. In `New.FrobeniusCycle.sum_finrank_deepForms_le`, over a field of characteristic `p` and for
`2 r ≤ k`, it bounds, up to the factor of the number of exponents, the sum of the dimensions of
the spaces of forms all of whose translates are deep. -/
def New.FrobeniusCycle.divisorConstant {N : ℕ} {W R : Type} [CommRing W] [IsLocalRing W]
    [CommRing R] (T : FrobeniusCycle N W R) (k n r : ℕ) : ℝ :=
  N * n * (1 / T.P ^ (2 * r) + r ^ 2 / (k * T.P))

/-- `T.divisorConstant k n r` depends on `T` only through `P`, so it is unchanged when the Frobenius
cycle is pushed forward along a ring map. -/
lemma New.FrobeniusCycle.divisorConstant_map {N : ℕ} {W R R' : Type} [CommRing W] [IsLocalRing W]
    [CommRing R] [CommRing R'] (f : R →+* R') (T : FrobeniusCycle N W R) (k n r : ℕ) :
    (T.map f).divisorConstant k n r = T.divisorConstant k n r :=
  rfl

variable {N k : ℕ} [NeZero N] {W K : Type} [CommRing W] [IsLocalRing W] [Field K]

/-- Let `K` have characteristic `p` and `2 r ≤ k`. For every `M` the dimensions of the spaces
`T.deepForms k n r δ` for `1 ≤ δ ≤ M` add up to at most `T.divisorConstant k n r = N n (P ^ (-2
r) + r ^ 2 / (k P))` times the number of `N`-tuples of monomials of degree `n` in `k` variables. -/
lemma New.FrobeniusCycle.sum_finrank_deepForms_le (T : FrobeniusCycle N W K) [CharP K T.p] (n : ℕ)
    {r : ℕ} (hk : 2 * r ≤ k) (M : ℕ) :
    (∑ d ∈ range M, finrank K (T.deepForms k n r (d + 1)) : ℝ) ≤
      T.divisorConstant k n r * Fintype.card (Monomials (Fin k) n) ^ N := by
  have hcard : Fintype.card (TauCeti.FrobeniusCycle.Exponent N k n) =
      Fintype.card (Monomials (Fin k) n) ^ N := by
    rw [Fintype.card_congr (exponentEquiv N k n)]
    simp
  refine le_trans ?_ (show (∑ d ∈ range M, finrank K (T.toTauCeti.deepForms k n r (d + 1)) : ℝ) ≤
      T.divisorConstant k n r * Fintype.card (Monomials (Fin k) n) ^ N from ?_)
  · exact Finset.sum_le_sum fun d _ ↦ Nat.cast_le.mpr (T.finrank_deepForms_le n r (d + 1))
  · simpa [hcard, divisorConstant, TauCeti.FrobeniusCycle.divisorConstant_def,
      TauCeti.FrobeniusCycle.P_def, toTauCeti] using T.toTauCeti.sum_finrank_deepForms_le n hk M

end DepthCount

end
