module

public import Lib.General.NumberTheory.ImaginaryQuadraticField
import TauCeti.NumberTheory.LSeries.Quadratic.ZeroFreePrime

/-!
# Primes in a class whose quadratic twists have no zero in a box

Fix a reduced residue class `a` modulo `N` whose primes satisfy `d ≡ 7 mod 8` and `N.Coprime d`,
and a half-plane box `β ≤ re s`, `|im s| ≤ H` with `β > 1/2`. Tau Ceti bounds the number of
exceptional primes up to `x` by `O(x ^ (1 - (β - 1/2) / 18))`. Outside this set none of the twists
`L(s, ξ (·/d))`, for `ξ` modulo `N`, vanishes in the box.

Notions from Tau Ceti and from other files:
* `χ.legendreTwist d` (Tau Ceti's `DirichletCharacter.legendreTwist`) is the character `χ (·/d)`
  modulo `N * d`, for `χ` modulo `N` and a prime `d`.
* `New.entireL` is `L(s, χ)` for non-principal `χ`, and `DirichletCharacter.LFunctionTrivChar₁`
  for the principal character.
-/

@[expose] public section

open Asymptotics DirichletCharacter Filter Nat

namespace New

/-- Outside a single exceptional set with a power saving in its counting function, the box
is zero-free for all characters at once. The Legendre twists are nonprincipal, so removing the
pole leaves their L-functions unchanged. -/
lemma exists_exceptional_set_entireL_legendreTwist_ne_zero {N : ℕ} [NeZero N] {β : ℝ} (H : ℝ)
    {a : ZMod N} (hβ : 1 / 2 < β) (ha : IsUnit a)
    (h_class : ∀ d : Primes, ((d : ℕ) : ZMod N) = a → (d : ℕ) % 8 = 7 ∧ N.Coprime d) :
    ∃ S : Set ℕ,
      (fun x : ℝ ↦ ({d ∈ S | (d : ℝ) ≤ x}.ncard : ℝ)) =O[atTop] (· ^ (1 - (β - 1 / 2) / 18)) ∧
      ∀ d : Primes, ((d : ℕ) : ZMod N) = a → (d : ℕ) ∉ S →
        ∀ (ξ : DirichletCharacter ℂ N) (s : ℂ),
          β ≤ s.re → |s.im| ≤ H → entireL (ξ.legendreTwist d) s ≠ 0 := by
  refine ⟨TauCeti.quadraticTwistBadPrimes a β H,
    TauCeti.isBigO_ncard_quadraticTwistBadPrimes (fun {d} hd ↦ h_class ⟨d, hd⟩) hβ, ?_⟩
  intro d hd hgood ξ s hs him
  obtain ⟨hd₈, hcop⟩ := h_class d hd
  have hd₂ : (d : ℕ) ≠ 2 := by omega
  rw [entireL, ite_eq_right (ξ.legendreTwist_ne_one d hd₂ hcop)]
  exact fun hz ↦ hgood ((TauCeti.mem_quadraticTwistBadPrimes_iff_legendreTwist ha).2
    ⟨hd, d.prop, ξ, s, hs, him, hz⟩)

end New
