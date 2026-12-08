module

public import Lib.General.NumberTheory.ImaginaryQuadraticField
import TauCeti.NumberTheory.LSeries.Quadratic.ZeroFreePrime

/-!
# A prime `d` in a class whose quadratic twists have no zero in a box

Fix a class modulo `N` whose primes are `≡ 7` modulo `8` and prime to `N`, and a box `re s ≥ β`,
`|im s| ≤ H` with `β > 1/2`. For some prime `d` of the class no `L(s, ξ (·/d))`, with `ξ` modulo
`N`, vanishes in the box (`exists_entireL_legendreTwist_ne_zero`). This is
`TauCeti.exists_prime_entireLFunction_legendreTwist_ne_zero`, stated with `entireL`. Tau Ceti
proves it by counting the primes of the class for which some twist vanishes in the box: there are
`O(X ^ B)` of them up to `X`, for some `B < 1` (`TauCeti.isBigO_ncard_quadraticTwistBadPrimes`).

Notions from Tau Ceti:
* `χ.legendreTwist d` (Tau Ceti's `DirichletCharacter.legendreTwist`) is the character `χ (·/d)`
  modulo `N d`, for `χ` modulo `N` and a prime `d`.

## Relation to the literature

Known result: zero density for quadratic twists by mean values over real characters. Sources:
Jutila, On mean values of Dirichlet polynomials with real characters, Acta Arith. 27 (1975),
Theorem 2; Heath-Brown, A mean value estimate for real character sums, Acta Arith. 72 (1995). Form
here: a weak density bound for the twists of the characters of a fixed modulus, by a smoothed mean
square of Jacobi symbol sums.
-/

@[expose] public section

open DirichletCharacter Nat

namespace New

/-- **Choice of the prime.** Let `β > 1/2`, `H` real and `a` an invertible class mod `N` all of
whose primes are `≡ 7 mod 8` and prime to `N`. For some prime `d` of the class no `L(s, ξ (·/d))`,
`ξ` mod `N`, vanishes in `β ≤ re s`, `|im s| ≤ H`. Here `ξ.legendreTwist d` is `ξ (·/d)`, and
`entireL` is `L`, as the twists are not principal. -/
lemma exists_entireL_legendreTwist_ne_zero {N : ℕ} [NeZero N] {β : ℝ} (H : ℝ) {a : ZMod N}
    (hβ : 1 / 2 < β) (ha : IsUnit a)
    (h_class : ∀ d : Primes, ((d : ℕ) : ZMod N) = a → (d : ℕ) % 8 = 7 ∧ N.Coprime d) :
    ∃ d : Primes, ((d : ℕ) : ZMod N) = a ∧ ∀ (ξ : DirichletCharacter ℂ N) (s : ℂ),
      β ≤ s.re → |s.im| ≤ H → entireL (ξ.legendreTwist d) s ≠ 0 := by
  obtain ⟨d, -, hd, hda, -, h_free⟩ := TauCeti.exists_prime_entireLFunction_legendreTwist_ne_zero
    ha (fun {d} hd hda ↦ (h_class ⟨d, hd⟩ hda).1) hβ H 0
  refine ⟨⟨d, hd⟩, hda, fun ξ s h_re h_im ↦ ?_⟩
  have : Fact d.Prime := ⟨hd⟩
  obtain ⟨h8, h_coprime⟩ : d % 8 = 7 ∧ N.Coprime d := h_class ⟨d, hd⟩ hda
  have h_ne : ξ.legendreTwist d ≠ 1 := legendreTwist_ne_one ξ d (by omega) h_coprime
  rw [entireL, ite_eq_right h_ne, ← entireLFunction_of_ne_one h_ne]
  exact h_free ξ s h_re h_im

end New
