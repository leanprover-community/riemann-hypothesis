module

public import Mathlib

@[expose] public section

/-- The Riemann Hypothesis for `riemannZeta`: every nontrivial zero (neither a negative
even integer nor `1`) has real part `1 / 2`. -/
def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

/-- Nonvanishing of Dirichlet L-functions in the half-plane `Re(s) > 1 / 2` (away from
the pole at `s = 1` for the principal character). -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- The Generalized Riemann Hypothesis for all Dirichlet L-functions: every zero in the
critical strip `0 < Re(s) < 1` has real part `1 / 2`. -/
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- The Generalized Riemann Hypothesis for primitive Dirichlet characters: every zero of
the L-function of a primitive character in `0 < Re(s) < 1` has real part `1 / 2`. -/
def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
