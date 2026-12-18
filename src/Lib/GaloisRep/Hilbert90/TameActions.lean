module

import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.LinearAlgebra.Matrix.Determinant.IdealDivisibility
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Profinite
import TauCeti.RingTheory.Hilbert90.Profinite
public import Lib.GaloisRep.BaseChange.Defs

/-!
# Hilbert 90 for GL_n and units under tame actions on Artinian, finite or profinite rings

This file gives versions of Hilbert's theorem 90, with congruence conditions, for a ring
endomorphism `σ` of finite order of a finite, Artinian or profinite ring. It proves Hilbert 90 for
`GL n` and for units at level `m`, and the surjectivity of the norm onto fixed units `≡ 1 mod m`.
`New.IsTameAtLevel σ p m` means: `σ ^ p = 1` with `0 < p`, `σ m = m`, some element has trace `1`
modulo `m`, and no `σ ^ i` with `0 < i < p` is trivial modulo a prime not containing `m`.
`New.IsProfiniteRing R` means: every sequence `x` has a unique `L` with `x N ≡ L` modulo each
natural number `M ≠ 0`, for `N` in a set of the hyperfilter.
`New.twistedNorm τ p δ` is the twisted norm `δ · τ δ ⋯ τ^(p-1) δ` of `δ` in a monoid.

## Main definitions and results

* `New.IsTameAtLevel.hilbert90_gl`, `New.IsTameAtLevel.hilbert90_unit`: a cocycle `≡ 1 mod m` is a
  coboundary of an element `≡ 1 mod m`, for `GL n` and for units.
* `New.IsTameAtLevel.exists_prod_range_pow_apply_eq`: a fixed unit `≡ 1 mod m` is the norm of a unit
  `≡ 1 mod m`.

The main Hilbert 90, descent, norm surjectivity, and profiniteness results delegate to
Tau Ceti's library for tame actions on Artinian, finite, and profinite rings.

## Relation to the literature

Known result: Hilbert 90 for GL_n and norm surjectivity on units, cyclic action, congruence level.
This is done over Artinian, finite or profinite rings, where the action need only be free away from
an invariant element m and have an element of trace one modulo m. Cocycles, coboundaries and units
are congruent to 1 modulo m. Source: A. Speiser 1919;
J.-P. Serre, Corps locaux, 1962, Ch. X §1 Prop. 3 and Ch. V §2; S. Chase, D. Harrison, A. Rosenberg,
Galois theory and Galois cohomology of commutative rings, Mem. AMS 52, 1965; for the norm on O[γ],
P. Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013, Lemma 2.2.
-/

@[expose] public section

section TameDescent

open Matrix Finset Function Ideal Quotient

namespace New

variable {R n B V : Type*} [CommRing R] [CommRing B] [Fintype n]
  {σ : R →+* R} {p : ℕ} {m x : R} {θ : B →+* B} [AddCommGroup V] [Module R V]

/-! ### The five conditions of a tame action -/

lemma IsTameAtLevel.apply_eq_self (h_tame : IsTameAtLevel σ p m) : σ m = m := h_tame.1

/-- For a tame action at level `m`, some `e` has trace `∑ i < p, (σ ^ i) e` congruent to `1`
modulo `m`. -/
lemma IsTameAtLevel.exists_dvd_sum_sub_one (h_tame : IsTameAtLevel σ p m) :
    ∃ e : R, m ∣ ∑ i ∈ range p, (σ ^ i) e - 1 :=
  let ⟨_, h_trace, _⟩ := h_tame; h_trace

/-- If `σ` is tame at level `m` with exponent `p` (`IsTameAtLevel σ p m`),
then `σ ^ p = 1`. -/
lemma IsTameAtLevel.pow_eq_one (h_tame : IsTameAtLevel σ p m) : σ ^ p = 1 :=
  let ⟨_, _, h_pow, _⟩ := h_tame; h_pow

/-- If `σ` is tame at level `m` with exponent `p` (`IsTameAtLevel σ p m`),
then the exponent `p` is positive. -/
lemma IsTameAtLevel.pos (h_tame : IsTameAtLevel σ p m) : 0 < p :=
  let ⟨_, _, _, hp, _⟩ := h_tame; hp

/-- No inertia away from the level: if `0 < i < p` and `σ ^ i` is the identity modulo a prime `P`,
then `m ∈ P`. -/
lemma IsTameAtLevel.mem_of_forall_sub_mem (h_tame : IsTameAtLevel σ p m) {i : ℕ}
    (hi : i ∈ Set.Ioo 0 p) (P : Ideal R) [P.IsPrime] (h_triv : ∀ y : R, (σ ^ i) y - y ∈ P) :
    m ∈ P :=
  let ⟨_, _, _, _, h_inertia⟩ := h_tame; h_inertia i hi P h_triv

private lemma IsTameAtLevel.toTauCeti (h : IsTameAtLevel σ p m) :
    TauCeti.TameHilbert90.IsTameAtLevel σ p m :=
  let ⟨hm, he, hp, hpos, hi⟩ := h; ⟨hm, he, hp, hpos, fun {_} ↦ hi _⟩

private lemma IsTameAtLevel.ofTauCeti (h : TauCeti.TameHilbert90.IsTameAtLevel σ p m) :
    IsTameAtLevel σ p m :=
  ⟨h.1, h.2, h.3, h.4, fun _ hi ↦ h.5 hi⟩

/-! ### Norms, traces and examples of tame actions -/

/-- For a ring endomorphism `σ` of `R`, an element `m` and `p : ℕ`, the `p`-th iterate of
`y ↦ m * σ y` sends `x` to the norm `∏ i < p, (σ ^ i) m` times `(σ ^ p) x`. -/
lemma iterate_mul_apply :
    ∀ x : R, (fun y : R ↦ m * σ y)^[p] x = (∏ i ∈ range p, (σ ^ i) m) * (σ ^ p) x := by
  intro x
  simpa only [MonoidHom.twistedNorm_ringHom_eq_prod_pow, RingHom.coe_pow] using!
    MonoidHom.iterate_mul_map_eq_twistedNorm_mul (σ : R →* R) m p x

/-- If Gal(L/K) is finite, every K-automorphism σ of the field L is tame (`New.IsTameAtLevel`) at
level 1, with exponent the order of σ. -/
lemma isTameAtLevel_gal {K L : Type*} [Field K] [Field L] [Algebra K L] (σ : Gal(L/K))
    [Finite Gal(L/K)] :
    IsTameAtLevel (R := L) σ (orderOf σ) 1 :=
  .ofTauCeti (AlgEquiv.isTameAtLevel_orderOf σ (isOfFinOrder_of_finite σ))

/-- The identity automorphism acts tamely at level `m` with exponent `1`. -/
lemma isTameAtLevel_one : IsTameAtLevel 1 1 m :=
  ⟨rfl, ⟨1, by simp⟩, one_pow 1, one_pos, fun i ⟨_, _⟩ ↦ by omega⟩

/-- If a ring endomorphism `σ` of a commutative ring `R` has `σ ^ 2 = 1`, some `x - σ x` is a unit,
and `σ m = m`, then `σ` acts tamely (`New.IsTameAtLevel`) at level `m` with exponent `2`. -/
lemma IsTameAtLevel.of_sq_eq_one_of_isUnit_sub (hσ : σ ^ 2 = 1) (hx : IsUnit (x - σ x))
    (hm : σ m = m) :
    IsTameAtLevel σ 2 m :=
  .ofTauCeti (.of_sq_eq_one_of_isUnit_sub hσ hx hm)

/-- If `σ ^ p = 1`, the norm `∏ i ∈ range p, (σ ^ i) x` is fixed by `σ`. -/
lemma isFixedPt_prod_range_pow_apply (hσ : σ ^ p = 1) : IsFixedPt σ (∏ i ∈ range p, (σ ^ i) x) :=
  Finset.isFixedPt_prod_range_pow_apply hσ x

/-! ### Profinite rings -/

/-- The ring of integral finite adeles of a number field E satisfies the profiniteness condition
`New.IsProfiniteRing`. -/
lemma isProfiniteRing_intAdeles {E : Type*} [Field E] [NumberField E] : IsProfiniteRing (Ô E) :=
  (IsDedekindDomain.FiniteAdeleRing.isProfiniteRing_integralAdeles
    (R := NumberField.RingOfIntegers E) (K := E)).existsUnique_ultralim

/-- If `R` is profinite (`New.IsProfiniteRing`), so is every ring `B` that is isomorphic as an
additive group to `n → R`, through `coords`, for a finite type `n`. -/
lemma IsProfiniteRing.of_addEquiv_pi (hR : IsProfiniteRing R) (coords : B ≃+ (n → R)) :
    IsProfiniteRing B := by
  have : TauCeti.IsProfiniteRing R := ⟨hR⟩
  exact (TauCeti.IsProfiniteRing.of_addEquiv coords).existsUnique_ultralim

/-- If `R` is profinite (`New.IsProfiniteRing`) and `σ` is tame at level `0`, so that `σ ^ p = 1`
and some element of `R` has trace `1`, then the subring `σ.eqLocus 1` of elements fixed by `σ` is
profinite. -/
lemma IsProfiniteRing.eqLocus (hR : IsProfiniteRing R) (h_tame : IsTameAtLevel σ p 0) :
    IsProfiniteRing (σ.eqLocus 1) := by
  let : TauCeti.IsProfiniteRing R := ⟨hR⟩
  obtain ⟨e, he⟩ := h_tame.exists_dvd_sum_sub_one
  apply (TauCeti.isProfiniteRing_eqLocus h_tame.pow_eq_one (e := e) ?_).existsUnique_ultralim
  simpa [sub_eq_zero] using he

/-! ### Passing to finite quotients and descent at a prime -/

/-- Tameness passes along a ring homomorphism `f : R →+* B` that intertwines `σ` with an
endomorphism `θ` of `B`, provided `θ ^ p = 1`; the level becomes `f m`. -/
lemma IsTameAtLevel.of_semiconj (h_tame : IsTameAtLevel σ p m) (f : R →+* B) (hf : Semiconj f σ θ)
    (hθ : θ ^ p = 1) : IsTameAtLevel θ p (f m) :=
  .ofTauCeti (h_tame.toTauCeti.of_semiconj f (RingHom.ext fun x ↦ (hf x).symm) hθ)

/-- Galois descent at a prime. Let `σ` be tame at level `m`, meaning `σ m = m`, `σ ^ p = 1` with
`0 < p`, some `e` has `∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime ideal modulo
which `σ ^ i` is the identity contains `m`. If `τ` is a `σ`-semilinear map on `V` with `τ^[p] = id`
and `P` is a prime not containing `m`, then some `r ∉ P` multiplies `V` into the span of the vectors
fixed by `τ`. -/
lemma IsTameAtLevel.exists_smul_mem_span_fixedPoints (h_tame : IsTameAtLevel σ p m)
    (τ : V →ₛₗ[σ] V) (hτ : ∀ v : V, τ^[p] v = v) (P : Ideal R) [hP : IsPrime P] (hm : m ∉ P) :
    ∃ r ∉ P, ∀ v : V, r • v ∈ Submodule.span R (fixedPoints τ) :=
  h_tame.toTauCeti.exists_smul_mem_span_fixedPoints τ hτ P hm

/-! ### Hilbert 90 and norms at level `m` -/

/-- Let `R` be Artinian, `σ` tame at level `m`, `d ≡ 1 mod m`, and let the ideal `M` contain every
`(σ ^ i) d`. Then some `σ`-fixed multiple `N` of `m` is `≡ 1 mod M` and lies in each prime that
does not contain `d`. -/
lemma IsTameAtLevel.exists_fixed_separating (h_tame : IsTameAtLevel σ p m)
    (hart : IsArtinianRing R) {d : R} (hd : m ∣ 1 - d) {M : Ideal R}
    (hM : ∀ i : ℕ, (σ ^ i) d ∈ M) :
    ∃ N : R,
      σ N = N ∧
      m ∣ N ∧
      Ideal.Quotient.mk M N = 1 ∧
      ∀ P : Ideal R, P.IsPrime → d ∉ P → N ∈ P := by
  -- With `d ^ (l + 1) * y = d ^ l`, every prime contains `d` or `1 - d * y`. Take for `N` the norm
  -- of `a = (1 - d) * (1 - d * y)`.
  obtain ⟨l, y, hy⟩ := hart.exists_pow_succ_smul_dvd d (1 : R)
  have hy_mul : d ^ (l + 1) * y = d ^ l := by simpa [smul_eq_mul] using hy
  let a : R := (1 - d) * (1 - d * y)
  have ha_dvd : a ∣ ∏ i ∈ range p, (σ ^ i) a := dvd_prod_of_mem _ (mem_range.mpr h_tame.pos)
  -- each factor `(σ ^ i) a` is `≡ 1 mod M`, because `(σ ^ i) d ∈ M`
  have h_one : Ideal.Quotient.mk M (∏ i ∈ range p, (σ ^ i) a) = 1 := by
    rw [map_prod]
    exact prod_eq_one fun i _ ↦ by simp [a, -RingHom.coe_pow, eq_zero_iff_mem.mpr (hM i)]
  -- `d ^ l * a = 0`, so a prime that does not contain `d` contains `a`, hence the norm
  have h_zero : d ^ l * a = 0 := by
    calc d ^ l * a = (1 - d) * (d ^ l - d ^ (l + 1) * y) := by simp only [a]; ring
      _ = 0 := by rw [hy_mul, sub_self, mul_zero]
  refine ⟨∏ i ∈ range p, (σ ^ i) a, isFixedPt_prod_range_pow_apply h_tame.pow_eq_one,
    (hd.mul_right _).trans ha_dvd, h_one, fun P hP hdP ↦ ?_⟩
  have ha_mem : a ∈ P :=
    (hP.mem_or_mem_of_mul_eq_zero h_zero).resolve_left (P.primeCompl.pow_mem hdP l)
  exact P.mem_of_dvd ha_dvd ha_mem

variable [DecidableEq n]

/-- Let `σ` be tame at level `m`: `σ m = m`, `σ ^ p = 1` with `0 < p`, some `e` has trace
`∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime modulo which `σ ^ i` is the identity
contains `m`. Let `τ v = c * σ v` be a `σ`-semilinear map of period `p` on `n × n` matrices over
`R`, and let `P` be a prime not containing `m`. Then some `τ`-fixed matrix has determinant outside
`P`. -/
lemma IsTameAtLevel.exists_fixed_det_notMem (h_tame : IsTameAtLevel σ p m) {c : Matrix n n R}
    {τ : Matrix n n R →ₛₗ[σ] Matrix n n R}
    (hτ : ∀ v : Matrix n n R, τ v = c * v.map σ) (hτ_period : ∀ v : Matrix n n R, τ^[p] v = v)
    (P : Ideal R) [P.IsPrime] (hm : m ∉ P) : ∃ v : Matrix n n R, τ v = v ∧ v.det ∉ P := by
  -- `r • 1` is a combination of fixed matrices `G i`, with `r ∉ P`. Expand its determinant, a power
  -- of `r`, by columns. As `τ` acts column by column, a matrix whose columns are taken from the
  -- `G i` is fixed, and one of these has determinant outside `P`.
  by_contra! h_all
  obtain ⟨r, hr, h_span⟩ := h_tame.exists_smul_mem_span_fixedPoints τ hτ_period P hm
  obtain ⟨k, s, G, hG⟩ : ∃ (k : ℕ) (s : Fin k → R) (G : Fin k → fixedPoints τ),
      ∑ i : Fin k, s i • (G i : Matrix n n R) = r • 1 :=
    Submodule.mem_span_set'.mp (h_span 1)
  have h_det : (∑ i, s i • (G i).val).det ∈ P :=
    det_sum_smul_mem_of_forall_det_mem fun f ↦ by
      have h_fixed : τ (of fun i j : n ↦ (G (f j)).val i j) =
          of fun i j : n ↦ (G (f j)).val i j :=
        (hτ _).trans <| ext fun i j ↦ congrFun₂ ((hτ _).symm.trans (G (f j)).prop) i j
      exact h_all _ h_fixed
  -- but the determinant of `r • 1` is a power of `r`, which lies outside `P`
  have h_pow : r ^ Fintype.card n ∈ P := by simpa [hG] using h_det
  exact P.primeCompl.pow_mem hr (Fintype.card n) h_pow

/-- Let `σ` be tame at level `m`: `σ m = m`, `σ ^ p = 1` with `0 < p`, some `e` has trace
`∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime modulo which `σ ^ i` is the identity
contains `m`. Let `τ v = c * σ v` be a `σ`-semilinear map on `n × n` matrices over `R`, where
`c = 1 + m • Y` and `τ^[p]` is the identity. Then some `τ`-fixed matrix is `≡ 1 mod m`, that is, of
the form `1 + m • W`. -/
lemma IsTameAtLevel.exists_fixed_eq_one_add_smul (h_tame : IsTameAtLevel σ p m)
    {c Y : Matrix n n R} (hY : c = 1 + m • Y) {τ : Matrix n n R →ₛₗ[σ] Matrix n n R}
    (hτ : ∀ v : Matrix n n R, τ v = c * v.map σ) (hτ_period : ∀ v : Matrix n n R, τ^[p] v = v) :
    ∃ g : Matrix n n R, τ g = g ∧ ∃ W : Matrix n n R, g = 1 + m • W := by
  -- Average `e • 1` over the orbit of `τ`, where `e` has trace `1 + m * w`.
  obtain ⟨e, w, he⟩ := h_tame.exists_dvd_sum_sub_one
  -- `τ` maps `1 + m • v` to `1 + m • (Y + τ v)`, so `τ^[i] 1 = 1 + m • Z i`
  have h_step (v : Matrix n n R) : τ (1 + m • v) = 1 + m • (Y + τ v) := by
    simp [hτ, hY, Matrix.map_add, Matrix.map_smul, h_tame.apply_eq_self, mul_add, add_mul,
      smul_add, add_assoc]
  let Z (i : ℕ) : Matrix n n R := (fun v : Matrix n n R ↦ Y + τ v)^[i] 0
  have hZ (i : ℕ) : τ^[i] 1 = 1 + m • Z i := by
    induction i with
    | zero => simp [Z]
    | succ i ih => simp only [iterate_succ_apply', ih, h_step, Z]
  -- `τ^[i]` is `σ ^ i`-semilinear
  have h_smul (i : ℕ) (a : R) (v : Matrix n n R) : τ^[i] (a • v) = (σ ^ i) a • τ^[i] v := by
    induction i with
    | zero => simp
    | succ i ih => simp [iterate_succ_apply', ih, -iterate_succ]
  have h_fixed : τ (∑ i ∈ range p, τ^[i] (e • 1)) = ∑ i ∈ range p, τ^[i] (e • 1) :=
    Finset.map_sum_range_eq_self_of_periodic τ.toAddMonoidHom (fun i ↦ τ^[i] (e • 1))
      (hτ_period (e • 1)) fun i ↦ iterate_succ_apply' τ i (e • 1)
  refine ⟨_, h_fixed, w • 1 + ∑ i ∈ range p, (σ ^ i) e • Z i, ?_⟩
  calc
    ∑ i ∈ range p, τ^[i] (e • 1) = ∑ i ∈ range p, (σ ^ i) e • (1 + m • Z i) := by
      simp only [h_smul, hZ]
    _ = (∑ i ∈ range p, (σ ^ i) e) • 1 + m • ∑ i ∈ range p, (σ ^ i) e • Z i := by
      simp only [smul_add, sum_add_distrib, sum_smul, smul_sum, smul_comm m]
    _ = 1 + m • (w • 1 + ∑ i ∈ range p, (σ ^ i) e • Z i) := by
      rw [eq_add_of_sub_eq' he]
      simp [add_smul, mul_smul, add_assoc]

/-- Hilbert 90 for `GL n` at level `m` over an Artinian ring `R`, the main case of
`New.IsTameAtLevel.hilbert90_gl`. Let `σ` be tame at level `m`, meaning `σ m = m`, `σ ^ p = 1` with
`0 < p`, some `e` has `∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime ideal modulo
which `σ ^ i` is the identity contains `m`. If `c = 1 + m • Y` is invertible with
`c · σ c ⋯ σ^(p-1) c = 1` (`σ` applied entrywise), then `c · σ k = k` for an invertible
`k = 1 + m • W`. -/
lemma IsTameAtLevel.hilbert90_gl_of_isArtinianRing (h_tame : IsTameAtLevel σ p m)
    (hart : IsArtinianRing R) (c : GL n R) {Y : Matrix n n R} (hY : c.val = 1 + m • Y)
    (hc : twistedNorm (GeneralLinearGroup.map σ) p c = 1) :
    ∃ k : GL n R, ∃ W : Matrix n n R, c * k.val.map σ = k ∧ k.val = 1 + m • W := by
  obtain ⟨k, W, hk, hW⟩ :=
    h_tame.toTauCeti.exists_mul_map_eq_of_twistedNorm_eq_one c hY
      (by rwa [MonoidHom.twistedNorm_eq_list_prod_iterate])
  exact ⟨k, W, congrArg Units.val hk, hW⟩

/-- Hilbert 90 for `GL n` at level `m`. Let `R` be Artinian or profinite, and let `σ` be tame at
level `m`, meaning `σ m = m`, `σ ^ p = 1` with `0 < p`, some `e` has `∑ i < p, (σ ^ i) e ≡ 1 mod m`,
and for `0 < i < p` every prime ideal modulo which `σ ^ i` is the identity contains `m`. If
`c = 1 + m • Y` is invertible with `c · σ c ⋯ σ^(p-1) c = 1` (`σ` applied entrywise), then
`c = k · (σ k)⁻¹`, written `c · σ k = k`, for an invertible `k = 1 + m • W`. -/
lemma IsTameAtLevel.hilbert90_gl (h_tame : IsTameAtLevel σ p m)
    (hR : IsArtinianRing R ∨ IsProfiniteRing R) (c : GL n R) {Y : Matrix n n R}
    (hY : c.val = 1 + m • Y) (hc : twistedNorm (GeneralLinearGroup.map σ) p c = 1) :
    ∃ k : GL n R, ∃ W : Matrix n n R, c * k.val.map σ = k ∧ k.val = 1 + m • W := by
  rcases hR with hart | hR
  · exact h_tame.hilbert90_gl_of_isArtinianRing hart c hY hc
  have : TauCeti.IsProfiniteRing R := ⟨hR⟩
  obtain ⟨k, W, hk, hW⟩ :=
    h_tame.toTauCeti.exists_mul_map_eq_of_twistedNorm_eq_one_of_isProfiniteRing c hY
      (by rwa [MonoidHom.twistedNorm_eq_list_prod_iterate])
  exact ⟨k, W, congrArg Units.val hk, hW⟩

/-- Hilbert 90 for units at level `m`: let the commutative ring `R` be Artinian or profinite
(`IsProfiniteRing`: every sequence has a unique limit along the hyperfilter for the topology of the
ideals `(M)`). Let `σ` be tame at level `m` (`IsTameAtLevel σ p m`: `σ m = m`, `0 < p`, `σ ^ p = 1`,
some `e` has trace `∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime ideal modulo
which `σ ^ i` is the identity contains `m`). Then every unit `x ≡ 1 mod m` of norm
`x · σ x ⋯ σ^(p-1) x = 1` is `g / σ g`, i.e. `x * σ g = g`, for a unit `g ≡ 1 mod m`. -/
lemma IsTameAtLevel.hilbert90_unit (h_tame : IsTameAtLevel σ p m)
    (hR : IsArtinianRing R ∨ IsProfiniteRing R) (hx : IsUnit x) (hx_one : m ∣ x - 1)
    (hx_norm : ∏ i ∈ range p, (σ ^ i) x = 1) :
    ∃ g : Rˣ, m ∣ g - 1 ∧ x * σ g = g := by
  suffices ∃ g : Rˣ, m ∣ (g : R) - 1 ∧ hx.unit * Units.map (σ : R →* R) g = g by
    obtain ⟨g, hg, hgu⟩ := this
    exact ⟨g, hg, congrArg Units.val hgu⟩
  rcases hR with _ | hR
  · exact h_tame.toTauCeti.exists_mul_map_eq_of_prod_eq_one hx_one hx_norm
  · have : TauCeti.IsProfiniteRing R := ⟨hR⟩
    exact h_tame.toTauCeti.exists_mul_map_eq_of_prod_eq_one_of_isProfiniteRing hx_one hx_norm

/-- The case of `New.IsTameAtLevel.exists_prod_range_pow_apply_eq` where `R` is finite. Let `σ` be
tame at level `m`, meaning `σ m = m`, `σ ^ p = 1` with `0 < p`, some `e` has
`∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime ideal modulo which `σ ^ i` is the
identity contains `m`. Then every `σ`-fixed unit `x ≡ 1 mod m` is the norm `∏ i < p, (σ ^ i) z` of a
unit `z` with `z ≡ 1 mod m` and `z⁻¹ ≡ 1 mod m`. -/
lemma IsTameAtLevel.exists_norm_of_finite (h_tame : IsTameAtLevel σ p m) [Finite R] (hx : IsUnit x)
    (hσx : σ x = x) (hx_one : m ∣ x - 1) :
    ∃ z : Rˣ, m ∣ z - 1 ∧ m ∣ z⁻¹ - 1 ∧ ∏ i ∈ range p, (σ ^ i) z = x :=
  h_tame.toTauCeti.exists_prod_range_pow_eq_of_finite (x := hx.unit) hσx hx_one

/-- Norms for a tame action at level `m`, meaning that `σ m = m`, `σ ^ p = 1` with `0 < p`, some `e`
has trace `∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime modulo which `σ ^ i` is
the identity contains `m`. If the commutative ring `R` is finite or profinite, every `σ`-fixed unit
`x ≡ 1 mod m` is the norm `z · σ z ⋯ σ^(p-1) z` of a unit `z` with `z ≡ 1` and `z⁻¹ ≡ 1 mod m`.

This generalizes [Scholze, *The Langlands-Kottwitz approach for some simple Shimura varieties*
(Lemma 2.2, p. 6 (arXiv v2))][scholze2013]. -/
lemma IsTameAtLevel.exists_prod_range_pow_apply_eq (h_tame : IsTameAtLevel σ p m)
    (hR : Finite R ∨ IsProfiniteRing R) (hx : IsUnit x) (hσx : σ x = x) (hx_one : m ∣ x - 1) :
    ∃ z : Rˣ, m ∣ z - 1 ∧ m ∣ z⁻¹ - 1 ∧ ∏ i ∈ range p, (σ ^ i) z = x := by
  rcases hR with hfin | hR
  · exact h_tame.exists_norm_of_finite hx hσx hx_one
  have : TauCeti.IsProfiniteRing R := ⟨hR⟩
  exact h_tame.toTauCeti.exists_prod_range_pow_eq_of_isProfiniteRing (x := hx.unit) hσx hx_one

end New

end TameDescent
