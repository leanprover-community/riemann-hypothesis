module

public import Lib.GaloisRep.BaseChange.Defs
import Lib.GaloisRep.Hilbert90.TameActions
import Lib.General.LinearAlgebra.MatrixPolynomials
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp
import TauCeti.LinearAlgebra.Matrix.Charpoly.ConjTranspose
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.NumberTheory.ClassFieldTheory.Global.Ideles.Hilbert90
import TauCeti.RingTheory.AdjoinRoot.Automorphism
import TauCeti.RingTheory.Hilbert90.SkewCayley
import TauCeti.RingTheory.Hilbert90.Unitary

/-!
# Hilbert 90 for unitary groups over profinite rings and for finite ideles

This file proves Hilbert 90 for the unitary group over a profinite ring, with a congruence modulo
`m`. On the way it constructs twisted roots in `O[X]/Q` (`New.exists_isTwistedRoot_of_charpoly_eq`)
and orthonormal frames fixed by `τ` for invertible hermitian matrices
(`New.exists_fixed_orthonormal_frame`). It also proves Hilbert 90 for the finite ideles of `L`, for
an automorphism `σ` of `L/K` acting through `New.adeleMap`, deduced from Tau Ceti's
`RingEquiv.exists_isUnit_mul_finiteAdeleEquiv_eq`.

The main results `New.exists_fixed_orthonormal_frame` and `New.unitary_hilbert90_at_level` share
these hypotheses: `New.IsProfiniteRing O` (`O` is profinite); `New.IsTameAtLevel τ p 0`, which says
that `τ ^ p = 1`, `0 < p` and some element has trace `1`; `τ` commutes with `star` and fixes `c`,
and `c - star c` is a unit.

## Main definitions and results

* `New.unitary_hilbert90_at_level`: Hilbert 90 for the unitary group, with a congruence modulo `m`.
* `New.exists_orthonormal_frame_Ô`, `New.exists_unit_star_mul_self_eq`, `New.Weil.normNegOne`:
  under `HasEnoughRootsOfUnity E 5040`, invertible hermitian matrices over `Ô E` have orthonormal
  frames, conjugation-invariant units of `Ô E` are norms, and `New.Weil.normNegOne` is a chosen
  unit `ε` of `Ô E` with `star ε * ε = -1`.
* `New.hilbert90_finite_idele`: Hilbert 90 for the finite ideles, for an automorphism of `L/K`.

Notions from other files:
* `New.IsTameAtLevel σ p m`: `σ ^ p = 1` with `0 < p`, `σ m = m`, some element has trace `1` modulo
  `m`, and no `σ ^ i` with `0 < i < p` is trivial modulo a prime not containing `m`.
* `New.IsProfiniteRing R`: every sequence has a unique limit modulo each natural number `M ≠ 0`,
  along the hyperfilter.

## Relation to the literature

Known; see `Lib.GaloisRep.Hilbert90.TameActions` for sources.
-/

@[expose] public section

open IsDedekindDomain (FiniteAdeleRing)

/-!
## Hilbert 90 for unitary groups over profinite rings
-/

section UnitaryHilbert90

open Matrix Polynomial AdjoinRoot Finset New.U
open TauCeti.TameHilbert90 (exists_fixed_mul_mul_map_eq_one exists_fixed_unit_mul_map_eq_self)

namespace New

variable {O n : Type*} [CommRing O] [Fintype n] [DecidableEq n]

/-- Let `g` be a ring endomorphism of `O` and `s` a polynomial such that `Q` divides
`(Q.map g).comp s`. Then `q ↦ (q.map g).comp s` passes to a ring endomorphism `θ` of `O[X]/Q`. -/
lemma exists_adjoinRoot_map_comp {Q : O[X]} (g : O →+* O) (s : O[X]) (hs : Q ∣ (Q.map g).comp s) :
    ∃ θ : AdjoinRoot Q →+* AdjoinRoot Q, ∀ q : O[X],
      θ (AdjoinRoot.mk Q q) = AdjoinRoot.mk Q ((q.map g).comp s) :=
  ⟨AdjoinRoot.liftMap hs, AdjoinRoot.liftMap_mk hs⟩

/-- If `w` inverts `1 + m X` modulo `Q`, that is `a * Q + w * (1 + m X) = 1`, and `k ≤ 1`, then at
a root `B` of `Q` in an `O`-algebra `A`, any `C` with `C * (1 + m B) ^ k = (-1) ^ k * B` is the
value of `X * (-w) ^ k` at `B`. -/
private lemma aeval_X_mul_neg_pow_eq_of_mul_one_add_smul_pow_eq {A : Type*} [Ring A] [Algebra O A]
    {m : O} {Q a w : O[X]} (hw₀ : a * Q + w * (1 + m • X) = 1) {k : ℕ} (hk : k ≤ 1) {B C : A}
    (hB : Q.aeval B = 0) (hC : C * (1 + m • B) ^ k = (-1) ^ k * B) :
    (X * (-w) ^ k).aeval B = C := by
  rw [mul_comm w] at hw₀
  have h_inv : (1 + m • B) * aeval B w = 1 := by simpa [hB] using congrArg (aeval B) hw₀
  interval_cases k
  · simpa using hC.symm
  · calc (X * (-w) ^ 1).aeval B = (-1) ^ 1 * B * aeval B w := by simp
      _ = C * ((1 + m • B) ^ 1 * aeval B w) := by rw [← hC, mul_assoc]
      _ = C := by rw [pow_one, h_inv, mul_one]

variable [StarRing O] {τ : O →+* O} {p : ℕ}

universe w in
/-- The polynomials `y`, `z`, `z'` over `O` solve the norm equations of
`New.exists_isTwistedRoot_of_charpoly_eq` at an element `B` of an `O`-algebra `A` with `star`. Write
`T` for the value of `1 + m X ^ (1 - k) y` at `B`. -/
structure IsTwistedRoot (τ : O →+* O) (p : ℕ) (m : O) (k : ℕ) {A : Type w} [Ring A] [StarRing A]
    [Algebra O A] (B : A) (y z z' : O[X]) : Prop where
  /-- `y` and `τ y` have the same value at `B`. -/
  aeval_map_eq : (y.map τ).aeval B = y.aeval B
  /-- If `τ` is tame at level `m`, then `1 + m z'` is a left inverse of `1 + m z` at `B`. -/
  aeval_mul_eq_one : IsTameAtLevel τ p m → aeval B ((1 + m • z') * (1 + m • z)) = 1
  /-- If `τ` is tame at level `m`, then `T` is the value of the twisted norm of `1 + m z`. -/
  aeval_twistedNorm_eq : IsTameAtLevel τ p m →
    aeval B (twistedNorm (Polynomial.map τ) p (1 + m • z)) = aeval B (1 + m • (X ^ (1 - k) * y))
  /-- If `B⋆ (1 + m B) ^ k = (-1) ^ k B`, then `T ^ (1 - k) (1 + m B) T⋆ = T ^ k`. -/
  pow_mul_star_eq_pow : star B * (1 + m • B) ^ k = (-1) ^ k * B →
    aeval B (1 + m • (X ^ (1 - k) * y)) ^ (1 - k) * (1 + m • B) *
      star (aeval B (1 + m • (X ^ (1 - k) * y))) = aeval B (1 + m • (X ^ (1 - k) * y)) ^ k

universe w in
/-- Roots in `O[X]/Q`. Let `O` be profinite, let `τ` be tame at level `0` (`τ ^ p = 1`, `0 < p`,
and some element has trace `1`), commute with `star` and fix `c`, with `c - star c` a unit. Let `m`
be fixed by `τ` and `star`, let `1 + m Y` be invertible, with `Y` hermitian (`k = 0`) or with
`Yᴴ (1 + m Y) = -Y` (`k = 1`), and let `Q = charpoly Y` be fixed by `τ`. Then some polynomials
`y`, `z`, `z'` satisfy `New.IsTwistedRoot τ p m k B y z z'` at every root `B` of `Q` in an
`O`-algebra `A` with a compatible `star`. -/
lemma exists_isTwistedRoot_of_charpoly_eq (hO : IsProfiniteRing O) {m c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hτ : ∀ x : O, τ (star x) = star (τ x)) {Y : Matrix n n O} (hm_star : star m = m)
    (hm : τ m = m) {Q : O[X]} (hQ : Y.charpoly = Q) (hQτ : Q.map τ = Q) {k : ℕ} (hk : k ≤ 1)
    (hY_rel : Yᴴ * (1 + m • Y) ^ k = (-1) ^ k * Y) (hY_unit : IsUnit (1 + m • Y)) :
    ∃ y z z' : O[X], ∀ ⦃A : Type w⦄ [Ring A] [StarRing A] [Algebra O A] [StarModule O A] ⦃B : A⦄,
      Q.aeval B = 0 → IsTwistedRoot τ p m k B y z z' := by
  -- Work in the profinite ring `O[X]/Q` with `θ` acting by `τ` on coefficients and the involution
  -- `ρ` sending `root Q ↦ root Q * (-w) ^ k`, then descend via Tau Ceti.
  have : TauCeti.IsProfiniteRing O := ⟨hO⟩
  have h_prof : TauCeti.IsProfiniteRing _ := (hQ ▸ Y.charpoly_monic).isProfiniteRing_adjoinRoot
  obtain ⟨e, he₀⟩ := h_tame_zero.2.1
  let θ : AdjoinRoot Q →+* AdjoinRoot Q := AdjoinRoot.map τ Q Q (dvd_of_eq hQτ.symm)
  have hθ_pow : θ ^ p = 1 := map_pow_eq_one_of_pow_eq_one h_tame_zero.2.2.1 (dvd_of_eq hQτ.symm)
  have hθ_tr : ∑ i ∈ range p, (θ ^ i) (AdjoinRoot.of Q e) = 1 := by
    rw [sum_map_pow_of (dvd_of_eq hQτ.symm), sub_eq_zero.1 (zero_dvd_iff.1 he₀), map_one]
  obtain ⟨a, w, hw₀⟩ : IsCoprime Q (1 + m • X) := hQ ▸ Matrix.isUnit_aeval_iff_isCoprime_charpoly.mp
    (by rw [map_add, map_one, map_smul, aeval_X]; exact hY_unit)
  have hw_mk := mk_mul_one_add_of_mul_root_eq_one hw₀
  let ξ := Units.mkOfMulEqOne (1 + AdjoinRoot.of Q m * root Q) (mk Q w) (by rw [mul_comm, hw_mk])
  have hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (X * (-w) ^ k) :=
    hQ ▸ Matrix.charpoly_conjTranspose Y ▸ aeval_X_mul_neg_pow_eq_of_mul_one_add_smul_pow_eq
      hw₀ hk (hQ ▸ Y.aeval_self_charpoly) hY_rel ▸ Y.charpoly_dvd_charpoly_aeval_comp _
  let ρ := liftMap hQ_dvd
  have hθw : θ (mk Q w) = mk Q w := left_inv_eq_right_inv
    (by convert congrArg θ hw_mk using 1 <;> simp [θ, hm]) ((mul_comm _ _).trans hw_mk)
  have h_comm : θ.comp ρ = ρ.comp θ := by ext <;> simp [θ, ρ, starRingEnd_apply, hτ, hθw]
  have hγ_unit : IsUnit (AdjoinRoot.of Q c - ρ (AdjoinRoot.of Q c)) := by
    rw [liftMap_of, starRingEnd_apply, ← map_sub]; exact hc_unit.map _
  obtain ⟨g, hθg, hg_dvd, hg_rel⟩ : ∃ g : (AdjoinRoot Q)ˣ, θ g = g ∧
      AdjoinRoot.of Q m * root Q ^ (1 - k) ∣ (g : AdjoinRoot Q) - 1 ∧
      (g : AdjoinRoot Q) ^ (1 - k) * ξ * ρ g = (g : AdjoinRoot Q) ^ k := by
    interval_cases k
    · obtain ⟨g₀, y₀, hθg, hg_eq, hg_rel⟩ := exists_fixed_mul_mul_map_eq_one (ρ := ρ) hθ_pow hθ_tr
        (by ext <;> simp [ρ, mk_X]) h_comm (by simp [θ, hc]) hγ_unit ξ.isUnit (by simp [ξ, θ, hm])
        (by simp [ξ, ρ, starRingEnd_apply, hm_star, mk_X])
      exact ⟨Units.mkOfMulEqOne g₀ (ξ * ρ g₀) (by rw [← mul_assoc, hg_rel]), hθg,
        ⟨y₀, by simp [hg_eq, ξ]⟩, by simp [hg_rel]⟩
    · have hQ_dvd' : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w)) := by convert hQ_dvd using 2; simp
      have hρ_eq : ρ = liftMap hQ_dvd' := by ext <;> simp [ρ, mul_neg]
      obtain ⟨g, hθg, hg_one, hg_rel⟩ := exists_fixed_unit_mul_map_eq_self (ρ := ρ) hθ_pow hθ_tr
        (hρ_eq ▸ liftMap_starRingEnd_neg_mul_comp_self hm_star hw₀ hQ_dvd') h_comm (by simp [θ, hc])
        hγ_unit (m := AdjoinRoot.of Q m) (by simp [θ, hm]) (by simp [ρ, starRingEnd_apply, hm_star])
        (ξ := ξ) (by simp [ξ, θ, hm]) ⟨root Q, by simp [ξ]⟩ (by rw [Units.val_mkOfMulEqOne, hρ_eq,
          liftMap_one_add_of_mul_root hm_star hw₀ hQ_dvd', mul_comm, hw_mk])
      exact ⟨g, hθg, by simp [hg_one], by simp [hg_rel]⟩
  -- Lift `(g - 1) / (m X ^ (1 - k))` to a `θ`-fixed polynomial `y`, and write `g` as a norm at `m`.
  obtain ⟨y₁, hy₁⟩ := TauCeti.dvd_eqLocus_of_coe_dvd hθ_pow hθ_tr
    (m := ⟨AdjoinRoot.of Q m * root Q ^ (1 - k), by simp [θ, hm]⟩)
    (x := ⟨(g : AdjoinRoot Q) - 1, by simp [hθg]⟩) hg_dvd
  obtain ⟨y, hy⟩ := mk_surjective (y₁ : AdjoinRoot Q)
  have hg_mk : (g : AdjoinRoot Q) = mk Q (1 + m • (X ^ (1 - k) * y)) := by
    rw [eq_add_of_sub_eq' (congrArg Subtype.val hy₁)]; simp [← hy, smul_eq_C_mul, mul_assoc]
  obtain ⟨z, z', hz⟩ : ∃ z z' : O[X], IsTameAtLevel τ p m → mk Q ((1 + m • z') * (1 + m • z)) = 1 ∧
      mk Q (twistedNorm (Polynomial.map τ) p (1 + m • z)) = g := by
    by_cases ht : IsTameAtLevel τ p m
    · replace ht := ht.of_semiconj (AdjoinRoot.of Q) (fun _ ↦ (map_of ..).symm) hθ_pow
      obtain ⟨u, ⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, hu_prod⟩ :=
        ht.exists_prod_range_pow_apply_eq (.inr h_prof.1) g.isUnit hθg (dvd_of_mul_right_dvd hg_dvd)
      obtain ⟨z, rfl⟩ := mk_surjective a₁; obtain ⟨z', rfl⟩ := mk_surjective b₁
      have hu : (u : _) = mk Q (1 + m • z) := by rw [eq_add_of_sub_eq' ha₁]; simp [smul_eq_C_mul]
      have hu' : ↑u⁻¹ = mk Q (1 + m • z') := by rw [eq_add_of_sub_eq' hb₁]; simp [smul_eq_C_mul]
      refine ⟨z, z', fun _ ↦ ⟨by rw [map_mul, ← hu', ← hu, Units.inv_mul], ?_⟩⟩
      rw [← hu_prod, ← MonoidHom.twistedNorm_ringHom_eq_prod_pow, hu,
        MonoidHom.twistedNorm_eq_list_prod_iterate]
      exact map_twistedNorm (AdjoinRoot.mk Q).toMonoidHom (Eq.symm <| map_mk (by rw [hQτ]) ·) p _
    · exact ⟨0, 0, fun h ↦ absurd h ht⟩
  -- Evaluate at any root `B` of `Q` through the algebra map `O[X]/Q →ₐ[O] A`.
  refine ⟨y, z, z', fun A _ _ _ _ B hB ↦ ?_⟩
  let f : AdjoinRoot Q →ₐ[O] A := (algHomEquiv A Q).symm ⟨B, hB⟩
  have hf (q : O[X]) : f (mk Q q) = q.aeval B := algHomEquiv_symm_apply_mk ⟨B, hB⟩ q
  refine ⟨by rw [← hf, ← hf, ← map_mk (dvd_of_eq hQτ.symm), hy, y₁.property, RingHom.id_apply],
    fun ht ↦ by rw [← hf, (hz ht).1, map_one], fun ht ↦ by rw [← hf, ← hf, (hz ht).2, hg_mk],
    fun h_rel ↦ ?_⟩
  have hfξ : f (ξ : _) = 1 + m • B := by simp [ξ, f, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def]
  rw [star_aeval, ← aeval_X_mul_neg_pow_eq_of_mul_one_add_smul_pow_eq hw₀ hk hB h_rel,
    ← aeval_comp, ← hf, ← hf, ← liftMap_mk hQ_dvd, ← hg_mk, ← hfξ, ← map_pow, ← map_pow, ← map_mul,
    ← map_mul, hg_rel]

/-- Orthonormal frame. Let `O` be profinite, let `τ` be tame at level `0` (`τ ^ p = 1`, `0 < p`,
and some element has trace `1`), commute with `star` and fix `c`, with `c - star c` a unit. Then an
invertible hermitian matrix `h` fixed by `τ` has an orthonormal frame fixed by `τ`: a matrix `g`
with `gᴴ h g = 1` and `g.map τ = g`, of the form `g = 1 + W (h - 1)`. -/
lemma exists_fixed_orthonormal_frame (hO : IsProfiniteRing O) {c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hτ : ∀ x : O, τ (star x) = star (τ x))
    {h : Matrix n n O} (hh_unit : IsUnit h) (h_herm : hᴴ = h) (h_fixed : h.map τ = h) :
    ∃ g W : Matrix n n O, g = 1 + W * (h - 1) ∧ g.map τ = g ∧ gᴴ * h * g = 1 := by
  have : TauCeti.IsProfiniteRing O := ⟨hO⟩
  obtain ⟨e, he⟩ := h_tame_zero.2.1
  obtain ⟨g, ⟨W, hg⟩, hfix, hframe⟩ := TauCeti.TameHilbert90.exists_fixed_orthonormal_frame
    h_tame_zero.2.2.1 (sub_eq_zero.1 (zero_dvd_iff.1 he)) hτ hc hc_unit hh_unit h_herm h_fixed
  exact ⟨g, W, hg, hfix, hframe⟩

/-- Hilbert 90 for the unitary group `U 1` (matrices with `gᴴ g = 1`) at level `m`. Let `O` be
profinite, let `τ` be tame at level `0` and at level `m`, commute with `star` and fix `c`, with
`c - star c` a unit, and let `star m = m`. Tame at level `m` means: `τ m = m`, `τ ^ p = 1`, `0 < p`,
some `e` has `∑ i < p, τ^i e ≡ 1` mod `m`, and every prime modulo which some `τ^i` with `0 < i < p`
is the identity contains `m`. If the unitary `s` is `1 + m Y` and its twisted norm
`s · τ s ⋯ τ^{p-1} s` is `1` (`mapEnd hτ` applies `τ` to the entries), then `s · τ g = g`, that is
`s = g · (τ g)⁻¹`, for a unitary `g = 1 + m W`. -/
lemma unitary_hilbert90_at_level (hO : IsProfiniteRing O) {m c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hτ : ∀ x : O, τ (star x) = star (τ x)) (s : U (1 : Matrix n n O)) {Y : Matrix n n O}
    (hm_star : star m = m) (h_tame : IsTameAtLevel τ p m) (hs : (s : Matrix n n O) = 1 + m • Y)
    (hs_norm : ((twistedNorm (mapEnd hτ) p s : U (1 : Matrix n n O)) : Matrix n n O) = 1) :
    ∃ (g : U (1 : Matrix n n O)) (W : Matrix n n O),
      s * mapEnd hτ g = g ∧ (g : Matrix n n O) = 1 + m • W := by
  have : TauCeti.IsProfiniteRing O := ⟨hO⟩
  obtain ⟨e, he⟩ := h_tame_zero.2.1
  have ht : TauCeti.TameHilbert90.IsTameAtLevel τ p m :=
    ⟨h_tame.1, h_tame.2.1, h_tame.2.2.1, h_tame.2.2.2.1,
      fun _ hi P _ hP ↦ h_tame.2.2.2.2 _ hi P hP⟩
  have h_norm : (GeneralLinearGroup.map τ).twistedNorm p (s : GL n O) = 1 := by
    rw [MonoidHom.twistedNorm_eq_list_prod_iterate]
    exact (map_twistedNorm (U 1).subtype (fun _ ↦ rfl) p s).symm.trans (Units.ext hs_norm)
  obtain ⟨g, hg_mem, W, hg_cob, hg_val⟩ :=
    ht.exists_mem_unitaryGroupOf_mul_map_eq_of_twistedNorm_eq_one_of_isProfiniteRing
      (sub_eq_zero.1 (zero_dvd_iff.1 he)) hτ hc hc_unit hm_star s.2 hs h_norm
  exact ⟨⟨g, hg_mem⟩, W, Subtype.ext hg_cob, hg_val⟩

end New

end UnitaryHilbert90

/-!
## Orthonormal bases and norms over Ô

Consequences of `E` containing a primitive root of unity of order `7! = 5040`
(`HasEnoughRootsOfUnity E 5040`), for the ring `New.Ô` of integral finite adeles of a CM field `E`.
This hypothesis is stronger than `E/E⁺` being unramified at the finite places. It is used through an
element `z` of `Ô E` with `z - star z` a unit (`New.exists_isUnit_sub_star_Ô`), which gives
orthonormal frames over the profinite ring `Ô E` (`New.exists_fixed_orthonormal_frame`).

* `New.exists_orthonormal_frame_Ô`: an invertible hermitian matrix over `Ô` has an orthonormal
  frame.
* `New.exists_unit_star_mul_self_eq`: a conjugation-invariant unit of `Ô` is a norm `star x * x`;
  this is the case of `1 × 1` matrices.
* `New.Weil.normNegOne`: a chosen unit of `Ô` with norm `-1`.
-/

section OrthonormalFrame

open Matrix NumberField

namespace New

variable {E n : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]

/-- If the CM field `E` contains a primitive root of unity of order 5040, the ring `Ô E` of its
integral finite adeles has an element `z` such that `z - star z` is a unit. -/
lemma exists_isUnit_sub_star_Ô [HasEnoughRootsOfUnity E 5040] : ∃ z : Ô E, IsUnit (z - star z) := by
  obtain ⟨z, hz⟩ : ∃ z : 𝓞 E, IsUnit (z - star z) := HasEnoughRootsOfUnity.exists_isUnit_sub_star
  have h_star : star (algebraMap (𝓞 E) (Ô E) z) = algebraMap (𝓞 E) (Ô E) (star z) := by
    ext v : 3
    simp
  exact ⟨algebraMap (𝓞 E) (Ô E) z,
    by simpa only [h_star, map_sub] using hz.map (algebraMap (𝓞 E) (Ô E))⟩

/-- Let the CM field `E` contain a primitive root of unity of order 5040. An invertible hermitian
matrix `b` over the ring `Ô E` of integral finite adeles has an orthonormal frame `g` that is
congruent to `1` modulo the left ideal generated by `b - 1`. -/
lemma exists_orthonormal_frame_Ô [HasEnoughRootsOfUnity E 5040] {b : Matrix n n (Ô E)}
    (hb_unit : IsUnit b) (hb_herm : bᴴ = b) :
    ∃ g W : Matrix n n (Ô E), g = 1 + W * (b - 1) ∧ gᴴ * b * g = 1 := by
  -- This is `exists_fixed_orthonormal_frame` for the trivial automorphism.
  obtain ⟨z, hz⟩ := exists_isUnit_sub_star_Ô (E := E)
  obtain ⟨g, W, hg, -, h_frame⟩ := exists_fixed_orthonormal_frame isProfiniteRing_intAdeles
    isTameAtLevel_one rfl hz (by simp) hb_unit hb_herm rfl
  exact ⟨g, W, hg, h_frame⟩

/-- Let the CM field `E` contain a primitive root of unity of order 5040. Every
conjugation-invariant finite adele `u` of `E` that is a local unit at every finite place is the norm
`star x * x` of a unit `x` of the ring `Ô E` of integral finite adeles.

Units are norms in unramified extensions of local fields (cf. Jacobowitz, Kirschmer). This is the
quadratic case of conjugation on `E`, at all finite places at once, split places included. -/
lemma exists_unit_star_mul_self_eq [HasEnoughRootsOfUnity E 5040] {u : 𝔸f E} (hu_star : star u = u)
    (hu_val : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E), Valued.v (u w) = 1) :
    ∃ x : (Ô E)ˣ, star (x : 𝔸f E) * x = u := by
  -- The case of `1 × 1` matrices of `exists_orthonormal_frame_Ô`: some `c` has
  -- `star c * u * c = 1`, and then `u` is the norm of `c⁻¹ = star c * u`.
  let u' : Ô E := ⟨u, mem_Ô.2 fun w ↦ (hu_val w).le⟩
  have hu'_star : star u' = u' := Subtype.ext (by simpa using hu_star)
  obtain ⟨g, -, -, hg⟩ := exists_orthonormal_frame_Ô
    ((isUnit_Ô.2 hu_val : IsUnit u').map (scalar Unit)) (by simp [hu'_star])
  let c : Ô E := g () ()
  have hc : star c * u' * c = 1 := by simpa [Matrix.mul_apply] using congrFun₂ hg () ()
  have h_norm : star (star c * u') * (star c * u') = u' := by
    rw [star_mul', star_star, hu'_star]
    linear_combination u' * hc
  exact ⟨.mkOfMulEqOne (star c * u') c hc, by simpa using congrArg Subtype.val h_norm⟩

/-- For a field `E` with a primitive root of unity of order 5040, a chosen element `ε` of `Ô` with
`star ε * ε = -1`, as a unit with inverse `-star ε`. It exists by
`New.exists_unit_star_mul_self_eq`. -/
noncomputable def Weil.normNegOne {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [HasEnoughRootsOfUnity E 5040] : (Ô E)ˣ :=
  have h_norm := exists_unit_star_mul_self_eq (u := -1) (by simp) (by simp)
  Units.mkOfMulEqOne h_norm.choose (-star h_norm.choose.val) (by
    ext1
    rw [mul_neg]
    change -(h_norm.choose.val.val * star h_norm.choose.val.val) = (1 : 𝔸f E)
    grind)

/-- The element `normNegOne` satisfies `star ε * ε = -1`. -/
@[simp]
lemma star_normNegOne_mul_self {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [HasEnoughRootsOfUnity E 5040] :
    star Weil.normNegOne.val.val * Weil.normNegOne.val.val = (-1 : 𝔸f E) := by
  simpa [Weil.normNegOne] using (exists_unit_star_mul_self_eq (E := E) (u := -1) (by simp)
    (by simp)).choose_spec

end New

end OrthonormalFrame

/-!
## Hilbert 90 for finite ideles

`New.hilbert90_finite_idele` is Hilbert's Theorem 90 for the finite adeles of `L` and an
automorphism `σ` of `L/K`, acting through `New.adeleMap`, deduced from Tau Ceti's
`RingEquiv.exists_isUnit_mul_finiteAdeleEquiv_eq`.
-/

section IdeleHilbert90

open AlgEquiv TauCeti.GlobalNumberFields

namespace New

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] {σ : Gal(L/K)} {u : 𝔸f L}

/-- The `i`-th iterate of the action of `σ` on finite adeles is the action of `σ ^ i`. -/
lemma adeleMap_gal_pow (i : ℕ) :
    adeleMap (σ : L →+* L) ^ i = adeleMap (↑(σ ^ i) : L →+* L) :=
  (map_pow galAdeleHom σ i).symm

/-- Hilbert's Theorem 90 for finite ideles. Let `σ ∈ Gal(L/K)` have order `n`, and let the finite
adele `u` of `L` have norm `∏_{i < n} σ ^ i u = 1`. Then `u * σ c = c` for some invertible finite
adele `c`.

This is a special case of [Milne, *Class Field Theory*
(Chapter VII, Corollary 2.6 (a), p. 206)][milne-cft2020]. -/
lemma hilbert90_finite_idele
    (hu : ∏ i ∈ Finset.range (orderOf σ), adeleMap (↑(σ ^ i) : L →+* L) u = 1) :
    ∃ c : 𝔸f L, IsUnit c ∧ u * adeleMap (σ : L →+* L) c = c := by
  have h_eq (τ : Gal(L/K)) (y : 𝔸f L) :
      finiteAdeleEquiv L L τ.toRingEquiv y = adeleMap (τ : L →+* L) y :=
    congrFun (adeleMap_eq_of_continuous (τ : L →+* L) (finiteAdeleEquiv L L τ.toRingEquiv)).symm y
  have hu' : ∏ i ∈ Finset.range (orderOf (σ : L ≃+* L)),
      finiteAdeleEquiv L L ((σ : L ≃+* L) ^ i) u = 1 := by
    rw [orderOf_toRingEquiv]
    simpa only [← toRingEquiv_pow, h_eq] using hu
  simpa only [h_eq] using (σ : L ≃+* L).exists_isUnit_mul_finiteAdeleEquiv_eq hu'

end New

end IdeleHilbert90
