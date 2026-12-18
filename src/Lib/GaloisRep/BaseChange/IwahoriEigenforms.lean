module

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.Matching
import TauCeti.RingTheory.Hilbert90.UpperUnitriangular
import TauCeti.RingTheory.Valuation.Basic
public import Lib.GaloisRep.BaseChange.PrimeDegreeTransfer
public import Lib.GaloisRep.LocalGlobal.LocalFormTypes
import Lib.Adelic.Landherr
import Lib.GaloisRep.BaseChange.StepMatchingPairs
import Lib.GaloisRep.Hilbert90.TameActions
import Lib.General.LinearAlgebra.Eigenvalues
import Lib.LocalGL.Iwahori.HeckeDegrees
import Lib.LocalGL.Iwahori.QuadraticRelation

/-!
# Hilbert 90 for the pro-p Iwahori group and base change of Iwahori eigenforms

`F` is a valued field with compact ring of integers, and `σ` is an isometric endomorphism with
`σ ^ p = 1`. `New.proIwahori` is the pro-`p` Iwahori subgroup of `GL n F`, the matrices that are
upper unitriangular modulo the maximal ideal. `New.twistedNorm τ p δ = δ * τ δ * ⋯ * τ ^ (p - 1) δ`
is the twisted norm. The file proves a Hilbert 90 statement and a matching of dominant double cosets
for this group. These local results give matching local data at a place with exactly one place above
it.

## Main definitions and results

* `New.exists_coboundary_proIwahori`: if some integer of `F` has `σ`-trace `1`, an element of
  `New.proIwahori` of norm `1` is a coboundary `t * (σ t)⁻¹` with `t` in `New.proIwahori`.
* `New.proIwahori_doubleCoset_match`: the double cosets of a strictly dominant diagonal matrix over
  `F` and of its norm over the fixed field correspond under `γ ↦ z γ` for a polynomial `z`
  (`New.IsIwahoriMatchingPolynomial`).
* `New.isLocalMatching_proIwahori`: the indicator functions of the double cosets `K N(t) K` at `w`
  and `K' t K'` at `u` are matching local data (`New.IsLocalMatching`). It globalises
  `New.proIwahori_doubleCoset_match` and `New.exists_coboundary_proIwahori`.
* `New.exists_baseChange_isIwahoriEigen`: feeding these into
  `New.exists_isWeakBaseChange_of_matching` gives a base change whose eigencharacter at `u` is that
  of `f` at `w` composed with `N`.

Notions from other files:
* `New.IsStep E' μ`: a step `E'/E`. The field `E` contains a primitive `5040`-th root of unity,
  `E'` is a CM field Galois over `E` of prime degree with an integer of trace `1`, and `μ` is the
  character of the finite ideles of `E` that goes with the extension.
* `New.locIdele`: the homomorphism that sends `x` in the units of the completion at `v` to the
  finite idele with component `x` at `v` and `1` elsewhere.
* `New.iwahoriDoubleCoset t`: the double coset `K t K` of the diagonal matrix `t`, where `K` is
  `New.proIwahori`.
* `New.diagGL t`: the diagonal matrix with the units `t i` on the diagonal, as an element of `GL`.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

@[expose] public section

namespace New

/-!
## Hilbert 90 and matching of dominant double cosets

The matching uses that such a double coset is `σ`-conjugate into the torus
(`New.exists_inv_mul_mul_map_eq_diagGL_mul`) and that the eigenvalues are told apart by their
valuations.
-/

section IwahoriMatching

open Matrix WithZero Valued Polynomial GeneralLinearGroup DoubleCoset Finset Function

variable {F F' : Type*} {N : ℕ} [Field F] {σ : F →+* F} {p : ℕ}
  [Valued F ℤᵐ⁰] [Field F'] [Valued F' ℤᵐ⁰] [CompactSpace 𝒪[F']]

/-- Let `σ` be an endomorphism of `F` that keeps the valuation. Then `g ∈ GL N F` lies in the
pro-`p` Iwahori subgroup `New.proIwahori` exactly when `σ g`, with `σ` applied to the entries,
does. -/
lemma map_mem_proIwahori_iff_of_isometry (hv : ∀ x : F, v (σ x) = v x) {g : GL (Fin N) F} :
    g.map σ ∈ proIwahori ↔ g ∈ proIwahori :=
  map_mem_proIwahori_iff_of_isEquiv (.of_eq (Valuation.ext hv : v.comap σ = v))

lemma v_ringHom_pow_apply (hv : ∀ x : F, v (σ x) = v x) (i : ℕ) (x : F) :
    v ((σ ^ i) x) = v x :=
  v.map_pow_apply_of_forall_map_eq hv i x

/-- Hilbert 90 for the pro-`p` Iwahori subgroup `New.proIwahori` of `GL N F`. Let `σ` be an
endomorphism of `F` that keeps the valuation, with `σ ^ p = 1`, and let `c` be an integer of `F`
with trace `∑ i < p, σ ^ i c = 1`. If `s ∈ proIwahori` has twisted norm
`s * σ s * ⋯ * σ ^ (p - 1) s = 1` (`New.twistedNorm`, with `σ` acting on the entries), then
`s * σ t = t` for some `t ∈ proIwahori`. -/
lemma exists_coboundary_proIwahori (hv : ∀ x : F, v (σ x) = v x) (hσ : σ ^ p = 1) {c : F}
    (hc_int : v c ≤ 1) (hc_trace : ∑ i ∈ range p, (σ ^ i) c = 1)
    {s : GL (Fin N) F} (hs_mem : s ∈ proIwahori) (hs_norm : twistedNorm (.map σ) p s = 1) :
    ∃ t ∈ proIwahori, s * t.map σ = t := by
  have _ := hσ
  have hσA : (Valued.v (R := F)).valuationSubring.comap σ =
      (Valued.v (R := F)).valuationSubring := by
    ext x
    simp [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff, hv]
  rw [proIwahori_eq_map_iwahoriOne] at hs_mem ⊢
  exact TauCeti.exists_mul_map_eq_of_twistedNorm_eq_one_map_iwahoriOne hσA (c := ⟨c, hc_int⟩)
    hc_trace hs_mem (by rwa [MonoidHom.twistedNorm_eq_list_prod_iterate])

variable (σ p) in
/-- The polynomial `z` over `F` matches the double cosets `K' s K'` over `F'` and `K t K` over `F`
at the polynomial `P`. Here `K`, `K'` are the pro-`p` Iwahori subgroups `New.proIwahori`, the
double cosets are `New.iwahoriDoubleCoset`, twisted norms (`New.twistedNorm`) are taken with the
endomorphism `σ` of `F` and length `p`, and `ι : F' →+* F`. In the last two fields `γ` has
characteristic polynomial `P` and `a = z γ`. -/
structure IsIwahoriMatchingPolynomial (ι : F' →+* F) (s : Fin N → F'ˣ) (t : Fin N → Fˣ)
    (P z : F[X]) : Prop where
  /-- The twisted norm `z * σ z * ⋯ * σ ^ (p - 1) z` is `X` modulo `P`. -/
  dvd_twistedNorm_sub_X : P ∣ twistedNorm (Polynomial.map σ) p z - X
  /-- If `γ = ι x` and `γ` is the twisted norm of `a`, then `x ∈ K' s K'` exactly when
  `a ∈ K t K`. -/
  mem_iwahoriDoubleCoset_iff : ∀ γ a : GL (Fin N) F, γ.val.charpoly = P → a.val = aeval γ.val z →
    ∀ x : GL (Fin N) F', x.map ι = γ → twistedNorm (GeneralLinearGroup.map σ) p a = γ →
      (x ∈ iwahoriDoubleCoset s ↔ a ∈ iwahoriDoubleCoset t)
  /-- Every `δ ∈ K t K` with twisted norm `γ` has `a⁻¹ * δ ∈ K`, so it lies in the coset `a K`. -/
  inv_mul_mem_proIwahori : ∀ γ a : GL (Fin N) F, γ.val.charpoly = P → a.val = aeval γ.val z →
    ∀ δ ∈ iwahoriDoubleCoset t, twistedNorm (GeneralLinearGroup.map σ) p δ = γ →
      a⁻¹ * δ ∈ proIwahori

/-- Matching at pro-`p` Iwahori level. Let `σ` be an endomorphism of `F` that keeps the
valuation, with `σ ^ p = 1` and `p > 0`. Let `ι : F' →+* F` be a map whose image holds the points
fixed by `σ` (`h_range`), along which `v` restricts to a valuation equivalent to that of `F'`
(`h_val`), and such that every `x` with `v (ι x - 1) < 1` has `ι x = ∏ i < p, σ ^ i y` for a unit
`y` with `v (y - 1) < 1` (`h_norms`). Let `t` over `F` and `s` over `F'` have strictly increasing
valuations, with `ι (diagGL s)` the twisted norm (`New.twistedNorm`) of `diagGL t`. Let `P` be the
characteristic polynomial of `ι x` for `x` in `K' s K'`, or of the twisted norm of a point of
`K t K` (`New.iwahoriDoubleCoset`, with `K`, `K'` the groups `New.proIwahori`). Then some polynomial
`z` matches the two double cosets at `P` (`New.IsIwahoriMatchingPolynomial`): its twisted norm is
`X` modulo `P`, and for `γ` with characteristic polynomial `P` and `a = z γ`, (a) if `γ = ι x` is
the twisted norm of `a`, then `x ∈ K' s K' ↔ a ∈ K t K`; (b) every `δ ∈ K t K` with twisted norm `γ`
lies in `a K`. -/
lemma proIwahori_doubleCoset_match [CompactSpace 𝒪[F]]
    (hv : ∀ x : F, v (σ x) = v x) (hσ : σ ^ p = 1) (hp : 0 < p)
    {ι : F' →+* F}
    (h_range : ∀ x : F, σ x = x → x ∈ ι.range) (h_val : (v.comap ι).IsEquiv v)
    (h_norms : ∀ x : F', v (ι x - 1) < 1 → ∃ y : Fˣ,
      v (y.val - 1) < 1 ∧ ∏ i ∈ range p, (σ ^ i) y = ι x)
    {t : Fin N → Fˣ} {s : Fin N → F'ˣ} (ht_mono : StrictMono fun i : Fin N ↦ v (t i).val)
    (hs_mono : StrictMono fun i : Fin N ↦ v (s i).val)
    (hs_norm : (diagGL s).map ι = twistedNorm (GeneralLinearGroup.map σ) p (diagGL t)) (P : F[X])
    (hP : P ∈ (fun γ : GL (Fin N) F ↦ γ.val.charpoly) ''
      (GeneralLinearGroup.map ι '' iwahoriDoubleCoset s ∪
        twistedNorm (GeneralLinearGroup.map σ) p '' iwahoriDoubleCoset t)) :
    ∃ z : F[X], IsIwahoriMatchingPolynomial σ p ι s t P z := by
  have _ := hs_mono
  have htn : twistedNorm (GeneralLinearGroup.map (n := Fin N) σ) p =
      MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p :=
    (_root_.funext (MonoidHom.twistedNorm_eq_list_prod_iterate (GeneralLinearGroup.map σ) p)).symm
  simp only [iwahoriDoubleCoset, proIwahori_eq_map_iwahoriOne, diagGL_eq_tauCeti,
    htn] at hs_norm hP
  obtain ⟨z, hz⟩ := TauCeti.exists_iwahoriMatchingPolynomial hv hσ hp h_range h_val h_norms
    ht_mono hs_norm P hP
  refine ⟨z, ?_, ?_, ?_⟩
  · have hdvd := hz.dvd_twistedNorm_sub_X
    rwa [MonoidHom.twistedNorm_eq_list_prod_iterate] at hdvd
  · intro γ a hγ ha x hx ha_norm
    simp only [iwahoriDoubleCoset, proIwahori_eq_map_iwahoriOne, diagGL_eq_tauCeti,
      htn] at ha_norm ⊢
    exact hz.mem_doubleCoset_iff γ a hγ ha x hx ha_norm
  · intro γ a hγ ha δ hδ hδ_norm
    simp only [iwahoriDoubleCoset, proIwahori_eq_map_iwahoriOne, diagGL_eq_tauCeti,
      htn] at hδ hδ_norm ⊢
    exact hz.inv_mul_mem_map_iwahoriOne γ a hγ ha δ hδ hδ_norm

end IwahoriMatching

/-!
## Base change of Iwahori eigenforms at a place with one place above

Base change of Iwahori eigenforms along a step `E'/E` (`New.IsStep E' μ`), at a split place `w` of
`E` where `μ` is trivial and that has exactly one place `u` of `E'` above it, also split. `N` is the
local norm from `(LocField u)ˣ` to `(LocField w)ˣ`.

`New.proIwahori` is the pro-`p` Iwahori subgroup; `New.dominantTorus` the diagonal `t` with
non-decreasing absolute values; `New.IsIwahoriEigen ρ ξ f` says that `f ≠ 0` is fixed by
`New.proIwahori` and that the average of `ρ t f` over it is `ξ t • f` for dominant `t`. For a family
`θ` of `r` characters, `New.torusChar θ` is the character `t ↦ ∏ i, θ i (t i) * |t i| ^ (r - 1 - i)`
of the diagonal torus.
-/

section BaseChangeEigenchar

open Matrix Polynomial Valued Finset Patching

variable {E E' : Type} [Field E] [CMType E] [Field E'] [Algebra E E'] [CMTypeOver E E'] {m : Type _}
  {μ : (𝔸f E)ˣ →* ℂˣ} [Fintype m] [DecidableEq m] {u : FinPlace E'} [hμ : IsStep E' μ]
  {hw : (u.below E).IsSplit} (hu : u.IsSplit)

/-- At a place `u` of `E'` fixed by `τ`, the component at `u` of the `i`-th iterate of `τ` on
finite adeles is the `i`-th iterate of the local action `locMap τ hs` of `τ` on the completion at
`u`, applied to the component at `u`. -/
lemma iterate_adeleMap_apply {τ : Gal(E'/E)} (hs : u.comap τ = u) (i : ℕ) (x : 𝔸f E') :
    (adeleMap τ)^[i] x u = (locMap (τ : E' →+* E') hs)^[i] (x u) :=
  (Function.Semiconj.iterate_right (f := fun x : 𝔸f E' ↦ x u) (adeleMap_apply _ hs) i).eq x

/-- Local norms are onto the `1`-units at a place with one place above. Let `E'/E` be a step, `u`
the only place of `E'` above `w = u.below E` (`h_unique`), and `τ ≠ 1` fix `u`. Then every `x` at
`w` with `v (x - 1) < 1` is a norm `∏ i < [E' : E], (σ ^ i) y` of a unit `y` at `u` with
`v (y - 1) < 1`, where `σ = locMap τ hs` is the action of `τ` on the completion at `u`. -/
lemma exists_local_norm_eq
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u)
    {μ : (𝔸f E)ˣ →* ℂˣ} [IsStep E' μ] {τ : Gal(E'/E)} (hτ : τ ≠ 1)
    (hs : u.comap τ = u) (x : LocField (u.below E))
    (hx : v (locMap (algebraMap E E') rfl x - 1 : LocField u) < 1) :
    ∃ y : (LocField u)ˣ,
      v (y.val - 1) < 1 ∧
      ∏ i ∈ range (Module.finrank E E'), (locMap (τ : E' →+* E') hs ^ i) y =
        locMap (algebraMap E E') rfl x := by
  -- The integral adele `a` that is `x - 1` at `u` and `0` elsewhere is fixed by `τ` and reduces to
  -- `0` at every place, so `τ` is tame at level `a`; then `1 + a` is a norm of some `z ≡ 1`.
  obtain ⟨C, -, h_tame⟩ := exists_isTameAtLevel_intAdeleMap hτ
  set ι : LocField (u.below E) →+* LocField u := locMap (algebraMap E E') rfl
  let a : Ô E' :=
    ⟨singleAdele u (ι x - 1), by simpa +contextual [mem_Ô, ← and_forall_ne u] using hx.le⟩
  have ha_red : ∀ o : FinPlace E', reduceAt o a = 0 := by
    simp +contextual [hx, a, ← and_forall_ne u]
  -- `a` comes from the adele of `E` that is `x - 1` at `w`, as `u` is the only place above `w`
  have ha_range : a.val ∈ (finAdeleIncl E E').range := by
    refine ⟨singleAdele _ (x - 1), ?_⟩
    simp +contextual [DFunLike.ext_iff, ← and_forall_ne u, a, ι, h_unique, adeleMap_apply]
  have ha_fixed : intAdeleMap (τ : E' →+* E') a = a :=
    Subtype.ext (mem_range_finAdeleIncl_iff.mp ha_range τ)
  have h_unit : IsUnit (1 + a) := by
    simp [v.map_one_add_of_lt, ← reduceAt_eq_zero, ha_red]
  obtain ⟨z, hz_one, -, hz⟩ := (h_tame a ha_fixed fun o _ _ ↦
    ha_red o).exists_prod_range_pow_apply_eq
    (.inr isProfiniteRing_intAdeles) h_unit (by simp [ha_fixed]) (by simp)
  refine ⟨z.map ((evalAt u).domRestrict (Ô E')).toMonoidHom, ?_, ?_⟩
  · -- `z ≡ 1` modulo `a`, and `a` reduces to `0` at `u`
    have h_red : reduceAt u a ∣ reduceAt u ((z : Ô E') - 1) := map_dvd (reduceAt u) hz_one
    rw [ha_red u, zero_dvd_iff, reduceAt_eq_zero] at h_red
    simpa using h_red
  · -- read the norm equation `∏ (τ ^ i) z = 1 + a` at `u`
    simpa [iterate_adeleMap_apply hs, a] using congrArg (fun b : Ô E' ↦ evalAt u (b : 𝔸f E')) hz

include hμ in
/-- At a place `u` of `E'` fixed by `τ`, the local action `locMap τ hs` of `τ` on the completion
at `u` has order dividing `[E' : E]`. -/
private lemma locMap_pow_finrank_eq_one {τ : Gal(E'/E)} (hs : u.comap τ = u) :
    locMap (τ : E' →+* E') hs ^ Module.finrank E E' = 1 := by
  -- Read `adeleMap τ ^ [E' : E] = 1` at `u` on the adele that is `x` at `u` and `0` elsewhere.
  refine RingHom.ext fun x ↦ ?_
  simpa [iterate_adeleMap_apply hs] using congrArg
    (fun φ : 𝔸f E' →+* 𝔸f E' ↦ φ (singleAdele u x) u) (adeleMap_pow_finrank_eq_one (σ := τ))

include hμ in
/-- Fixed points of the local action come from below. Let `E'/E` be a step (so Galois of prime
degree), `u` the only place of `E'` above `w = u.below E` (`h_unique`), and `τ ≠ 1` fix `u`. Then
every `x` in the completion at `u` fixed by the local action `locMap τ hs` of `τ` is the image of an
element of the completion at `w`. -/
private lemma mem_range_locMap_of_locMap_eq_self
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u) {τ : Gal(E'/E)}
    (hτ : τ ≠ 1) (hs : u.comap τ = u) {x : LocField u} (hx : locMap (τ : E' →+* E') hs x = x) :
    x ∈ (locMap (algebraMap E E') rfl : LocField (u.below E) →+* LocField u).range := by
  -- The adele that is `x` at `u` and `0` elsewhere is fixed by `τ`, as `τ` fixes `u` and moves
  -- no other place onto `u`. So it comes from a finite adele `y` of `E`, and `x` is the image of
  -- the component of `y` at `w`.
  have h_single : adeleMap (τ : E' →+* E') (singleAdele u x) = singleAdele u x := by
    ext1 o
    obtain rfl | ho := eq_or_ne o u
    · simp [hx, hs, adeleMap_apply]
    · have h_comap_ne : FinPlace.comap (τ : E' →+* E') o ≠ u := by
        rwa [Ne, ← h_unique, below_comap, h_unique]
      simp [h_comap_ne, ho, adeleMap_apply]
  obtain ⟨y, _⟩ : singleAdele u x ∈ (finAdeleIncl E E').range :=
    mem_range_finAdeleIncl_of_adeleMap_eq hτ h_single
  exact ⟨y (u.below E), by simp_all [← adeleMap_apply]⟩

include hμ in
/-- The local norm as a product of conjugates. At a place `u` of `E'` fixed by `τ ≠ 1`, along a step
`E'/E`, the local norm of `y`, mapped into the completion at `u`, is the product of the conjugates
`(σ ^ i) y`, `i < [E' : E]`, where `σ = locMap τ hs`. -/
private lemma locMap_localNorm_eq_prod {τ : Gal(E'/E)} (hτ : τ ≠ 1) (hs : u.comap τ = u)
    (y : (LocField u)ˣ) :
    locMap (algebraMap E E') rfl (localNorm E u y : LocField (u.below E)) =
      ∏ i ∈ range (Module.finrank E E'), (locMap (τ : E' →+* E') hs ^ i) (y : LocField u) := by
  -- The local norm is the component at `w` of the adelic norm of the idele `y` at `u`, and the
  -- adelic norm is the product of the Galois conjugates, which are the powers of `τ`.
  have h_unfold : (localNorm E u y : LocField (u.below E)) =
      adeleNorm E E' (locIdele u y : 𝔸f E') (u.below E) := rfl
  rw [h_unfold, ← adeleMap_apply, finAdeleIncl_adeleNorm, ← evalAt_apply, map_prod (evalAt u),
    prod_range, ← (bijective_pow_of_ne_one_of_prime_finrank hτ).prod_comp]
  simp [← adeleMap_gal_pow, iterate_adeleMap_apply hs]

include hμ in
/-- Cocycles split at pro-`p` Iwahori level at a place `u` fixed by `τ ≠ 1`, along a step `E'/E`.
Let `ρ` be a retraction of `embedAtSplit hu` at the places above `u.below E` and its conjugate
(`New.IsLocalRetraction`) that carries `galoisGf τ` to the entrywise action of `σ = locMap τ hs`.
Then at the level of the `δ` with `ρ δ ∈ proIwahori`, every `galoisGf τ`-cocycle is a coboundary on
those places (`New.CocyclesSplit`). -/
private lemma cocyclesSplit_comap_proIwahori {τ : Gal(E'/E)} (hτ : τ ≠ 1) (hs : u.comap τ = u)
    {ρ : Gf E' m →* GL (Fin (Fintype.card m)) (LocField u)}
    (hρ_retr : IsLocalRetraction (embedAtSplit hu) ρ (placesAbove E' {u.below E}))
    (hρ_gal : ∀ δ : Gf E' m, ρ (galoisGf τ δ) = (ρ δ).map (locMap (τ : E' →+* E') hs)) :
    CocyclesSplit (Module.finrank E E') (idem (placesAbove E' {u.below E})) (proIwahori.comap ρ)
      (galoisGf τ) := by
  -- Tameness at level `0` gives an integral adele `c` of trace `1`, so the component of `c` at `u`
  -- has `σ`-trace `1`, and a cocycle at `u` is a coboundary `t` there
  -- (`exists_coboundary_proIwahori`). Then `embedAtSplit hu t` splits the cocycle.
  intro δ hδ h_cocycle
  set σ : LocField u →+* LocField u := locMap (τ : E' →+* E') hs
  obtain ⟨C, -, h_tame⟩ := exists_isTameAtLevel_intAdeleMap hτ
  obtain ⟨-, ⟨c, hc_dvd⟩, -⟩ := h_tame 0 (by simp) (by simp)
  have hc_sum : ∑ i ∈ range (Module.finrank E E'), (intAdeleMap (τ : E' →+* E') ^ i) c = 1 := by
    rwa [zero_dvd_iff, sub_eq_zero] at hc_dvd
  have h_trace : ∑ i ∈ range (Module.finrank E E'), (σ ^ i) (c.val u) = 1 := by
    simpa [iterate_adeleMap_apply hs] using congrArg (fun b : Ô E' ↦ evalAt u (b : 𝔸f E')) hc_sum
  have hδ_norm : twistedNorm (.map σ) (Module.finrank E E') (ρ δ) = 1 := by
    rw [← map_twistedNorm ρ hρ_gal, h_cocycle, map_one]
  obtain ⟨t, _, ht_eq⟩ : ∃ t ∈ proIwahori, ρ δ * t.map σ = t :=
    exists_coboundary_proIwahori (v_locMap_eq_of_surjective _ hs τ.surjective)
      (locMap_pow_finrank_eq_one hs) (mem_Ô.mp c.prop u) h_trace hδ hδ_norm
  obtain ⟨h_supp, h_retract, h_ker⟩ := hρ_retr
  refine ⟨embedAtSplit hu t, ?_, ?_, ?_⟩
  · -- `ρ` retracts `embedAtSplit hu`, so the component at `u` is `t ∈ proIwahori`
    rwa [Subgroup.mem_comap, h_retract]
  · -- `embedAtSplit hu t` is `1` off the places above `w`
    rw [← idem_compl, idem_smul_eq_iff_mem_trivialOn]
    simpa [Gf.trivialOn, Gf.supportedOn, Subgroup.mem_iInf] using h_supp t
  · -- above `w`, being trivial means lying in the kernel of `ρ`, and `t⁻¹ * ρ δ * σ t = 1`
    rw [idem_smul_eq_iff_mem_trivialOn, ← h_ker, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
      hρ_gal, h_retract, mul_assoc, ht_eq, inv_mul_cancel]

/-- At a place `u` of `E'` fixed by `τ`, the twisted norm under `τ` of the adelic polynomial
`1 + idem {u} • (y - 1)`, which is `y` at `u` and `1` elsewhere, read at `u`, is the twisted norm
under the local action `locMap τ hs` of `y` read at `u`. -/
private lemma map_evalAt_twistedNorm_one_add_idem_smul {τ : Gal(E'/E)} (hs : u.comap τ = u)
    (p : ℕ) (y : (𝔸f E')[X]) :
    (twistedNorm (.map (adeleMap (τ : E' →+* E'))) p (1 + idem {u} • (y - 1))).map (evalAt u) =
      twistedNorm (.map (locMap (τ : E' →+* E') hs)) p (y.map (evalAt u)) := by
  -- Both sides are products of conjugates; compare them factor by factor and coefficient by
  -- coefficient.
  simp only [twistedNorm_map_eq_prod, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ext k
  simp [iterate_adeleMap_apply hs]

variable (hw) in
include hμ hw in
/-- Let `E'/E` be a step with character `μ`, and `u` a finite place of `E'` above the split place
`w = u.below E` (`hw`) with `μ` trivial at `w` (`hμ_loc`), such that `u` is the only place of `E'`
above `w` (`h_unique`) and is fixed by `τ : Gal(E'/E)` (`hs`). For a finite type `m`, let `ρ` and
`r` be the local components at `u` and `w` of `Gf E' m` and `Gf E m`, carrying `galoisGf τ` to
`locMap τ hs` (`hρ_gal`), agreeing with the renumbered component at `u` (`hρ_val`), preserving
characteristic polynomials (`hρ_charpoly`), and commuting with `baseChangeGf` (`hρ_baseChange`).
Given `g : Gf E' m`, diagonal entries `s` at `w` and `t` at `u`, and a polynomial
`z : (LocField u)[X]` matching the double cosets of `s` and `t` at the characteristic polynomial of
`g` at `u` (`IsIwahoriMatchingPolynomial`, `hz`), there is an adelic norm root `z' : (𝔸f E')[X]`
above `{w}` for the characteristic polynomial of `g` such that for all `γ a : Gf E' m` with the
same characteristic polynomial as `g` and
`IsRootQuotient γ (idem (placesAbove E' {w}) • z') a.val`, (a) for every `x : Gf E m` with
`baseChangeGf x = γ` and `twistedNorm (galoisGf τ) (Module.finrank E E') a = γ`, the indicator of
`iwahoriDoubleCoset s` at `r x` equals that of `iwahoriDoubleCoset t` at `ρ a`, and (b) for every
`δ : Gf E' m` of twisted norm `γ` with `((iwahoriDoubleCoset t).indicator 1 ∘ ρ) δ ≠ 0`, we have
`a⁻¹ * δ ∈ proIwahori.comap ρ`. -/
private lemma exists_normRoot_of_isIwahoriMatchingPolynomial
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u)
    (hμ_loc : ∀ x : (LocField (FinPlace.below E u))ˣ, μ (locIdele (u.below E) x) = 1)
    {τ : Gal(E'/E)} (hs : u.comap τ = u)
    {ρ : Gf E' m →* GL (Fin (Fintype.card m)) (LocField u)}
    {r : Gf E m →* GL (Fin (Fintype.card m)) (LocField (u.below E))}
    (hρ_gal : ∀ δ : Gf E' m, ρ (galoisGf τ δ) = (ρ δ).map (locMap (τ : E' →+* E') hs))
    (hρ_val : ∀ g : Gf E' m, (ρ g).val =
      reindexAlgEquiv (LocField u) (LocField u) (Fintype.equivFin m) (g.atPlace u).val)
    (hρ_charpoly :
      ∀ g : Gf E' m, (ρ g).val.charpoly = (↑↑g : Matrix m m (𝔸f E')).charpoly.map (evalAt u))
    (hρ_baseChange : ∀ x : Gf E m, ρ (baseChangeGf x) = (r x).map (locMap (algebraMap E E') rfl))
    {s : Fin (Fintype.card m) → (LocField (u.below E))ˣ}
    {t : Fin (Fintype.card m) → (LocField u)ˣ} {g : Gf E' m} {z : (LocField u)[X]}
    (hz : IsIwahoriMatchingPolynomial (locMap (τ : E' →+* E') hs) (Module.finrank E E')
      (locMap (algebraMap E E') rfl) s t ((↑↑g : Matrix m m (𝔸f E')).charpoly.map (evalAt u)) z) :
    ∃ z' : (𝔸f E')[X],
      IsNormRoot m (adeleMap (τ : E' →+* E')) (Module.finrank E E')
        (idem (placesAbove E' {u.below E})) (kerCompNorm E' μ)
        (↑↑g : Matrix m m (𝔸f E')).charpoly z' ∧
      ∀ γ a : Gf E' m,
        (↑↑γ : Matrix m m (𝔸f E')).charpoly = (↑↑g : Matrix m m (𝔸f E')).charpoly →
        IsRootQuotient γ (idem (placesAbove E' {u.below E}) • z') a.val →
        (∀ x : Gf E m, baseChangeGf x = γ →
          twistedNorm (galoisGf τ) (Module.finrank E E') a = γ →
          ((iwahoriDoubleCoset s).indicator (1 : GL _ _ → ℂ) ∘ r) x =
            ((iwahoriDoubleCoset t).indicator (1 : GL _ _ → ℂ) ∘ ρ) a) ∧
        ∀ δ : Gf E' m, twistedNorm (galoisGf τ) (Module.finrank E E') δ = γ →
          ((iwahoriDoubleCoset t).indicator (1 : GL _ _ → ℂ) ∘ ρ) δ ≠ 0 →
          a⁻¹ * δ ∈ proIwahori.comap ρ := by
  classical
  set σ : LocField u →+* LocField u := locMap (τ : E' →+* E') hs
  obtain ⟨_, hz_iff, hz_coset⟩ := hz
  -- Lift `z` to an adelic `y`; `1 + idem {u} • (y - 1)` is `y` at `u` and `1` elsewhere.
  obtain ⟨y, rfl⟩ := map_surjective (evalAt u) (fun x ↦ ⟨singleAdele u x, by simp⟩) z
  have h_dvd : (↑↑g : Matrix m m (𝔸f E')).charpoly.map (evalAt u) ∣
      (twistedNorm (.map (adeleMap τ)) (Module.finrank E E') (1 + idem {u} • (y - 1))).map
        (evalAt u) - X := by
    rwa [map_evalAt_twistedNorm_one_add_idem_smul hs]
  have hz_off : ∀ u' : FinPlace E', u'.below E ∉ ({u.below E} : Set (FinPlace E)) →
      (1 + idem {u} • (y - 1)).map (evalAt u') = 1 := by simp_all
  -- A root at `u` alone is a root above `w` and its conjugate (`h_root`), and the unitary `a`
  -- that it attaches to `γ` has component `y(γ)` at `u` (`h_comp`).
  obtain ⟨h_root, h_comp⟩ :=
    hμ.isNormRoot_of_one_side (n := m) (T := {u.below E}) rfl (by simpa using hμ_loc)
      (by simpa using hw) hz_off (by simpa [h_unique] using h_dvd)
  refine ⟨1 + idem {u} • (y - 1), h_root, fun γ a hγ ha ↦ ?_⟩
  have ha_u : (ρ a).val = aeval (ρ γ).val (y.map (evalAt u)) := by
    rw [hρ_val a, hρ_val γ, aeval_algHom_apply, h_comp γ a ha u rfl]
    simp
  have hγ_u : (ρ γ).val.charpoly = (↑↑g : Matrix m m (𝔸f E')).charpoly.map (evalAt u) := by
    rw [hρ_charpoly, hγ]
  have h_norm_u (b : Gf E' m) (hb : twistedNorm (galoisGf τ) (Module.finrank E E') b = γ) :
      twistedNorm (.map σ) (Module.finrank E E') (ρ b) = ρ γ := by
    rw [← map_twistedNorm ρ hρ_gal, hb]
  refine ⟨fun x hx hNm ↦ ?_, fun δ hδ_norm hδ_ne ↦ ?_⟩
  · -- (a): `x` is in the double coset of `s` at `w` iff `a` is in that of `t` at `u`
    exact if_congr
      (hz_iff _ _ hγ_u ha_u _ (by rw [← hx, hρ_baseChange]) (h_norm_u a hNm)) rfl rfl
  · -- (b): a point `δ` of the double coset of `t` of norm `γ` lies in `a * proIwahori`
    simpa using hz_coset _ _ hγ_u ha_u _ (Set.mem_of_indicator_ne_zero hδ_ne)
      (h_norm_u δ hδ_norm)

/-- The indicators of `K N(t) K` (through `r`) and of `K t K` (through `ρ`) are a matching pair
above `w = u.below E` (`New.IsMatchingPairAbove`), for `t` with strictly increasing `v (t i)`. Here
`K = proIwahori`, `N(t) = localNorm E u ∘ t`, and `ρ`, `r` are the components at `u` and `w` of the
adelic groups `Gf E' m` and `Gf E m` (`baseChangeGf` maps `Gf E m` into `Gf E' m`), renumbered: `ρ`
carries `galoisGf τ` to `locMap τ hs`, keeps characteristic polynomials, and sends a base change to
`r` followed by the inclusion of the completion at `w`. -/
private lemma isMatchingPairAbove_proIwahori
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u)
    (hμ_loc : ∀ x : (LocField (FinPlace.below E u))ˣ, μ (locIdele (u.below E) x) = 1)
    (hw : (u.below E).IsSplit) {τ : Gal(E'/E)} (hτ : τ ≠ 1) (hs : u.comap τ = u)
    {ρ : Gf E' m →* GL (Fin (Fintype.card m)) (LocField u)}
    {r : Gf E m →* GL (Fin (Fintype.card m)) (LocField (u.below E))}
    (hρ_gal : ∀ δ : Gf E' m, ρ (galoisGf τ δ) = (ρ δ).map (locMap (τ : E' →+* E') hs))
    (hρ_val : ∀ g : Gf E' m, (ρ g).val =
      reindexAlgEquiv (LocField u) (LocField u) (Fintype.equivFin m) (g.atPlace u).val)
    (hρ_charpoly :
      ∀ g : Gf E' m, (ρ g).val.charpoly = (↑↑g : Matrix m m (𝔸f E')).charpoly.map (evalAt u))
    (hρ_baseChange : ∀ x : Gf E m, ρ (baseChangeGf x) = (r x).map (locMap (algebraMap E E') rfl))
    {t : Fin (Fintype.card m) → (LocField u)ˣ}
    (ht : StrictMono fun i : Fin (Fintype.card m) ↦ v (t i : LocField u)) :
    IsMatchingPairAbove (n := m) τ μ {u.below E} (proIwahori.comap ρ)
      ((iwahoriDoubleCoset (localNorm E u ∘ t)).indicator 1 ∘ r)
      ((iwahoriDoubleCoset t).indicator 1 ∘ ρ) := by
  -- At `u`, `τ` acts by an isometry `σ` of order dividing `[E' : E]` whose fixed points come from
  -- the completion at `w`, and the norm of `t` is `N(t)`. So `proIwahori_doubleCoset_match` gives a
  -- local polynomial `z`, which `exists_normRoot_of_isIwahoriMatchingPolynomial` lifts to an adelic
  -- norm root.
  classical
  set σ : LocField u →+* LocField u := locMap (τ : E' →+* E') hs
  set ι : LocField (u.below E) →+* LocField u := locMap (algebraMap E E') rfl
  have hσ_v (x : LocField u) : v (σ x) = v x := v_locMap_eq_of_surjective _ hs τ.surjective x
  refine ⟨?_, ?_⟩
  · -- The indicator of `iwahoriDoubleCoset t` is invariant under twisted conjugation by
    -- `proIwahori`.
    simp +contextual [hρ_gal, hσ_v, map_mem_proIwahori_iff_of_isometry,
      (isHeckeFunction_doubleCoset isOpen_proIwahori _).2]
  · rintro _ ⟨g, hg, rfl⟩ -
    have hNt_mono : StrictMono fun i ↦ v ((localNorm E u ∘ t) i : LocField (u.below E)) := by
      simpa [StrictMono, ← toNormedField.norm_lt_iff] using ht
    have h_Nm : (diagGL (localNorm E u ∘ t)).map ι =
        twistedNorm (.map σ) (Module.finrank E E') (diagGL t) :=
      Units.ext (by simp [ι, σ, locMap_localNorm_eq_prod hτ hs])
    -- At `u`, the element `g` comes from the double coset of `N(t)` or is a norm from that of `t`.
    have hg_mem : ρ g ∈ .map ι '' iwahoriDoubleCoset (localNorm E u ∘ t) ∪
        twistedNorm (.map σ) (Module.finrank E E') '' iwahoriDoubleCoset t := by
      rcases hg with ⟨x, hx, rfl⟩ | ⟨δ, hδ, rfl⟩
      · exact Or.inl ⟨r x, Set.mem_of_indicator_ne_zero hx, (hρ_baseChange x).symm⟩
      · exact Or.inr ⟨ρ δ, Set.mem_of_indicator_ne_zero hδ, (map_twistedNorm ρ hρ_gal _ δ).symm⟩
    -- So there is a polynomial `z` over `LocField u` of norm `X` modulo the characteristic
    -- polynomial of `ρ g`, such that `γ ↦ z(γ)` matches the two double cosets.
    obtain ⟨z, hz⟩ :=
      proIwahori_doubleCoset_match hσ_v (locMap_pow_finrank_eq_one hs) hμ.out.pos
        (fun x hx ↦ mem_range_locMap_of_locMap_eq_self h_unique hτ hs hx)
        (isEquiv_comap_locMap (algebraMap E E') rfl) (exists_local_norm_eq h_unique hτ hs) ht
        hNt_mono h_Nm _ ⟨ρ g, hg_mem, hρ_charpoly g⟩
    exact exists_normRoot_of_isIwahoriMatchingPolynomial hw h_unique hμ_loc hs hρ_gal hρ_val
      hρ_charpoly hρ_baseChange hz

/-- Matching local data at a place with one place above. Let `E'/E` be a step, `w = u.below E` split
(`hw`) with `μ` trivial at `w` (`hμ_loc`), and `u` the only place above `w` (`h_unique`), split
(`hu`). Then the indicators of `K N(t) K` at `w` and `K' t K'` at `u`, with `K`, `K'` the pro-`p`
Iwahori subgroups and `N(t) = localNorm E u ∘ t`, are matching local data (`New.IsLocalMatching`)
for the dominant `t` whose valuations `v (t i)` increase strictly. -/
lemma isLocalMatching_proIwahori
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u)
    (hμ_loc : ∀ x : (LocField (FinPlace.below E u))ˣ, μ (locIdele (u.below E) x) = 1) :
    IsLocalMatching (n := m) μ {u.below E} (embedAtSplit hw) (embedAtSplit hu) proIwahori proIwahori
      {t : dominantTorus | StrictMono fun i : Fin (Fintype.card m) ↦ v (t.val i).val}
      (fun t : dominantTorus ↦ (iwahoriDoubleCoset (localNorm E u ∘ t)).indicator 1)
      fun t : dominantTorus ↦ (iwahoriDoubleCoset t.val).indicator 1 := by
  -- Everything is read at `u`, where some `τ ≠ 1` acts by an isometry of order dividing `[E' : E]`
  -- whose fixed points come from the completion at `w`. The local results
  -- `cocyclesSplit_comap_proIwahori` and `isMatchingPairAbove_proIwahori` then give the splitting
  -- of cocycles and the matching of the two double cosets.
  let ε : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  -- `ρ` and `r` are the components at `u` and at `w`, renumbered; they retract the embeddings.
  set ρ : Gf E' m →* GL (Fin (Fintype.card m)) (LocField u) :=
    (reindexGL ε).toMonoidHom.comp (Gf.atPlace u)
  set r : Gf E m →* GL (Fin (Fintype.card m)) (LocField (u.below E)) :=
    (reindexGL ε).toMonoidHom.comp (Gf.atPlace (u.below E))
  obtain ⟨_, _, h_level⟩ := isLocalRetraction_ofSplitPlace m h_unique hu hw
  have hρ_retr : IsLocalRetraction (embedAtSplit hu) ρ (placesAbove E' {u.below E}) := by
    simp_all [IsLocalRetraction, ρ, ε]
  have hr_retr : IsLocalRetraction (embedAtSplit hw) r {u.below E} := by
    simp_all [IsLocalRetraction, r, ε]
  obtain ⟨τ, hτ⟩ := hμ.exists_gal_ne_one (E := E) (E' := E')
  have hs : u.comap τ = u := (h_unique _).mp (below_comap τ u)
  -- `ρ` carries `galoisGf τ` to the entrywise action of `τ` at `u`, and a base change to `r`
  -- followed by the inclusion of the completion at `w`.
  have hρ_gal (δ : Gf E' m) : ρ (galoisGf τ δ) = (ρ δ).map (locMap (τ : E' →+* E') hs) :=
    congrArg (reindexGL ε) (atPlace_galoisGf τ δ hs)
  have hρ_charpoly (g : Gf E' m) :
      (ρ g).val.charpoly = (↑↑g : Matrix m m (𝔸f E')).charpoly.map (evalAt u) :=
    (charpoly_reindex ε (g.atPlace u).val).trans (charpoly_map _ (evalAt u))
  have hρ_baseChange (x : Gf E m) :
      ρ (baseChangeGf x) = (r x).map (locMap (algebraMap E E') rfl) := rfl
  have h_stable (k : Gf E' m) : ρ (galoisGf τ k) ∈ proIwahori ↔ ρ k ∈ proIwahori := by
    rw [hρ_gal]
    exact map_mem_proIwahori_iff_of_isometry (v_locMap_eq_of_surjective _ hs τ.surjective)
  -- The component at `u` of the base change of `g` is the component at `w`, mapped into the
  -- completion at `u`.
  have h_baseChange :
      (Subgroup.comap ρ proIwahori).comap baseChangeGf = Subgroup.comap r proIwahori := by
    ext g
    simp only [Subgroup.mem_comap, hρ_baseChange]
    exact map_mem_proIwahori_iff_of_isEquiv (isEquiv_comap_locMap (algebraMap E E') rfl)
  -- `ρ` is continuous, as renumbering the entries of a matrix is, and `proIwahori` is open
  have h_open : (Subgroup.comap ρ proIwahori).IsOpen := by
    have h_reindex : Continuous fun M : Matrix m m (LocField u) ↦ M.submatrix ε.symm ε.symm := by
      fun_prop
    exact isOpen_proIwahori.preimage (.comp (.units_map _ h_reindex) (by fun_prop))
  have h_le_level : Subgroup.comap ρ proIwahori ≤ localLevel m (placesAbove E' {u.below E}) := by
    rintro g ⟨hg_int, -⟩
    simpa [h_level, mem_intGL, reindex_equiv ε.symm, ρ] using hg_int
  -- Both indicators are bi-invariant, as double cosets of the open group `proIwahori`.
  exact ⟨τ, hτ, r, ρ, ⟨fun t ↦ ⟨isHeckeFunction_doubleCoset isOpen_proIwahori _,
      isHeckeFunction_doubleCoset isOpen_proIwahori _⟩, hr_retr, hρ_retr, Set.finite_singleton _,
      h_stable⟩,
    h_baseChange, h_open, Subgroup.comap ρ proIwahori, ⟨le_rfl, h_le_level⟩,
    cocyclesSplit_comap_proIwahori hu hτ hs hρ_retr hρ_gal, fun t ht ↦
      isMatchingPairAbove_proIwahori h_unique hμ_loc hw hτ hs hρ_gal (fun _ ↦ rfl) hρ_charpoly
        hρ_baseChange ht⟩

/-- The operators of dominant double cosets multiply like the torus. Let `ρ` be a smooth
representation of `GL_N` over the completion of a number field at `o`, and `s`, `t` elements of
`New.dominantTorus`. On vectors `x` fixed by `New.proIwahori`, applying the operator of the double
coset of `t` and then that of `s` is applying that of `s * t`. -/
private lemma heckeFun_iwahoriDoubleCoset_mul {F : Type} [Field F] [NumberField F] {o : FinPlace F}
    {N : ℕ} (ρ : Rep ℂ (GL (Fin N) (LocField o))) [IsSmoothRep ρ.ρ] {s t : Fin N → (LocField o)ˣ}
    (hs : s ∈ dominantTorus) (ht : t ∈ dominantTorus) (x : ρ)
    (hx : x ∈ levelSpace ρ.ρ proIwahori) :
    heckeFun ρ.ρ proIwahori ((iwahoriDoubleCoset s).indicator 1)
        (heckeFun ρ.ρ proIwahori ((iwahoriDoubleCoset t).indicator 1) x) =
      heckeFun ρ.ρ proIwahori ((iwahoriDoubleCoset (s * t)).indicator 1) x := by
  -- Each operator is `iwahoriDegree` times the mean of a translate; the means multiply by
  -- `compactMean_diagGL_compactMean_diagGL`, and the degrees multiply.
  have h_deg : iwahoriDegree t * iwahoriDegree s = iwahoriDegree (s * t) := by
    simp [prod_mul_distrib, div_mul_div_comm, mul_comm]
  simp only [hs, ht, hx, mul_mem, heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul, map_smul,
    compactMean_mem_levelSpace, compactMean_diagGL_compactMean_diagGL, smul_smul, h_deg]

/-- Base change keeps an Iwahori eigencharacter. Let `E'/E` be a step with `E'` containing a
primitive `5040`-th root of unity (`HasEnoughRootsOfUnity E' 5040`). Let `w = u.below E` be split
(`hw`) with `μ` trivial at `w` (`hμ_loc`), and let `u` be the only place above `w` (`h_unique`),
split (`hu`). If `f`, an element of `localFormRep (stdSpace E m) κ hw` (the forms of weight `κ`, as
a representation of `GL` at `w`), is an Iwahori eigenvector at `w` (`New.IsIwahoriEigen`) with
character `torusChar θ`, some form `f'` over `E'` is (a) an eigenform, (b) a weak base change of `f`
off `w` and its conjugate, and (c) an Iwahori eigenvector at `u` with character
`torusChar (θ i ∘ N)`, `N = localNorm E u`. -/
lemma exists_baseChange_isIwahoriEigen
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u)
    (hμ_loc : ∀ x : (LocField (FinPlace.below E u))ˣ, μ (locIdele (u.below E) x) = 1)
    [HasEnoughRootsOfUnity E' 5040] {κ : Weight E} {f : localFormRep (stdSpace E m) κ hw}
    {θ : Fin (Fintype.card m) → (LocField (u.below E))ˣ →* ℂˣ}
    (hf : IsIwahoriEigen (localFormRep (stdSpace E m) κ hw) (torusChar θ) f) :
    ∃ f' : (stdSpace E' m).forms κ.baseChange, ∃ P : FinPlace E' → ℂ[X],
      -- (a) `f'` is an eigenform
      IsEigenform f'.val P ∧
      -- (b) it is a weak base change of `f` away from the place below `u`
      IsWeakBaseChange μ {u.below E} f.val f'.val ∧
      -- (c) at `u` its characters are those of `f` composed with the local norm
      IsIwahoriEigen (localFormRep (stdSpace E' m) κ.baseChange hu)
        (torusChar fun i : Fin (Fintype.card m) ↦ (θ i).comp (localNorm E u)) f' := by
  -- Apply `exists_isWeakBaseChange_of_matching` to the double cosets of
  -- `isLocalMatching_proIwahori`. For dominant `t`, the operator of the double coset of `t` is
  -- `iwahoriDegree t` times the operator of `IsIwahoriEigen`
  -- (`heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul`), and the local norm keeps absolute
  -- values. Any strictly dominant `t₀` serves as the distinguished index.
  obtain ⟨hf_ne, hf_level, hf_eigen⟩ := hf
  obtain ⟨t₀, ht₀, -⟩ :=
    exists_iwahoriHeckeHom_injective (localFormRep (stdSpace E' m) κ.baseChange hu)
      (v_uniformizer u)
  have h_dom (n : ℕ) (t : Fin n → (LocField u)ˣ) :
      localNorm E u ∘ t ∈ dominantTorus ↔ t ∈ dominantTorus := by
    simp [dominantTorus, Monotone, ← toNormedField.norm_le_iff]
  refine (exists_isWeakBaseChange_of_matching f
    (isLocalMatching_proIwahori (hw := hw) hu h_unique hμ_loc) id
    (fun a ↦ iwahoriDegree a.val * torusChar θ (localNorm E u ∘ a)) ⟨t₀, ht₀.monotone⟩ ht₀
    ?comm ?stable ?trace).imp ?eigen
  case comm =>
    -- the operators of dominant elements multiply like the torus, which is commutative
    intro s t
    have hNs : localNorm E u ∘ s.val ∈ dominantTorus := (h_dom _ s.val).mpr s.prop
    have hNt : localNorm E u ∘ t.val ∈ dominantTorus := (h_dom _ t.val).mpr t.prop
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [heckeFun_iwahoriDoubleCoset_mul (localFormRep (stdSpace E m) κ hw) hNs hNt x hx,
        heckeFun_iwahoriDoubleCoset_mul (localFormRep (stdSpace E m) κ hw) hNt hNs x hx, mul_comm]
    · rw [heckeFun_iwahoriDoubleCoset_mul (localFormRep (stdSpace E' m) κ.baseChange hu) s.prop
          t.prop x hx,
        heckeFun_iwahoriDoubleCoset_mul (localFormRep (stdSpace E' m) κ.baseChange hu) t.prop
          s.prop x hx, mul_comm]
  case stable =>
    -- dominant times strictly dominant is strictly dominant
    intro s t ht
    refine ⟨s * t, ?_, fun x hx ↦ ?_,
      heckeFun_iwahoriDoubleCoset_mul (localFormRep (stdSpace E' m) κ.baseChange hu) s.prop t.prop⟩
    · simpa [Pi.mul_def] using s.prop.mul_strictMono ht (by simp [pos_iff_ne_zero]) (by simp)
    · rw [id_eq, heckeFun_iwahoriDoubleCoset_mul (localFormRep (stdSpace E m) κ hw)
        ((h_dom _ s.val).mpr s.prop) ((h_dom _ t.val).mpr t.prop) x hx]
      simp [Function.comp_def, Pi.mul_def]
  case trace =>
    -- The space contains `f ≠ 0`, and the operator has one non-zero generalised eigenvalue on it.
    intro W hfW _ h_maps
    refine trace_restrict_ne_zero (c := iwahoriDegree t₀ * (torusChar θ (localNorm E u ∘ t₀) : ℂ))
      (by simp [prod_ne_zero_iff]) (fun h0 ↦ ?_) (fun x hx ↦ ?_) h_maps
    · -- `f` lies in the space, being fixed by `proIwahori` and an eigenvector of each operator;
      -- so the space is not `⊥`, as `f ≠ 0`
      apply hf_ne
      rw [← Submodule.mem_bot ℂ, ← h0, Submodule.mem_inf, mem_heckeGenEigenspace]
      refine ⟨⟨hf_level, fun a ↦ ?_⟩, hfW⟩
      have hNa : localNorm E u ∘ a.val ∈ dominantTorus := (h_dom _ a.val).mpr a.prop
      apply Module.End.eigenspace_le_maxGenEigenspace
      rw [Module.End.mem_eigenspace_iff]
      simp only [Function.comp_apply, id_eq,
        heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul hNa hf_level, hf_eigen _ hNa, mul_smul]
      simp [iwahoriDegree]
    · exact (mem_heckeGenEigenspace.mp (Submodule.mem_inf.mp hx).1).2 _
  case eigen =>
    -- Cancel `iwahoriDegree t ≠ 0`; the character `torusChar θ (localNorm E u ∘ ·)` is that of the
    -- characters `(θ i).comp (localNorm E u)`.
    rintro f' ⟨P, ⟨hf'_ne, hf'_poly⟩, h_same, ⟨h_fixed, h_val⟩, -⟩
    refine ⟨P, ⟨hf'_ne, hf'_poly⟩, h_same, ne_of_apply_ne Subtype.val hf'_ne, h_fixed, ?_⟩
    simpa [h_fixed, mul_smul, prod_eq_zero_iff, torusChar, Pi.monoidHomMulEquiv,
      MonoidHom.comp_apply, coe_normAbsChar_locField] using h_val

end BaseChangeEigenchar

end New
