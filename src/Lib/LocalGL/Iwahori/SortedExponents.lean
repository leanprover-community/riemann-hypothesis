module

public import Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Lib.LocalGL.Green.TauFunctions
public import Lib.LocalGL.Iwahori.ParahoricStructure
import Lib.LocalGL.Iwahori.QuadraticRelation
public import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Order.Monotone.FiberCard
import TauCeti.RepresentationTheory.Iwahori.Parahoric.DetChar
import TauCeti.RepresentationTheory.Smooth.Exponent.Adjoint
import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Sorted
import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Swap.Sort
import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Sorted exponents at pro-p Iwahori level

Let `ρ` be a smooth representation of `GL_N(F)`, where `F` has compact ring of integers and a
uniformiser `ϖ` with `v ϖ = exp (-1)`. An exponent is sorted when the absolute values `‖θ i ϖ‖` of
its characters do not increase. This file shows that the characters of an exponent that is nonzero
on a suitable pro-p Iwahori fixed vector (see `New.IsExponent.exists_sorted`) can be reordered so
that it is sorted, and that for unitary `ρ` an eigenvector in a span of translates with
finite-dimensional pro-p Iwahori fixed part gives an exponent. Let `ρ` be unitary, and let the
vectors fixed by `New.proIwahori` in the span of the translates of any vector form a
finite-dimensional space. For such `ρ`, this file constructs eigenvectors with sorted characters. It
does so from a vector of parahoric type and from a vector with a nonzero projection along characters
of determinants.

## Main definitions and results

* `New.IsExponent.exists_sorted`: the characters of an exponent nonzero on a pro-p Iwahori fixed
  `τ`-eigenvector `x` of the integral torus, which permutations preserving `τ` scale, can be
  reordered so that the absolute values `‖θ i ϖ‖` do not increase.
* `New.IsIwahoriEigen.exists_isExponent`: in the unitary case an eigenvector in a span of translates
  with finite-dimensional pro-p Iwahori fixed part gives an exponent.
* `New.exists_sorted_isIwahoriEigen_of_diagGL_smul`, `New.exists_sorted_of_detChar`: eigenvectors
  with sorted characters, from a vector of parahoric type and from a vector with a nonzero
  projection along characters of determinants.

Notions from other files:
* `New.proIwahori`: The pro-p Iwahori subgroup I₁ of GL_n(𝒪): matrices that are upper triangular
  with ones on the diagonal modulo the maximal ideal.
* `New.dominantTorus`: Dominant elements of the diagonal torus: the `t` with `v (t i) ≤ v (t j)` for
  `i ≤ j`.
* `New.IsExponent`: `l (ρ(t) (mean of x over proIwahori)) = ξ(t) l(x)` for all dominant diagonal `t`
  and all `x`.
* `New.IsIwahoriEigen`: x is a nonzero vector fixed by the pro-p Iwahori subgroup I₁ with
  `U_t x = ξ(t) x` for all dominant t, where `U_t` is `ρ(t)` followed by the mean over I₁.
* `New.torusChar`: For characters θ_i of Fˣ, the character t ↦ ∏ θ_i(t_i) |t_i|^(N-1-i) of the
  diagonal torus.

## Relation to the literature

Known; see `Lib.LocalGL.Iwahori.SphericalExponents` for sources.
-/

@[expose] public section

/-!
## Sorting exponents, and sorted exponents from a parahoric type

The vector `x` is fixed by `New.proIwahori`, and the integral torus acts on it by `τ`. Every
permutation matrix whose permutation preserves the values of `τ` on units at each index acts on `x`
by a scalar. By the roots of an exponent for `torusChar θ` we mean the values `θ i ϖ`.

* `New.IsExponent.exists_sorted`: an exponent that is nonzero at `x` can be moved, along a
  permutation, to one whose roots `θ i ϖ` do not increase in absolute value.
* `New.IsIwahoriEigen.exists_isExponent`: for unitary `ρ`, an eigenvector of the operators
  `iwahoriHeckeHom ρ t` gives an exponent.
* `New.exists_sorted_isIwahoriEigen_of_diagGL_smul`: let `ρ` be unitary, and let the
  `New.proIwahori`-invariants in the span of the translates of `x` have finite dimension. Then a
  nonzero such `x` gives an exponent, and an eigenvector for a reordering of its characters sorted
  by the absolute values `‖θ i ϖ‖`.
-/

section SortedExponents

open Matrix WithZero Valued Equiv Module Units Pi Submodule ComplexOrder

namespace New

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ}
  {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ]
  {ϖ : Fˣ} {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} {x : ρ} {τ : (Fin N → Fˣ) → ℂ}

/-- If `j` is the successor of `i` in `Fin n`, then `i.rev` is the successor of `j.rev`. -/
theorem _root_.Fin.rev_val_eq_rev_val_add_one_of_covBy {n : ℕ} {i j : Fin n} (h : i ⋖ j) :
    i.rev.val = j.rev.val + 1 := by
  have h_succ : i.val + 1 = j.val := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp h)
  rw [Fin.val_rev, Fin.val_rev]
  omega

/-- `New.torusChar` agrees with Tau Ceti's `normalizedTorusChar` for `normAbsChar`. -/
private lemma torusChar_eq_normalizedTorusChar [CompactSpace 𝒪[F]] (θ : Fin N → Fˣ →* ℂˣ) :
    torusChar θ = TauCeti.normalizedTorusChar normAbsChar θ :=
  MonoidHom.pi_ext fun i x ↦ by
    rw [torusChar_mulSingle, TauCeti.normalizedTorusChar_mulSingle_fin]

/-- Exchanging two neighbouring components of `θ` in `torusChar θ` amounts to exchanging the entries
of the argument, up to the factor `normAbsChar (t i / t j)`. Here `normAbsChar` is the absolute
value `|·|` whose powers occur in `torusChar θ t = ∏ i, θ i (t i) * |t i| ^ (N - 1 - i)`. -/
lemma torusChar_comp_swap [CompactSpace 𝒪[F]]
    (θ : Fin N → Fˣ →* ℂˣ) {i j : Fin N} (hcov : i ⋖ j) (t : Fin N → Fˣ) :
    torusChar (θ ∘ Equiv.swap i j) t =
      torusChar θ (t ∘ Equiv.swap i j) * normAbsChar (t i / t j) := by
  rw [torusChar_eq_normalizedTorusChar, torusChar_eq_normalizedTorusChar,
    TauCeti.normalizedTorusChar_comp_swap normAbsChar θ hcov t, map_div]

/-- A transvection moves past a diagonal matrix with its entry rescaled; if the rescaled
transvection lies in `proIwahori`, it is absorbed by the mean. -/
lemma transvectionGL_apply_diagGL_compactMean [CompactSpace 𝒪[F]]
    {a b : Fin N} {t : Fin N → Fˣ} {c : F} {z : ρ} {h : a ≠ b}
    (hc : transvectionGL h ((t b).val / (t a).val * c) ∈ proIwahori) :
    ρ (transvectionGL h c) (ρ (diagGL t) (compactMean ρ.ρ proIwahori z)) =
      ρ (diagGL t) (compactMean ρ.ρ proIwahori z) := by
  have h_comm : transvectionGL h c * diagGL t = diagGL t * transvectionGL h (t b / t a * c) := by
    ext
    simp [transvection, Matrix.one_apply]
    grind [ne_zero]
  rw [← mul_apply_eq_comp, ← map_mul ρ.ρ, h_comm]
  simp [hc]

/-- After the exchange of two neighbours `i`, `j`, an exponent still satisfies its defining
identity, for the exchanged character, at the dominant `t` with `t i / t j` of order at most `1`. -/
lemma IsExponent.apply_permGL_swap_diagGL_compactMean [CompactSpace 𝒪[F]] {ξ : (Fin N → Fˣ) →* ℂˣ}
    (hl : IsExponent ρ ξ l)
    (hϖ : v ϖ.val = exp (-1)) {i j : Fin N} (hcov : i ⋖ j) {t : Fin N → Fˣ} (ht : t ∈ dominantTorus)
    (ht₁ : log (v (t j / t i).val) ≤ 1) (z : ρ) :
    l (ρ (permGL (Equiv.swap i j)) (ρ (diagGL t) (compactMean ρ.ρ proIwahori z))) =
      ξ (t ∘ Equiv.swap i j) * l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori z)) := by
  refine .trans ?_ (hl.apply_monomial_translate hϖ (compactMean_mem_levelSpace z)
    mem_proIwahori_iff_blockParahoric.mpr (swap i j) ?_)
  · -- `ρ (swap i j) ρ (diagGL t)` is `ρ (diagGL (t ∘ swap i j)) ρ (swap i j)`
    simp [diagGL_mul_permGL, Function.comp_def]
  · -- the order condition of `IsExponent.apply_monomial_translate` for `σ = swap i j`: only the
    -- pair `(i, j)` is reversed, and there the orders differ by at most one (`ht₁`)
    simp_all [dominantTorus, log_le_iff_le_exp, Monotone]
    grind

/-- Tau Ceti's pro-`p` Iwahori subgroup of `GL (Fin N) F`. -/
private abbrev tauIwahori (F : Type*) [Field F] [Valued F ℤᵐ⁰] (N : ℕ) :
    Subgroup (GL (Fin N) F) :=
  (TauCeti.iwahoriOne (Fin N) (Valued.v (R := F)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ F))

/-- Transport the pro-`p` Iwahori fixed space to Tau Ceti's `invariants` for an equal subgroup. -/
private lemma levelSpace_proIwahori_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin N) F) V} {H : Subgroup (GL (Fin N) F)}
    (h : proIwahori = H) :
    levelSpace π proIwahori 1 = Representation.invariants (π.comp H.subtype) := by
  subst H
  exact levelSpace_one_eq_invariants π proIwahori

/-- Finite-dimensionality of `proIwahori`-invariants in `cyclicSpan` transfers to Tau Ceti. -/
private lemma finite_cyclicSubrepresentation_invariants {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin N) F) V} {v : V}
    [Module.Finite ℂ ((cyclicSpan π v).submoduleOf (levelSpace π proIwahori))] :
    Module.Finite ℂ ((π.cyclicSubrepresentation v).toSubmodule.submoduleOf
      (Representation.invariants (π.comp (tauIwahori F N).subtype))) :=
  (Representation.toSubmodule_cyclicSubrepresentation (ρ := π) v).symm ▸
    levelSpace_proIwahori_eq (π := π) proIwahori_eq_map_iwahoriOne ▸ inferInstance

variable [CompactSpace 𝒪[F]]

/-- Transport the pro-`p` Iwahori mean to Tau Ceti's `smoothAverage` for an equal subgroup. -/
private lemma compactMean_proIwahori_eq {H : Subgroup (GL (Fin N) F)} [CompactSpace H]
    (h : proIwahori = H) :
    compactMean ρ.ρ proIwahori =
      Representation.smoothAverage (ρ.ρ.comp H.subtype) (TauCeti.hasUnitProOrder_of_algebra ℂ) := by
  subst H
  exact compactMean_eq_smoothAverage _ _

/-- Tau Ceti's pro-`p` Iwahori subgroup is compact when `𝒪[F]` is compact. -/
private lemma compactSpace_tauIwahori : CompactSpace (tauIwahori F N) := by
  rw [tauIwahori, ← proIwahori_eq_map_iwahoriOne]; infer_instance

/-- `New.IsExponent` coincides with Tau Ceti's `Representation.IsExponent` at pro-`p` Iwahori level.
-/
private lemma isExponent_iff_tauCeti [CompactSpace (tauIwahori F N)] {ξ : (Fin N → Fˣ) →* ℂˣ} :
    IsExponent ρ ξ l ↔
      Representation.IsExponent ρ.ρ (tauIwahori F N) (TauCeti.hasUnitProOrder_of_algebra ℂ)
        ((Valued.v (R := F)).valuationSubring.valuation.dominantDiagSubmonoid (Fin N))
        ((Valued.v (R := F)).valuationSubring.valuation.dominantDiagChar
          ((Units.coeHom ℂ).comp ξ)) l := by
  have heq := (Valued.v (R := F)).isEquiv_valuation_valuationSubring
  have hmean := compactMean_proIwahori_eq (ρ := ρ) proIwahori_eq_map_iwahoriOne
  rw [Representation.isExponent_iff]
  refine ⟨fun hl ⟨g, hg⟩ z ↦ ?_, fun hl t ht z ↦ ?_⟩
  · obtain ⟨t, ht, rfl⟩ := (Valuation.mem_dominantDiagSubmonoid_iff _).mp hg
    rw [← hmean, Valuation.dominantDiagChar_diagGL, MonoidHom.comp_apply, Units.coeHom_apply,
      smul_eq_mul, Subtype.coe_mk, ← diagGL_eq_tauCeti]
    exact hl (fun _ _ h ↦ heq.le_iff_le.mpr (ht h)) z
  · have h := hl ⟨GeneralLinearGroup.diagonal t,
      (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
        (fun _ _ h ↦ heq.le_iff_le.mp (ht h))⟩ z
    rwa [← hmean, Valuation.dominantDiagChar_diagGL, MonoidHom.comp_apply, Units.coeHom_apply,
      smul_eq_mul, Subtype.coe_mk, ← diagGL_eq_tauCeti] at h

/-- `New.IsIwahoriEigen` coincides with Tau Ceti's joint `U`-operator eigenvector condition. -/
private lemma isIwahoriEigen_iff_tauCeti [CompactSpace (tauIwahori F N)]
    {ξ : (Fin N → Fˣ) →* ℂˣ} {y : ρ} :
    IsIwahoriEigen ρ ξ y ↔
      y ≠ 0 ∧
      y ∈ Representation.invariants (ρ.ρ.comp (tauIwahori F N).subtype) ∧
      ∀ t : (Valued.v (R := F)).valuationSubring.valuation.dominantDiagSubmonoid (Fin N),
        ρ.ρ.uOperator (tauIwahori F N) (TauCeti.hasUnitProOrder_of_algebra ℂ) t y =
          (Valued.v (R := F)).valuationSubring.valuation.dominantDiagChar
            ((Units.coeHom ℂ).comp ξ) t • y := by
  have heq := (Valued.v (R := F)).isEquiv_valuation_valuationSubring
  have hmean := compactMean_proIwahori_eq (ρ := ρ) proIwahori_eq_map_iwahoriOne
  have hinv := levelSpace_proIwahori_eq (π := ρ.ρ) proIwahori_eq_map_iwahoriOne
  refine ⟨fun ⟨hne, hmem, heig⟩ ↦ ⟨hne, hinv ▸ hmem, fun ⟨g, hg⟩ ↦ ?_⟩,
    fun ⟨hne, hmem, heig⟩ ↦ ⟨hne, hinv.symm ▸ hmem, fun t ht ↦ ?_⟩⟩
  · obtain ⟨t, ht, rfl⟩ := (Valuation.mem_dominantDiagSubmonoid_iff _).mp hg
    rw [Representation.uOperator_apply, ← hmean, Valuation.dominantDiagChar_diagGL,
      MonoidHom.comp_apply, Units.coeHom_apply, Subtype.coe_mk, ← diagGL_eq_tauCeti]
    exact heig t (fun _ _ h ↦ heq.le_iff_le.mpr (ht h))
  · have h := heig ⟨GeneralLinearGroup.diagonal t,
      (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
        (fun _ _ h ↦ heq.le_iff_le.mp (ht h))⟩
    rwa [Representation.uOperator_apply, ← hmean, Valuation.dominantDiagChar_diagGL,
      MonoidHom.comp_apply, Units.coeHom_apply, Subtype.coe_mk, ← diagGL_eq_tauCeti] at h

/-- For a uniformiser `ϖ`, `|𝓀[F]| * normAbsChar ϖ = 1`. -/
private lemma card_mul_normAbsChar_eq_one (hϖ : v ϖ.val = exp (-1)) :
    (Nat.card (IsLocalRing.ResidueField (Valued.v (R := F)).valuationSubring) : ℂ) *
      (normAbsChar ϖ : ℂ) = 1 := by
  change (Nat.card 𝓀[F] : ℂ) * (normAbsChar ϖ : ℂ) = 1
  simp [normAbsChar, hϖ, NeZero.ne]

/-- Sorting an exponent. Let `ϖ` be a uniformiser, let `x` be fixed by `New.proIwahori` (`hx`), let
the integral torus act on `x` by `τ` (`hτ`), and let every permutation matrix whose permutation
preserves `τ` on units act on `x` by a scalar (`hP`). Let `l` be an exponent for `torusChar θ` with
`l x ≠ 0`. Here an exponent (`IsExponent`) for `ξ` is a form with
`l (ρ t (mean of y over I₁)) = ξ t * l y` for dominant diagonal `t`, and `torusChar θ t = ∏ i, θ i
(t i) * |t i| ^ (N - 1 - i)`. Then there is a permutation `σ` such that (a) some exponent for
`torusChar (θ ∘ σ)` is nonzero at `ρ (permGL σ⁻¹) x`, and (b) `‖θ (σ i) ϖ‖` does not increase in
`i`.

A special case of the Bernstein–Zelevinsky results on cuspidal exponents: a torus exponent nonzero
on a pro-p-Iwahori-fixed vector with a type can be permuted so that |θ_i(ϖ)| is non-increasing. -/
lemma IsExponent.exists_sorted (hϖ : v ϖ.val = exp (-1)) (hx : x ∈ levelSpace ρ.ρ proIwahori)
    (hτ : ∀ t : Fin N → Fˣ, diagGL t ∈ intGL (Fin N) 𝒪[F] → ρ (diagGL t) x = τ t • x)
    (hP : ∀ σ : Perm (Fin N),
      (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → τ (mulSingle i ε) = τ (mulSingle (σ i) ε)) →
      ∃ c : ℂ, ρ (permGL σ) x = c • x)
    (hl : IsExponent ρ (torusChar θ) l) (hlx : l x ≠ 0) :
    ∃ σ : Perm (Fin N),
      (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar (θ ∘ σ)) l ∧ l (ρ (permGL σ⁻¹) x) ≠ 0) ∧
      Antitone ((fun i : Fin N ↦ ‖(θ i ϖ : ℂ)‖) ∘ σ) := by
  -- Transport `hl` to Tau Ceti's pro-`p` Iwahori exponent sorting theorem.
  have : CompactSpace (tauIwahori F N) := compactSpace_tauIwahori
  have : Finite (IsLocalRing.ResidueField (Valued.v (R := F)).valuationSubring) :=
    inferInstanceAs (Finite 𝓀[F])
  have hl' := isExponent_iff_tauCeti.mp hl
  rw [torusChar_eq_normalizedTorusChar] at hl'
  obtain ⟨σ, hanti, l', hl', hne⟩ :=
    hl'.exists_antitone_normalizedTorusChar_norm normAbsChar θ
      (fun σ ↦ (Valued.v (R := F)).valuationSubring.valuation.dominantDiagChar
        ((Units.coeHom ℂ).comp (TauCeti.normalizedTorusChar normAbsChar (θ ∘ σ))))
      (fun σ t ht ↦ by simp) hϖ (fun u hu ↦ by simp [normAbsChar, hu])
      (card_mul_normAbsChar_eq_one hϖ)
      (levelSpace_proIwahori_eq (π := ρ.ρ) proIwahori_eq_map_iwahoriOne ▸ hx) τ
      (fun t ht ↦ diagGL_eq_tauCeti t ▸ hτ t (diagGL_mem_intGL ht))
      (fun σ hσ ↦ permGL_eq_tauCeti (R := F) σ ▸ hP σ hσ) hlx
  rw [← torusChar_eq_normalizedTorusChar, ← isExponent_iff_tauCeti] at hl'
  exact ⟨σ, ⟨l', hl', permGL_eq_tauCeti (R := F) σ⁻¹ ▸ hne⟩, hanti⟩

/-- An eigenvector gives an exponent. Let `ρ` be a smooth representation of `GL_N(F)` with a
positive definite invariant form `B` (`hB`), and suppose the I₁-invariants (`New.proIwahori`) in the
span of the translates of `x` are finite-dimensional. If this span contains a non-zero I₁-fixed `y`
with `U_t y = ξ(t) y` for all dominant `t` (`U_t` = mean over I₁ after `ρ (diagGL t)`), then it
contains a `w` with `B w w ≠ 0` such that `B w` is an exponent for `ξ`, i.e.
`B w (ρ(t) (mean of z over I₁)) = ξ(t) B w z` for all `z` and dominant `t`; as `B` is positive
definite, `B w w ≠ 0` says `w ≠ 0`. -/
lemma IsIwahoriEigen.exists_isExponent {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} (hB : IsUnitary ρ.ρ B)
    [Module.Finite ℂ ((cyclicSpan ρ.ρ x).submoduleOf (levelSpace ρ.ρ proIwahori))]
    {ξ : (Fin N → Fˣ) →* ℂˣ} {y : ρ} (h_eig : IsIwahoriEigen ρ ξ y) (hy : y ∈ cyclicSpan ρ.ρ x) :
    ∃ w ∈ cyclicSpan ρ.ρ x, B w w ≠ 0 ∧ IsExponent ρ ξ (B w) := by
  -- Transport the unitary eigenvector to Tau Ceti's sesquilinear exponent extraction theorem.
  have : CompactSpace (tauIwahori F N) := compactSpace_tauIwahori
  have := finite_cyclicSubrepresentation_invariants (π := ρ.ρ) (v := x)
  obtain ⟨hy₀, -, hy_eig⟩ := isIwahoriEigen_iff_tauCeti.mp h_eig
  obtain ⟨w, hw, -, hww, hexp⟩ :=
    ρ.ρ.exists_isExponent_sesquilinear_of_uOperator_eigenvector (tauIwahori F N)
      (TauCeti.hasUnitProOrder_of_algebra ℂ) B hB.map_map_eq (ρ.ρ.cyclicSubrepresentation x)
      (fun v _ _ hv ↦ (hB.pos v hv).ne') _
      (fun s t ↦ LinearMap.ext fun v ↦ Subtype.ext <| by
        simp only [mul_apply_eq_comp, Representation.coe_invariantsUOperator_apply]
        exact ρ.ρ.uOperator_comm_iwahori _ s t v.prop)
      _ (Representation.mem_cyclicSubrepresentation_iff.mpr hy) hy₀ hy_eig
  exact ⟨w, Representation.mem_cyclicSubrepresentation_iff.mp hw, hww,
    isExponent_iff_tauCeti.mpr hexp⟩

/-- Let `ρ` be unitary (`hB`), `ϖ` a uniformiser, and `x ≠ 0` fixed by `New.proIwahori`, where the
span of the translates of `x` has finite-dimensional `proIwahori`-invariants. Let the integral torus
act on `x` by `τ` (`hτ`), and let each permutation matrix whose permutation preserves `τ` on units
act on `x` by a scalar (`hP`). Then some `θ` has (a) an exponent for `torusChar θ` nonzero at `x`,
that is, a form `l` with `l (ρ t (mean of y over I₁)) = torusChar θ t * l y` for dominant diagonal
`t`; (b) `θ i ε = τ (mulSingle i ε)` for units `ε`; (c) a `σ` with `‖θ (σ i) ϖ‖` not increasing, and
a nonzero `I₁`-fixed `y` in the span of translates of `x` with
`(mean over I₁) (ρ t y) = torusChar (θ ∘ σ) t • y` for dominant `t`. -/
lemma exists_sorted_isIwahoriEigen_of_diagGL_smul (hϖ : v ϖ.val = exp (-1))
    (hx : x ∈ levelSpace ρ.ρ proIwahori)
    (hτ : ∀ t : Fin N → Fˣ, diagGL t ∈ intGL (Fin N) 𝒪[F] → ρ (diagGL t) x = τ t • x)
    (hP : ∀ σ : Perm (Fin N),
      (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → τ (mulSingle i ε) = τ (mulSingle (σ i) ε)) →
      ∃ c : ℂ, ρ (permGL σ) x = c • x)
    {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} (hB : IsUnitary ρ.ρ B)
    [Module.Finite ℂ ((cyclicSpan ρ.ρ x).submoduleOf (levelSpace ρ.ρ proIwahori))] (hx_ne : x ≠ 0) :
    ∃ θ : Fin N → Fˣ →* ℂˣ,
      (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar θ) l ∧ l x ≠ 0) ∧
      (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → θ i ε = τ (mulSingle i ε)) ∧
      ∃ σ : Perm (Fin N), Antitone ((fun i : Fin N ↦ ‖(θ i ϖ : ℂ)‖) ∘ σ) ∧
        ∃ y ∈ cyclicSpan ρ.ρ x, IsIwahoriEigen ρ (torusChar (θ ∘ σ)) y := by
  -- Transport `x` and `B` to Tau Ceti's sorted pro-`p` Iwahori eigenvector theorem.
  have : CompactSpace (tauIwahori F N) := compactSpace_tauIwahori
  have := finite_cyclicSubrepresentation_invariants (π := ρ.ρ) (v := x)
  obtain ⟨θ, ⟨l, hexp, hlx⟩, hθτ, σ, hanti, y, hy, hy₀, hy_inv, hy_eig⟩ :=
    Representation.exists_antitone_normalizedTorusChar_uOperator_eigenvector (ρ := ρ.ρ)
      (hI := TauCeti.hasUnitProOrder_of_algebra ℂ) normAbsChar hϖ
      (fun u hu ↦ by simp [normAbsChar, hu]) (card_mul_normAbsChar_eq_one hϖ)
      B hB.map_map_eq (fun v hv ↦ (hB.pos v hv).ne')
      (levelSpace_proIwahori_eq (π := ρ.ρ) proIwahori_eq_map_iwahoriOne ▸ hx) hx_ne τ
      (fun t ht ↦ diagGL_eq_tauCeti t ▸ hτ t (diagGL_mem_intGL ht))
      (fun σ hσ ↦ permGL_eq_tauCeti (R := F) σ ▸ hP σ hσ)
  rw [← torusChar_eq_normalizedTorusChar, ← isExponent_iff_tauCeti] at hexp
  refine ⟨θ, ⟨l, hexp, hlx⟩, hθτ, σ, hanti, y,
    Representation.mem_cyclicSubrepresentation_iff.mp hy,
    isIwahoriEigen_iff_tauCeti.mpr ⟨hy₀, hy_inv, ?_⟩⟩
  rw [torusChar_eq_normalizedTorusChar]
  exact hy_eig

end New

end SortedExponents

/-!
## Sorted exponents from distinct characters of determinants

Let `x` be a vector of a smooth unitary representation of `GL_N(F)` that is fixed by the principal
congruence subgroup, so that `GL_N` of the residue field acts on the span of its translates by
`GL_N` of the valuation ring. If `x` has a nonzero projection along a product, in the sense of
parabolic induction (`New.Hall`), of distinct characters of determinants (`New.detChar`), then the
span of its translates contains a sorted eigenvector for the pro-`p` Iwahori operators, provided
that the pro-`p` Iwahori invariants of every cyclic subrepresentation have finite dimension
(`New.exists_sorted_of_detChar`). The proof passes to a vector on which a parahoric subgroup acts by
a character and applies `New.exists_sorted_isIwahoriEigen_of_diagGL_smul`.
-/

section ExponentOfLabel

open Matrix Valued IsLocalRing MulChar Fintype Submodule Pi Function Polynomial
open scoped WithZero

attribute [local instance low] Fintype.ofFinite

/-- An index set ordered by `e` can be cut into consecutive blocks of prescribed sizes `m a`: there
is a map `b` to the blocks that grows with `e` (`Monovary e b`) and whose fibre over `a` has `m a`
elements. -/
lemma New.exists_monovary_card_fiber {n : Type*} {N r : ℕ} [Fintype n] (e : n ≃ Fin N)
    {m : Fin r → ℕ} (hm : ∑ a : Fin r, m a = N) :
    ∃ b : n → Fin r, Monovary e b ∧ (fun a : Fin r ↦ card {i // b i = a}) = m := by
  obtain ⟨b, hb, hcard⟩ :=
    Fintype.exists_monovary_card_fiber e (hm.trans (by rw [Fintype.card_congr e, Fintype.card_fin]))
  exact ⟨b, hb, funext fun a ↦ by rw [Fintype.card_subtype]; exact hcard a⟩

/-- If `f i = g (c i)` for every `i` and the fibre of `c` over `a` has `m a` elements, then the
monic polynomial with the roots `f i` is `∏ a, (X - g a) ^ m a`. -/
lemma Polynomial.prod_X_sub_C_eq_prod_pow_of_card_fiber {A ι κ : Type*} [CommRing A] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {f : ι → A} {g : κ → A} {c : ι → κ} {m : κ → ℕ}
    (h_card : ∀ a : κ, card {i : ι // c i = a} = m a) (h_val : ∀ i : ι, f i = g (c i)) :
    ∏ i : ι, (X - C (f i)) = ∏ a : κ, (X - C (g a)) ^ m a := by
  simp_rw [h_val, ← h_card]
  simpa using (prod_fiberwise' c fun a ↦ X - C (g a)).symm

/-- Let `ρ` be smooth and unitary (`B` is an invariant scalar product), with finite-dimensional
`New.proIwahori`-invariants in each cyclic subrepresentation, and let `ϖ` be a uniformiser. Let the
characters `χ a` of the residue field be distinct and `∑ m a = N`, and let `Y` be the Hall-algebra
(`New.Hall`) product of the class functions `χ a ∘ det` on matrices of size `m a`. Let `x` be fixed
by the integral matrices that reduce to `1`, let `s` be a section of the reduction map, and suppose
`∑ conj (Y g) • ρ (s g) x ≠ 0`; here matrices are indexed by `n` and moved to `Fin N` along `e`.
Then the span of the translates of `x` contains a nonzero `New.proIwahori`-fixed `y` with
`(mean over I₁) (ρ t y) = torusChar θ t • y` for all dominant diagonal `t` (`New.IsIwahoriEigen`),
where `torusChar θ t = ∏ i, θ i (t i) * |t i| ^ (N - 1 - i)`, and `‖θ i ϖ‖` does not increase with
`i`. There is also a labelling `c` of the indices, taking each label `a` exactly `m a` times, such
that `θ i t` is `χ (c i)` of the residue of `t` for every unit `t`. -/
lemma New.exists_sorted_of_detChar {F : Type*} [Field F] [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]]
    {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {ϖ : Fˣ} {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} {x : ρ}
    (hϖ : v ϖ.val = WithZero.exp (-1))
    [∀ z : ρ, Module.Finite ℂ ((cyclicSpan ρ.ρ z).submoduleOf (levelSpace ρ.ρ proIwahori 1))]
    (hB : IsUnitary ρ.ρ B) {n : Type*} {r : ℕ} {χ : Fin r → MulChar 𝓀[F] ℂ} [Fintype n]
    [DecidableEq n] (e : n ≃ Fin N) (hχ : Injective χ) {m : Fin r → ℕ} (hm : ∑ a : Fin r, m a = N)
    (hx : ∀ k : intGL n 𝒪[F], intGL.map (residue 𝒪[F]) k = 1 → ρ (reindexGL e k.val) x = x)
    {s : GL n 𝓀[F] → intGL n 𝒪[F]} (h_lift : ∀ g : GL n 𝓀[F], intGL.map (residue 𝒪[F]) (s g) = g)
    (h_sum_ne : ∑ᶠ g : GL n 𝓀[F],
        star ((∏ a : Fin r, (detChar (χ a)).rankPart (m a)).evalGL g) •
          ρ (reindexGL e (s g).val) x ≠ 0) :
    ∃ y ∈ cyclicSpan ρ.ρ x, ∃ (θ : Fin N → Fˣ →* ℂˣ) (c : Fin N → Fin r),
      IsIwahoriEigen ρ (torusChar θ) y ∧
      (Antitone fun i : Fin N ↦ ‖(θ i ϖ : ℂ)‖) ∧
      (∀ a : Fin r, card {i : Fin N // c i = a} = m a) ∧
      ∀ (t : Fˣ) (ht_unit : v t.val = 1) (i : Fin N),
        (θ i t : ℂ) = χ (c i) (residue 𝒪[F] ⟨t, ht_unit.le⟩) := by
  -- Transport the integral action and determinant-character sum to `GL (Fin N) 𝒪[F]` and apply
  -- Tau Ceti's parahoric extraction theorem to get an `I₁`-fixed `y` with torus type `b`.
  let ρ₀ : Representation ℂ (GL (Fin N) 𝒪[F]) ρ :=
    ρ.ρ.comp (GeneralLinearGroup.map (algebraMap 𝒪[F] F))
  let s' (g : GL (Fin N) 𝓀[F]) : GL (Fin N) 𝒪[F] :=
    reindexGL e (intGL.map (RingHom.id 𝒪[F]) (s ((reindexGL e).symm g)))
  have hs' (g : GL (Fin N) 𝓀[F]) : GeneralLinearGroup.map (residue 𝒪[F]) (s' g) = g := by
    rw [show GeneralLinearGroup.map (residue 𝒪[F]) (s' g) =
      reindexGL e (intGL.map (residue 𝒪[F]) (s ((reindexGL e).symm g))) from
      Units.ext (Matrix.ext fun _ _ ↦ rfl), h_lift, (reindexGL e).apply_symm_apply]
  have hx' : ∀ u ∈ (GeneralLinearGroup.map (residue 𝒪[F]) (n := Fin N)).ker, ρ₀ u x = x := by
    intro u hu
    let k : intGL n 𝒪[F] := ⟨GeneralLinearGroup.map 𝒪[F].subtype ((reindexGL e).symm u),
      ⟨(reindexGL e).symm u, rfl⟩⟩
    have hk_res : intGL.map (residue 𝒪[F]) k = 1 := by
      rw [show intGL.map (residue 𝒪[F]) k =
        (reindexGL e).symm (GeneralLinearGroup.map (residue 𝒪[F]) u) from
        Units.ext (Matrix.ext fun _ _ ↦ rfl), hu, map_one]
    have hk_val : reindexGL e k.val = GeneralLinearGroup.map (algebraMap 𝒪[F] F) u :=
      Units.ext (Matrix.ext fun _ _ ↦ congrArg (algebraMap 𝒪[F] F) (by simp [reindexGL]))
    exact (congrArg (ρ · x) hk_val).symm.trans (hx k hk_res)
  -- Identify `New.Hall` with `TauCeti.HallAlgebra` on the determinant-character product.
  let P : Hall 𝓀[F] := ∏ a : Fin r, (detChar (χ a)).rankPart (m a)
  let P' : TauCeti.HallAlgebra 𝓀[F] :=
    ∏ a : Fin r, TauCeti.HallAlgebra.rankPart (m a) (χ a).detChar
  have h_hall : hallEquiv P = P' := by
    let f : Hall 𝓀[F] →* TauCeti.HallAlgebra 𝓀[F] :=
      ⟨⟨hallEquiv, hallEquiv_one⟩, fun _ _ ↦ hallEquiv_mul⟩
    refine (map_prod f _ _).trans (Finset.prod_congr rfl fun a _ ↦ ?_)
    ext c
    obtain ⟨c, rfl⟩ := simClassEquiv.surjective c
    rw [← simClassOf_out c, simClassEquiv_simClassOf]
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, hallEquiv_apply, simClassEquiv_symm_ofEnd,
      Hall.rankPart, TauCeti.HallAlgebra.rankPart_apply, detChar, MulChar.detChar_apply,
      TauCeti.SimilarityClass.dim_ofEnd, TauCeti.SimilarityClass.charpoly_ofEnd, dim_simClassOf,
      charpoly_simClassOf]
  have hne' :
      ∑ g : GL (Fin N) 𝓀[F], star ((P'.toClassFunction (Fin N)).val g) • ρ₀ (s' g) x ≠ 0 := by
    rw [finsum_eq_sum_of_fintype] at h_sum_ne
    refine (Fintype.sum_equiv (reindexGL e).toEquiv _ _ fun g ↦ ?_).symm.trans_ne h_sum_ne
    have hg : GeneralLinearGroup.map (algebraMap 𝒪[F] F) (s' (reindexGL e g)) =
        reindexGL e (s g).val := by
      dsimp only [s']; rw [(reindexGL e).symm_apply_apply]
      exact Units.ext (Matrix.ext fun _ _ ↦ rfl)
    have h_eval : (P'.toClassFunction (Fin N)).val (reindexGL e g) = P.evalGL g := by
      rw [← h_hall, TauCeti.HallAlgebra.toClassFunction_apply, hallEquiv_apply,
        simClassEquiv_symm_ofEnd, Hall.evalGL,
        show ((reindexGL e g : GL (Fin N) 𝓀[F]) : Matrix (Fin N) (Fin N) 𝓀[F]) =
          g.val.submatrix e.symm e.symm from rfl, simClassOf_submatrix e.symm g.val]
    exact congrArg₂ (star · • ρ · x) h_eval.symm hg.symm
  obtain ⟨b, y, -, hcard, hy_span, hy_ne, hy_iw, hy_diag, hy_perm⟩ :=
    Representation.exists_iwahoriOne_fixed_of_sum_detChar_ne_zero ρ₀ hs' hx' hχ
      (by rw [Fintype.card_fin]; exact hm) hne'
  have hy_mem : y ∈ cyclicSpan ρ.ρ x :=
    span_le.mpr (Set.range_subset_iff.mpr fun g ↦ subset_span
      (show ρ₀ g x ∈ Set.range fun h : GL (Fin N) F ↦ ρ h x from ⟨_, rfl⟩)) hy_span
  have hy_fixed : y ∈ levelSpace ρ.ρ proIwahori := by
    rintro ⟨g, hg⟩
    rw [proIwahori_eq_map_iwahoriOne] at hg; obtain ⟨k, hk, rfl⟩ := hg
    exact (hy_iw k hk).trans (one_smul ℂ y).symm
  -- Extend the residue map to `F` to state the torus eigencharacter `τ` on `GL (Fin N) F`.
  obtain ⟨R, hR⟩ : ∃ R : F → 𝓀[F], ∀ a : 𝒪[F], R a = residue 𝒪[F] a :=
    ⟨extend Subtype.val (residue 𝒪[F]) 0, Subtype.val_injective.extend_apply _ _⟩
  let τ (t : Fin N → Fˣ) : ℂ := ∏ i : Fin N, χ (b i) (R (t i))
  have hτ (t : Fin N → Fˣ) (ht : diagGL t ∈ intGL (Fin N) 𝒪[F]) : ρ (diagGL t) y = τ t • y := by
    let u (i : Fin N) : 𝒪[F]ˣ :=
      ⟨⟨t i, by have h := (mem_intGL.mp ht).1 i i; rwa [coe_diagGL, diagonal_apply_eq] at h⟩,
        ⟨(t i)⁻¹.val, by
          have h := (mem_intGL.mp ht).2 i i
          rwa [← map_inv, coe_diagGL, diagonal_apply_eq, Pi.inv_apply] at h⟩,
        Subtype.ext (t i).mul_inv, Subtype.ext (t i).inv_mul⟩
    have hdiag : GeneralLinearGroup.map (algebraMap 𝒪[F] F) (GeneralLinearGroup.diagonal u) =
        diagGL t := by rw [TauCeti.map_diagGL, diagGL_eq_tauCeti]; rfl
    rw [← hdiag]
    exact (hy_diag u).trans (congrArg (· • y)
      (Finset.prod_congr rfl fun i _ ↦ congrArg (χ (b i)) (hR (u i)).symm))
  have hτ_single (i : Fin N) (ε : Fˣ) : τ (mulSingle i ε) = χ (b i) (R ε) := by
    have hR1 : R 1 = 1 := (hR 1).trans (map_one _)
    simp [τ, mulSingle_apply, apply_ite, hR1]
  have h_perm (σ : Equiv.Perm (Fin N))
      (hσ : ∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → τ (mulSingle i ε) = τ (mulSingle (σ i) ε)) :
      ∃ c : ℂ, ρ (permGL σ) y = c • y := by
    obtain ⟨c, hc⟩ := hy_perm σ fun i u ↦ by
      have h := (hσ i (Units.map (algebraMap 𝒪[F] F : 𝒪[F] →* F) u)
        ((Valuation.integer.integers _).valuation_unit u)).symm
      rw [hτ_single (σ i), hτ_single i] at h
      rw [← hR u]
      exact h
    exact ⟨c, (permGL_eq_tauCeti (R := F) σ ▸ TauCeti.map_permutationGL (algebraMap 𝒪[F] F) σ) ▸ hc⟩
  -- `exists_sorted_isIwahoriEigen_of_diagGL_smul` gives `θ`, a permutation `σ` sorting it, and an
  -- eigenvector for `θ ∘ σ`.
  obtain ⟨θ, -, hθ, σ, h_anti, z, hz, hz_eig⟩ :=
    exists_sorted_isIwahoriEigen_of_diagGL_smul hϖ hy_fixed hτ h_perm hB hy_ne
  refine ⟨z, span_le.mpr (Set.range_subset_iff.mpr fun g ↦ apply_mem_cyclicSpan g y hy_mem) hz,
    θ ∘ σ, b ∘ σ, hz_eig, h_anti, fun a ↦ ?_, fun t ht i ↦ ?_⟩
  · exact (card_congr (σ.subtypeEquiv fun _ ↦ Iff.rfl)).trans (hcard a)
  · rw [← hR ⟨t, ht.le⟩]
    exact (hθ (σ i) t ht).trans (hτ_single (σ i) t)

end ExponentOfLabel
