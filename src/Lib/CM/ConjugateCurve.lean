module

import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Lattice
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Translate
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.TranslateCongruence
public import Lib.CM.GoodReduction
public import Lib.CM.Sigma.ThetaSections
import Lib.General.NumberTheory.SUnitsAndClassNumber

/-!
# Galois conjugates of CM curves: conjugate sections, isogenies and translates of θ

Let `σ` be a field automorphism of `ℂ`, and let `C`, `C'` be CM data (`New.CMLattice`) with
`C'.a₁ = σ C.a₁`, so that their cubics y² + a₁xy = x³ + x are conjugate under `σ`. Write `θ`, `θ'`
for their theta functions, and `New.taylorVia σ f` for the Taylor series of `f` at 0 with `σ`
applied to its coefficients. The bare letter `σ` is the automorphism, while `C.σ` is the sigma
function of the lattice of `C`. For `σ ∈ Aut(ℂ/K)` with `K = ℚ(√-d)` (`quadInt d` is the image of
`𝓞_K` in `ℂ`, fixed by `σ`), a conjugate CM datum exists, and conjugation extends to isogenies and
to translates of `θ`; this is a step towards `New.CMLattice.complex_multiplication_theta`.

## Main definitions and results

* `New.conj_isogeny_mul_mem_lattice`: conjugation transports isogenies between CM lattices.
* `New.CMLattice.galConjugate`: a chosen CM datum with invariant `σ a₁`.
* `New.CMLattice.taylorAtZero_theta_eq_taylorVia`: for a CM datum `D` with invariant `σ a₁`, the
  Taylor series of the theta function is the conjugate of that of `θ`.
* `New.CMLattice.exists_taylorVia_twistedTranslate_theta`: when the lattice of `C` is `Ω 𝓞_K` and
  `S` is a finite subset of `K`, there is a period `v` of `D` such that, for all `s ∈ S`, the Taylor
  series of the translate by `s v` of the theta function of `D` is the conjugate of that of the
  translate of `θ` by `s Ω`.

Notions from other files:
* `New.CMLattice.θ`: The twisted translate (`twistedTranslate 1 u f` is
  `z ↦ exp(−π(zū + |u|²/2)/area Λ) f(z + u)`) of the sigma function `C.σ` by the point t of order
  two, normalised to 1 at 0; it vanishes exactly on t + Λ.
* `New.CMLattice.translatedX`, `New.CMLattice.translatedY`: The coordinates x(z) = ℘(z + t) − ℘(t)
  and y(z) = ½(℘′(z + t) − a₁x(z)) of the curve.
* `New.CMLattice.sections`: The sections of degree m: theta functions for the lattice Λ with
  hermitian form mH and multiplier χ^m, for the hermitian form H and multiplier χ of `θ`.
* `PeriodPair.IsIsogeny`: L.IsIsogeny M a N says that a maps the periods of L to those of M and that
  a·ā·area(L) = N·area(M).
* `New.CMLattice.monomialSection`: For j = (a, b, c), the section θ^a·(C.σ²)^b·G^c of degree
  a + 2b + 3c, with C.σ the sigma function and G = `New.CMLattice.translatedYThetaCube`.

## Relation to the literature

Part of a known result: Main theorem of complex multiplication for elliptic curves, soft form. See
`Lib.CM.ChowlaSelberg`. No reciprocity law is used: the conjugate lattice comes from uniformisation,
and points are matched by transporting sections.
-/

@[expose] public section

/-!
## Bridge to Tau Ceti's CM lattices and theta spaces

Identify `New.CMLattice`, its Appell–Humbert data, sigma and theta functions, and Taylor series at
`0` with the corresponding Tau Ceti objects so that conjugation of isogenies, CM lattices, theta
series, and twisted translates delegates directly to Tau Ceti.
-/

namespace New

open PowerSeries CMLattice PeriodPair Submodule

/-- Tau Ceti's `cmOmega d` equals `quadGen d = (1 + i √d) / 2`. -/
private lemma cmOmega_eq_quadGen (d : ℕ) : TauCeti.cmOmega d = quadGen d := by
  rw [TauCeti.cmOmega_def, quadGen, mul_comm]

/-- `(L.hermitianForm, sigmaSign L)` agrees with Tau Ceti's `ZLattice.sigmaSignData L.lattice`. -/
private lemma toAppellHumbertData_sigmaSign (L : PeriodPair) :
    (isAppellHumbert_hermitianForm (L := L)).toAppellHumbertData =
      ZLattice.sigmaSignData L.lattice := by
  refine TauCeti.AppellHumbertData.ext
    (by ext l; simp [IsAppellHumbert.toAppellHumbertData, ZLattice.form_sigmaSignData_apply,
      PeriodPair.covolume_lattice, area, mul_comm])
    (by ext l; simp [IsAppellHumbert.toAppellHumbertData, ZLattice.coe_sigmaSign, sigmaSign])

/-- `L.σ` agrees with Tau Ceti's reduced sigma function `L.reducedSigma`. -/
private lemma sigma_eq_reducedSigma (L : PeriodPair) : L.σ = L.reducedSigma := by
  refine PeriodPair.eq_reducedSigma_of_mem_thetaSpace_sigmaSignData ?_ deriv_sigma_zero
  rw [← toAppellHumbertData_sigmaSign, IsAppellHumbert.mem_thetaSpace_toAppellHumbertData]
  exact sigma_mem_thetaSpace

/-- A `PeriodPair.IsIsogeny` induces a `ZLattice.IsIsogeny` on the period lattices. -/
private lemma isIsogeny_toZLattice {L M : PeriodPair} {a : ℂ} {N : ℕ}
    (h : L.IsIsogeny M a N) : ZLattice.IsIsogeny L.lattice M.lattice a N :=
  ⟨by rintro _ ⟨l, hl, rfl⟩; exact h.1 l hl, by
    rw [PeriodPair.covolume_lattice, PeriodPair.covolume_lattice]
    exact_mod_cast (Complex.mul_conj' a ▸ h.2)⟩

/-- For a function analytic at `0`, `New.taylorAtZero` agrees with `TauCeti.taylorSeries · 0`. -/
private lemma taylorAtZero_eq_taylorSeries {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    taylorAtZero f = TauCeti.taylorSeries f 0 := by
  ext n
  rw [coeff_taylorAtZero, ← hf.factorial_smul_coeff_taylorSeries n, nsmul_eq_mul,
    mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

variable {d : ℕ}

/-- Every `C : CMLattice d` satisfies `PeriodPair.IsNormalizedPointed`. -/
private lemma CMLattice.isNormalizedPointed (C : CMLattice d) :
    C.periodPair.IsNormalizedPointed C.t C.a₁ :=
  ⟨C.t_notMem, by rw [two_mul]; exact C.two_t_mem, C.g₂_eq, C.a₁_sq⟩

/-- Every `C : CMLattice d` (with `d ≡ 7 mod 8` prime) satisfies `PeriodPair.IsCMLattice`. -/
private lemma CMLattice.isCMLattice [PrimeSevenModEight d] (C : CMLattice d) :
    C.periodPair.IsCMLattice d C.t C.a₁ :=
  ⟨C.isNormalizedPointed,
    fun hl ↦ cmOmega_eq_quadGen d ▸ C.mul_mem_of_quadInt quadGen_mem_quadInt hl,
    by rw [two_mul]; exact C.two_t_mem,
    cmOmega_eq_quadGen d ▸ C.quadGen_mul_t_notMem.1,
    cmOmega_eq_quadGen d ▸ C.quadGen_mul_t_notMem.2⟩

/-- Build a `New.CMLattice d` from Tau Ceti's `PeriodPair.IsCMLattice d t a₁`. -/
private noncomputable def CMLattice.ofIsCMLattice [PrimeSevenModEight d]
    {L : PeriodPair} {t a₁ : ℂ} (h : L.IsCMLattice d t a₁) : CMLattice d :=
  { periodPair := L, t, a₁, g₂_eq := h.isNormalizedPointed.g₂_eq
    two_t_mem := by rw [← two_mul]; exact h.isNormalizedPointed.two_mul_mem
    t_notMem := h.isNormalizedPointed.notMem
    a₁_sq := h.isNormalizedPointed.a₁_sq
    quadGen_mul_t_notMem :=
      cmOmega_eq_quadGen d ▸ ⟨h.isCMPoint.cmOmega_mul_notMem, h.isCMPoint.conj_cmOmega_mul_notMem⟩
    mul_mem_of_quadInt := by
      rintro _ _ ⟨y, rfl⟩ x hx
      -- `𝓞_K = ℤ[β_K]`, so stability under `ω = β_K` extends to all of `quadInt d`.
      have hy : y ∈ Algebra.adjoin ℤ {QuadField.betaK d} :=
        (QuadField.different_eq_span_and_adjoin_betaK d).2.symm ▸ trivial
      induction hy using Algebra.adjoin_induction generalizing x with
      | mem _ hu =>
        exact Set.mem_singleton_iff.mp hu ▸
          (cmOmega_eq_quadGen d ▸ h.isCMPoint.cmOmega_mul_mem hx : quadGen d * x ∈ L.lattice)
      | algebraMap r =>
        simp only [eq_intCast, map_intCast, ← zsmul_eq_mul]; exact L.lattice.smul_mem r hx
      | add _ _ _ _ ih₁ ih₂ => rw [map_add, add_mul]; exact add_mem (ih₁ hx) (ih₂ hx)
      | mul _ _ _ _ ih₁ ih₂ => rw [map_mul, mul_assoc]; exact ih₁ (ih₂ hx) }

/-- Degree-`m` sections of `C` agree with Tau Ceti's degree-`m` theta space for `C.θ`. -/
private lemma CMLattice.mem_sections_iff_mem_thetaSpace (C : CMLattice d) (m : ℕ) {f : ℂ → ℂ} :
    f ∈ C.sections m ↔ f ∈ (m • (ZLattice.sigmaSignData C.Λ +
      TauCeti.AppellHumbertData.ofAddChar
        ((ZLattice.sigmaSignData C.Λ).riemannChar C.t))).thetaSpace := by
  have h1 : C.isAppellHumbert_multiplier.toAppellHumbertData = ZLattice.sigmaSignData C.Λ +
      TauCeti.AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData C.Λ).riemannChar C.t) :=
    TauCeti.AppellHumbertData.ext
      ((congrArg _ (toAppellHumbertData_sigmaSign C.periodPair)).trans
        (TauCeti.AppellHumbertData.form_add_ofAddChar _ _).symm)
      (by ext l; simp [IsAppellHumbert.toAppellHumbertData, ZLattice.coe_sigmaSign, multiplier,
        sigmaSign, RealComplexForm.riemannPhase, riemannForm_hermitianForm,
        PeriodPair.covolume_lattice, area, mul_comm (starRingEnd ℂ (l : ℂ)) C.t, mul_right_comm,
        -Complex.mul_im])
  have hm : (C.isAppellHumbert_multiplier.nsmul m).toAppellHumbertData =
      m • C.isAppellHumbert_multiplier.toAppellHumbertData :=
    TauCeti.AppellHumbertData.ext (by ext l; rfl) (by
      ext l; rw [TauCeti.AppellHumbertData.semichar_nsmul, Pi.pow_apply, Circle.coe_pow]; rfl)
  rw [← h1, ← hm, IsAppellHumbert.mem_thetaSpace_toAppellHumbertData]

/-- Degree-1 twisted translation on `C` agrees with `ZLattice.sigmaSignData`'s. -/
private lemma CMLattice.twistedTranslate_one_eq (C : CMLattice d) (y : ℂ) (f : ℂ → ℂ) :
    C.twistedTranslate 1 y f = (ZLattice.sigmaSignData C.Λ).twistedTranslate y f := by
  change (1 • C.hermitianForm).thetaShift y f = _
  rw [one_smul, ← toAppellHumbertData_sigmaSign,
    IsAppellHumbert.toAppellHumbertData_twistedTranslate]

/-- `C.θ` agrees with Tau Ceti's `PeriodPair.translatedTheta`. -/
private lemma CMLattice.theta_eq_translatedTheta (C : CMLattice d) :
    C.θ = C.periodPair.translatedTheta C.t := by
  ext z
  rw [θ, C.twistedTranslate_one_eq, sigma_eq_reducedSigma, PeriodPair.translatedTheta_def]
  simp [TauCeti.AppellHumbertData.twistedTranslate_apply, Complex.exp_add, field]

end New

section ConjugateCurve

namespace New

open CMLattice PowerSeries

variable {d d' : ℕ} {C D : CMLattice d} {C' D' : CMLattice d'} {a : ℂ} [PrimeSevenModEight d]
  (σ : Gal(ℂ/QuadField d))

/-! ### Conjugate isogenies -/

section ConjugateIsogeny

variable {N : ℕ} (hC : C'.a₁ = σ C.a₁) (hD : D'.a₁ = σ D.a₁) (ha : C.IsIsogeny D.periodPair a N)
include hC hD ha

/-- Let `a` be an isogeny of degree `N` from `C` to `D` (it maps periods to periods and
`a * conj a * area C = N * area D`), and let the invariants `a₁` of `C'`, `D'` be the
`σ`-conjugates of those of `C`, `D`, for `σ` an automorphism of `ℂ` over `ℚ(√-d)`. Then `σ a`
takes periods of `C'` to periods of `D'`. -/
lemma conj_isogeny_mul_mem_lattice {l : ℂ} (hl : l ∈ C'.Λ) :
    σ a * l ∈ D'.Λ :=
  C.isCMLattice.conjugate_mul_mem D.isCMLattice (PrimeSevenModEight.mod_eight (d := d))
    (isIsogeny_toZLattice ha) σ.toRingEquiv
    (hC ▸ C'.isNormalizedPointed) (hD ▸ D'.isNormalizedPointed) hl

end ConjugateIsogeny

omit [PrimeSevenModEight d] in
/-- An automorphism of `ℂ` over `K` fixes the elements of `quadInt d`, the image of `𝓞_K` in `ℂ`. -/
@[simp, grind =]
lemma map_eq_self_of_mem_quadInt (ha : a ∈ quadInt d) : σ a = a := by
  obtain ⟨x, rfl⟩ := ha
  exact σ.commutes (x : QuadField d)

/-! ### The conjugate CM datum -/

namespace CMLattice

variable (C)

/-- For a CM datum `C` with `d` a prime `≡ 7 (mod 8)` and an automorphism `σ` of `ℂ` over
`K = ℚ(√-d)` there is a CM datum whose number `a₁` is the conjugate `σ C.a₁` of that of `C`.
The proof takes the lattice with the invariants `σ g₂`, `σ g₃`.

The proof uses [Sutherland, *Elliptic curves over C (part 2)*
(Corollary 15.12 (Uniformization Theorem), p. 8)][sutherland2023]. -/
lemma exists_galConjugate : ∃ C' : CMLattice d, C'.a₁ = σ C.a₁ := by
  obtain ⟨L', t', h', -, -⟩ := C.isCMLattice.exists_galConjugate
    (PrimeSevenModEight.mod_eight (d := d)) σ.toRingEquiv
  exact ⟨ofIsCMLattice h', rfl⟩

/-- The conjugate curve: a chosen CM lattice whose number `a₁` is `σ C.a₁`, see
`New.CMLattice.galConjugate_a₁`. -/
noncomputable def galConjugate : CMLattice d := (C.exists_galConjugate σ).choose

/-- For `d` a prime `≡ 7 mod 8` and `σ` an automorphism of `ℂ` fixing `QuadField d = ℚ(√-d)`, the
Galois conjugate `C.galConjugate σ` of a CM lattice `C` has number `a₁` equal to `σ C.a₁`. Here `a₁`
is the chosen square root of `12 ℘(t)`, for `t` the 2-torsion point of `C`. -/
lemma galConjugate_a₁ : (C.galConjugate σ).a₁ = σ C.a₁ := (C.exists_galConjugate σ).choose_spec

end CMLattice

/-! ### The theta function of a conjugate datum -/

omit [PrimeSevenModEight d] in
variable (C) in
/-- A section is fixed by its zeros up to a constant. Let `g(z) = (T_u θ)(a z)`,
with `θ` and the twisted translation `T_u` formed for a CM datum `E`, be a section of degree `m` of
`C`. A section `f` of degree `m` of `C` that vanishes at the zeros of `g` is a constant multiple of
`g`. -/
lemma CMLattice.exists_eq_const_mul_twistedTranslate_theta {e m : ℕ}
    (E : CMLattice e) {f : ℂ → ℂ} {u : ℂ}
    (hg : (fun z : ℂ ↦ E.twistedTranslate 1 u E.θ (a * z)) ∈ C.sections m) (hf : f ∈ C.sections m)
    (h_zero : ∀ z : ℂ, E.twistedTranslate 1 u E.θ (a * z) = 0 → f z = 0) :
    ∃ c : ℂ, ∀ z : ℂ, f z = c * E.twistedTranslate 1 u E.θ (a * z) := by
  -- The quotient `q`, with `q * g = f`, is a section of degree `0`, hence constant.
  obtain ⟨q, hq_const, hq⟩ :=
    C.exists_mul_eq_of_mem_sections E u C.sections_zero_le_const hg hf rfl h_zero
  obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hq_const
  exact ⟨c, fun z ↦ by simp [← hq]⟩

namespace CMLattice

/-- `σ` fixes `TauCeti.cmOmega d`, since `cmOmega d = quadGen d ∈ quadInt d`. -/
private lemma map_cmOmega : σ.toRingEquiv (TauCeti.cmOmega d) = TauCeti.cmOmega d :=
  cmOmega_eq_quadGen d ▸ map_eq_self_of_mem_quadInt σ quadGen_mem_quadInt

/-- If `D.a₁ = σ C.a₁` for an automorphism `σ` of `ℂ` over `K`, the Taylor series at 0 of the
theta function of `D` is the `σ`-conjugate of that of `C`. -/
lemma taylorAtZero_theta_eq_taylorVia (hD : D.a₁ = σ C.a₁) :
    taylorAtZero D.θ = taylorVia σ C.θ := by
  rw [taylorVia, taylorAtZero_eq_taylorSeries (D.differentiable_theta.analyticAt 0),
    taylorAtZero_eq_taylorSeries (C.differentiable_theta.analyticAt 0),
    D.theta_eq_translatedTheta, C.theta_eq_translatedTheta]
  exact C.isCMLattice.taylorSeries_translatedTheta_eq_map (PrimeSevenModEight.mod_eight (d := d))
    σ.toRingEquiv (map_cmOmega σ) (hD ▸ D.isCMLattice)

/-- Transport sections of `C` to `D` with conjugate Taylor series and scaled values at `z`. -/
private lemma exists_conjugate_section_eq_taylorVia (hD : D.a₁ = σ C.a₁) (z : ℂ) :
    ∃ u : ℂ, ∃ μ ≠ (0 : ℂ), ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ C.sections m →
      ∃ g ∈ D.sections m, taylorAtZero g = taylorVia σ f ∧ g z = μ ^ m * σ (f u) := by
  obtain ⟨u, μ, -, tr⟩ := C.isCMLattice.exists_conjugate_section_eq_map
    (PrimeSevenModEight.mod_eight (d := d)) σ.toRingEquiv (map_cmOmega σ) (hD ▸ D.isCMLattice) z
  refine ⟨u, μ, tr.ne_zero, fun {m f} hf ↦ ?_⟩
  obtain ⟨g, hg, hser, hval⟩ := PeriodPair.isSectionTransport_iff.mp tr
    ((C.mem_sections_iff_mem_thetaSpace m).mp hf)
  have hg' := (D.mem_sections_iff_mem_thetaSpace m).mpr hg
  exact ⟨g, hg', by rw [taylorVia, taylorAtZero_eq_taylorSeries (hg'.1.analyticAt 0),
    taylorAtZero_eq_taylorSeries (hf.1.analyticAt 0)]; exact hser, hval⟩

/-! ### Translates of θ by torsion points -/

variable (C D)

section

omit [PrimeSevenModEight d]

/-- The twisted translate of `θ` by `u + u` takes the value `θ u` at `-u`. -/
lemma twistedTranslate_add_self_apply_neg (u : ℂ) :
    C.twistedTranslate 1 (u + u) C.θ (-u) = C.θ u := by
  -- `hermitianForm` stays folded: the exponent of the translate vanishes by linearity alone.
  simp [thetaShift_apply, -hermitianForm_apply]

/-- If `θ u = 0`, the twisted translate of `θ` by `u + u` takes the value `-1` at 0. -/
lemma twistedTranslate_add_self_apply_zero {u : ℂ} (hu : C.θ u = 0) :
    C.twistedTranslate 1 (u + u) C.θ 0 = -1 := by
  rw [C.twistedTranslate_one_eq, C.theta_eq_translatedTheta]
  exact C.periodPair.twistedTranslate_translatedTheta_add_self_apply_zero C.t_notMem
    (by rw [two_mul]; exact C.two_t_mem) (C.theta_eq_translatedTheta ▸ hu)

/-- Let `N u` be a period of `C` for a natural number `N`, and let `l` be a period. Then the
twisted translate `z ↦ exp (-π (z ū + |u|² / 2) / area Λ) * θ (z + u)` of the theta function by the
point `u + 2 N l` is its twisted translate by `u`. -/
lemma twistedTranslate_theta_add_two_mul {u l : ℂ} {N : ℕ}
    (hu : (N : ℂ) * u ∈ C.Λ) (hl : l ∈ C.Λ) :
    C.twistedTranslate 1 (u + 2 * N * l) C.θ = C.twistedTranslate 1 u C.θ := by
  rw [C.twistedTranslate_one_eq, C.twistedTranslate_one_eq, C.theta_eq_translatedTheta]
  exact C.periodPair.twistedTranslate_translatedTheta_add_two_mul
    (by rw [two_mul]; exact C.two_t_mem) hu hl

end

/-- Let `e` and `m` be nonzero natural numbers such that `Ω e` and `m s Ω` are periods of `C`, and
let `(s' - s) / (2 m e)` be integral. Then the translate of `θ` by `s' Ω` is its translate by
`s Ω`. -/
lemma twistedTranslate_theta_eq_of_isIntegral {Ω : ℂ} {e m : ℕ}
    {s s' : QuadField d} (he : e ≠ 0) (hm : m ≠ 0) (hΩ : Ω * e ∈ C.Λ) (hs : (m : ℂ) * (s * Ω) ∈ C.Λ)
    (h_int : IsIntegral ℤ ((s' - s) / ((2 * m * e : ℕ) : QuadField d))) :
    C.twistedTranslate 1 (s' * Ω) C.θ = C.twistedTranslate 1 (s * Ω) C.θ := by
  -- `s' Ω = s Ω + 2 m l` with the period `l = k Ω e`, where `k = (s' - s) / (2 m e)`.
  let k : QuadField d := (s' - s) / ((2 * m * e : ℕ) : QuadField d)
  have hl : (k : ℂ) * (Ω * e) ∈ C.Λ := C.mul_mem_of_quadInt ⟨⟨k, h_int⟩, rfl⟩ hΩ
  have h_split : (s' : ℂ) * Ω = s * Ω + 2 * m * (k * (Ω * e)) := by
    push_cast [k, show ((2 : QuadField d) : ℂ) = 2 from map_ofNat (QuadField d).val 2]
    field
  rw [h_split, C.twistedTranslate_theta_add_two_mul hs hl]

/-- Let `n` be an integer with `n s ∈ 𝓞_K`, and let `v` be a period of `C`. The translate of
`θ` by `s v`, taken at `n z`, is a section of degree `n²`. -/
lemma twistedTranslate_theta_comp_intCast_mul_mem {n : ℤ} {s v : ℂ}
    (hs : n * s ∈ quadInt d) (hv : v ∈ C.Λ) :
    (fun z : ℂ ↦ C.twistedTranslate 1 (s * v) C.θ (n * z)) ∈ C.sections (1 * (n * n).natAbs) := by
  have h_per : n * (s * v) ∈ C.Λ := by simpa [mul_assoc] using C.mul_mem_of_quadInt hs hv
  have h_isog : C.IsIsogeny C.periodPair (starRingEnd ℂ n) (n * n).natAbs :=
    ⟨fun l hl ↦ by simpa using zsmul_mem hl n, by simp⟩
  simpa using C.twistedTranslate_comp_mem h_isog h_per

variable {C D} in
/-- Suppose that for all `m`, every section `f` of `D` of degree `m` has a `σ`-conjugate section of
`C` with value `μ ^ m * σ (f u')` at `u`, `σ` being an automorphism of `ℂ` over `K`. Then for
`a ∈ quadInt d` there is one `N` such that, for all `m` and all such `f`, every entire function with
Taylor series conjugate to that of `f` takes the value `μ ^ (m N) * σ (f (a u'))` at `a u`. -/
lemma exists_forall_apply_mul_eq_pow_mul {u u' μ : ℂ} (ha : a ∈ quadInt d)
    (transport : ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ D.sections m →
      ∃ g ∈ C.sections m, taylorAtZero g = taylorVia σ f ∧ g u = μ ^ m * σ (f u')) :
    ∃ N : ℕ, ∀ {m : ℕ} {f g : ℂ → ℂ}, f ∈ D.sections m → taylorAtZero g = taylorVia σ f →
      Differentiable ℂ g → g (a * u) = μ ^ (m * N) * σ (f (a * u')) := by
  obtain ⟨N, hN⟩ := D.exists_isIsogeny_of_mem_quadInt ha
  refine ⟨N, fun {m f g} hf hfg _ ↦ ?_⟩
  -- Transport `f (a z)`; by uniqueness of Taylor series the result is `g (a z)`.
  obtain ⟨G, hG, hG_ser, hG_val⟩ := transport (D.comp_mul_mem_sections hN hf)
  obtain rfl : G = fun z : ℂ ↦ g (a * z) := by
    refine eq_of_taylorAtZero_eq hG.1 (by fun_prop) ?_
    simp (disch := fun_prop) [hG_ser, hfg, taylorVia, ← rescale_map,
      map_eq_self_of_mem_quadInt σ ha]
  exact hG_val

variable {C D} in
/-- In the situation of `exists_forall_apply_mul_eq_pow_mul` (each section `f` of degree `m` of `D`
gives a section of `C` with conjugate series and value `μ ^ m * σ (f u')` at `u`; `a ∈ quadInt d`)
let `μ ≠ 0`. If the Taylor series of the entire function `g` is conjugate to that of the section `f`
of `D`, then `g` vanishes at `a u` exactly when `f` vanishes at `a u'`. -/
lemma apply_mul_eq_zero_iff_of_transport {u u' μ : ℂ} {m : ℕ} {f g : ℂ → ℂ}
    (hμ : μ ≠ 0) (ha : a ∈ quadInt d)
    (transport : ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ D.sections m →
      ∃ g ∈ C.sections m, taylorAtZero g = taylorVia σ f ∧ g u = μ ^ m * σ (f u'))
    (hf : f ∈ D.sections m) (hfg : taylorAtZero g = taylorVia σ f) (hg : Differentiable ℂ g) :
    g (a * u) = 0 ↔ f (a * u') = 0 := by
  obtain ⟨N, hN⟩ := exists_forall_apply_mul_eq_pow_mul σ ha transport
  simp [hN hf hfg hg, hμ]

/-- The lattice description gives the period `2 n² w`. The scale `n` is nonzero because
the lattice contains the nonzero period `ω₁`. -/
private lemma scale_ne_zero_and_mem_lattice {n : ℤ} {w : ℂ}
    (hΛ : ∀ {l : ℂ}, l ∈ C.latticeModule ↔ ∃ a ∈ quadInt d, 2 * n ^ 2 * w * a = l) :
    n ≠ 0 ∧ 2 * n ^ 2 * w ∈ C.Λ := by
  refine ⟨?_, hΛ.2 ⟨1, by simp, mul_one _⟩⟩
  intro hn
  obtain ⟨a, -, h_period⟩ := hΛ.1 C.periodPair.ω₁_mem_lattice
  exact C.periodPair.ω₁_ne_zero (by simpa [hn] using h_period.symm)

/-- If the lattice of `C` is `2 n² w 𝓞_K` and the translate of `θ` by `2 n² s w` vanishes
at `n z`, then `z = (b - 2 n s) w` for some `b ∈ quadInt d`. -/
lemma exists_quadInt_of_twistedTranslate_theta_eq_zero {n : ℤ} {s w z : ℂ}
    (hΛ : ∀ {l : ℂ}, l ∈ C.latticeModule ↔ ∃ a ∈ quadInt d, 2 * n ^ 2 * w * a = l)
    (hz : C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ (n * z) = 0) :
    ∃ b ∈ quadInt d, z = (b - (n * s + n * s)) * w := by
  have hn : n ≠ 0 := (C.scale_ne_zero_and_mem_lattice hΛ).1
  replace hz : n * z + s * (2 * n ^ 2 * w) + C.t ∈ C.Λ := by simpa [thetaShift_apply] using hz
  -- Twice a point congruent to `C.t` modulo the lattice is a period.
  obtain ⟨b, hb, hb_eq⟩ : ∃ b ∈ quadInt d, 2 * n ^ 2 * w * b =
      n • (n * z + s * (2 * n ^ 2 * w) + C.t + (n * z + s * (2 * n ^ 2 * w) + C.t -
        (C.t + C.t))) :=
    hΛ.1 (zsmul_mem (add_mem hz (sub_mem hz C.two_t_mem)) n)
  refine ⟨b, hb, mul_left_cancel₀ (a := (2 * n ^ 2 : ℂ)) (by simp [hn]) ?_⟩
  rw [zsmul_eq_mul] at hb_eq
  linear_combination -hb_eq

variable {C D} in
/-- `sections m` are the theta functions with form `m H` and multiplier `χ^m`;
`twistedTranslate m y f` is `z ↦ exp(−mπ(zȳ + |y|²/2)/A) f(z + y)`, `A` the area of `Λ`; `quadInt d`
is the image of `𝓞_K` in `ℂ`. Suppose the Taylor series of `C.θ` at 0 is the `σ`-conjugate of that
of `D.θ`. Suppose also that each degree-`m` section `f` of `D` gives a section `g` of `C` with
conjugate series and `g w = μ^m σ(f w')`, where `μ ≠ 0`. Let `n s ∈ quadInt d` and `2 n² w' ∈ D.Λ`.
If `c` times the degree-1 translate of `C.θ` by `s 2n² w`, at `n z`, is a degree-`n²` section whose
series is the conjugate of that of the translate of `D.θ` by `s 2n² w'` at `n z`, then `c = 1`. -/
lemma eq_one_of_taylorVia_twistedTranslate_theta {n : ℤ} {s w w' c μ : ℂ}
    (hμ : μ ≠ 0) (hs : n * s ∈ quadInt d) (hv : 2 * n ^ 2 * w' ∈ D.Λ)
    (hθ : taylorAtZero C.θ = taylorVia σ D.θ)
    (transport : ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ D.sections m →
      ∃ g ∈ C.sections m, taylorAtZero g = taylorVia σ f ∧ g w = μ ^ m * σ (f w'))
    (hg : (fun z : ℂ ↦ c * C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ (n * z)) ∈
      C.sections (1 * (n * n).natAbs))
    (hg_ser : taylorAtZero (fun z : ℂ ↦
        c * C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ (n * z)) =
      taylorVia σ (fun z : ℂ ↦ D.twistedTranslate 1 (s * (2 * n ^ 2 * w')) D.θ (n * z))) :
    c = 1 := by
  -- The translate is by `2 p`, `p = n² s w`. At `n z = -p` its exponential factor is 1, so its
  -- value is `θ_C p`, as is that of `θ_C (n z)`; likewise for `D`. If `θ_C p = 0`, both translates
  -- take the value `-1` at 0.
  have h_scaled_mem (E : CMLattice d) :
      (fun z : ℂ ↦ E.θ (n * z)) ∈ E.sections (1 * (n * n).natAbs) := by
    simpa using E.twistedTranslate_theta_comp_intCast_mul_mem hs (zero_mem _)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ {m : ℕ} {f g : ℂ → ℂ}, f ∈ D.sections m →
      taylorAtZero g = taylorVia σ f → Differentiable ℂ g →
      g (-(n * s) * w) = μ ^ (m * N) * σ (f (-(n * s) * w')) :=
    exists_forall_apply_mul_eq_pow_mul σ (neg_mem hs) transport
  have h_shift : c * C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ (-(n * (n * s * w))) =
      μ ^ ((n * n).natAbs * N) *
        σ (D.twistedTranslate 1 (s * (2 * n ^ 2 * w')) D.θ (-(n * (n * s * w')))) := by
    simpa using hN (D.twistedTranslate_theta_comp_intCast_mul_mem hs hv) hg_ser hg.1
  have h_plain : C.θ (n * (n * s * w)) =
      μ ^ ((n * n).natAbs * N) * σ (D.θ (n * (n * s * w'))) := by
    have h_scaled : taylorAtZero (fun z : ℂ ↦ C.θ (n * z)) =
        taylorVia σ (fun z : ℂ ↦ D.θ (n * z)) := ext (by simp [hθ])
    simpa using hN (h_scaled_mem D) h_scaled (h_scaled_mem C).1
  have h_origin : c * C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ 0 =
      σ (D.twistedTranslate 1 (s * (2 * n ^ 2 * w')) D.θ 0) := by
    simpa using congrArg constantCoeff hg_ser
  have h_double (v : ℂ) : s * (2 * n ^ 2 * v) = n * (n * s * v) + n * (n * s * v) := by ring
  rw [h_double, h_double] at h_shift h_origin
  by_cases hp : C.θ (n * (n * s * w)) = 0
  · have hq : D.θ (n * (n * s * w')) = 0 := by simpa [hp, hμ] using h_plain
    rw [C.twistedTranslate_add_self_apply_zero hp,
      D.twistedTranslate_add_self_apply_zero hq] at h_origin
    simpa using h_origin
  · rw [twistedTranslate_add_self_apply_neg, twistedTranslate_add_self_apply_neg,
      ← h_plain] at h_shift
    exact (mul_eq_right₀ hp).1 h_shift

/-- Single-shift Taylor-series conjugacy for the twisted translate of `θ`. Under the transport
hypotheses of `eq_one_of_taylorVia_twistedTranslate_theta`, if `C.latticeModule` is `2 n² w 𝓞_K`
with `2 n² w' ∈ D.Λ` and `n s ∈ 𝓞_K`, then applying `σ` to the Taylor coefficients at 0
of `C`'s twisted translate of `θ` by `s (2 n² w)` gives those of `D`'s twisted translate of `θ` by
`s (2 n² w')`. -/
private lemma taylorVia_twistedTranslate_theta_eq {n : ℤ} {s w w' μ : ℂ}
    (hC : C.a₁ = σ.symm D.a₁)
    (hΛ : ∀ {z : ℂ}, z ∈ C.latticeModule ↔ ∃ a ∈ quadInt d, 2 * n ^ 2 * w * a = z)
    (hv : 2 * n ^ 2 * w' ∈ D.Λ) (hμ : μ ≠ 0)
    (hs : n * s ∈ quadInt d)
    (transport : ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ D.sections m →
      ∃ g ∈ C.sections m, taylorAtZero g = taylorVia σ.symm f ∧ g w = μ ^ m * σ.symm (f w')) :
    taylorVia σ (C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ) =
      taylorAtZero (D.twistedTranslate 1 (s * (2 * n ^ 2 * w')) D.θ) := by
  obtain ⟨hn, hΩ⟩ := C.scale_ne_zero_and_mem_lattice hΛ
  have hθ := taylorAtZero_theta_eq_taylorVia σ.symm hC
  have h_sec := D.twistedTranslate_theta_comp_intCast_mul_mem hs hv
  -- `g` is the transport of the translate by `s v` of `D.θ`, taken at `n z`.
  obtain ⟨g, hg, hg_ser, -⟩ := transport h_sec
  obtain ⟨c, hc⟩ := C.exists_eq_const_mul_twistedTranslate_theta C
    (C.twistedTranslate_theta_comp_intCast_mul_mem hs hΩ) hg fun z hz ↦ by
      obtain ⟨b, hb, rfl⟩ := C.exists_quadInt_of_twistedTranslate_theta_eq_zero hΛ hz
      have h_pt (u : ℂ) :
          n * ((b - (n * s + n * s)) * u) + s * (2 * n ^ 2 * u) = n * b * u := by ring
      refine (apply_mul_eq_zero_iff_of_transport σ.symm hμ (sub_mem hb (add_mem hs hs))
        transport h_sec hg_ser hg.1).2 ?_
      have h_zero := apply_mul_eq_zero_iff_of_transport σ.symm hμ (zsmul_mem hb n)
        transport D.theta_mem hθ C.theta_mem.1
      simpa [thetaShift_apply, h_pt] using
        h_zero.1 (by simpa [thetaShift_apply, h_pt] using hz)
  obtain rfl : g = _ := funext hc
  obtain rfl : c = 1 := eq_one_of_taylorVia_twistedTranslate_theta σ.symm hμ hs hv
    hθ transport hg hg_ser
  -- Apply `σ` to the `k`-th coefficient of `hg_ser` and undo the scaling by `n`.
  ext k
  simpa [hn] using congrArg σ (PowerSeries.ext_iff.1 hg_ser k)

/-- Let `d` be a prime `≡ 7 (mod 8)` and `K = ℚ(√-d)`. Let `C`, `D` be CM lattices, each a lattice
stable under `𝓞_K` with a point `t` of order two scaled so that `℘''(t) = 2`, a square root `a₁` of
`12 ℘(t)`, and a theta function `θ`. Suppose `D.a₁ = σ C.a₁` for an automorphism `σ` of `ℂ` over
`K`, and the lattice of `C` is `Ω 𝓞_K`. Then for every finite set `S ⊆ K` there is a period `v` of
`D` such that, for all `s ∈ S`, applying `σ` to the Taylor coefficients at 0 of the translate of `θ`
by `s Ω` gives those of the translate by `s v` of the theta function of `D`. The translate by `u` is
the twisted one, `z ↦ exp (-π (z ū + |u|² / 2) / area Λ) * θ (z + u)`. -/
lemma exists_taylorVia_twistedTranslate_theta (hD : D.a₁ = σ C.a₁) (Ω : ℂ)
    (hΛ : ∀ {z : ℂ}, z ∈ C.latticeModule ↔ ∃ a ∈ quadInt d, Ω * a = z) (S : Finset (QuadField d)) :
    ∃ v ∈ D.latticeModule, ∀ s ∈ S, taylorVia σ (C.twistedTranslate 1 (s * Ω) C.θ) =
      taylorAtZero (D.twistedTranslate 1 (s * v) D.θ) := by
  -- Take `n ≠ 0` with `n S ⊆ 𝓞_K`, write `Ω = 2 n² w` and transport by `σ.symm` from `D` to `C`;
  -- a point `w'` of `D` matches `w`, and `v = 2 n² w'`. The transport of `(T_{s v} θ_D)(n z)`
  -- vanishes at the zeros of `(T_{s Ω} θ_C)(n z)`, so it is a multiple of it, and comparing
  -- values gives the factor 1.
  obtain ⟨n, hn, hS⟩ := exists_integral_multiples ℤ ℚ S
  obtain ⟨w, rfl⟩ : (2 * n ^ 2 : ℂ) ∣ Ω := by simp [hn]
  have hC : C.a₁ = σ.symm D.a₁ := by simp [hD]
  have hΩ : 2 * n ^ 2 * w ∈ C.Λ := (C.scale_ne_zero_and_mem_lattice hΛ).2
  -- Transport sections of `D` to `C` with conjugate Taylor series.
  obtain ⟨w', μ, hμ, transport⟩ := exists_conjugate_section_eq_taylorVia (C := D) (D := C)
    σ.symm hC w
  -- The zeros of `C.σ ^ 2` and `D.σ ^ 2` are the periods, and their Taylor series are conjugate.
  have hσ_eq (E : CMLattice d) : E.monomialSection (0, 1, 0) =
      E.periodPair.monomialSection E.t E.a₁ 0 1 0 := by
    ext z; simp [monomialSection, PeriodPair.monomialSection_apply, sigma_eq_reducedSigma]
  have hσ_ser : taylorAtZero (C.monomialSection (0, 1, 0)) =
      taylorVia σ.symm (D.monomialSection (0, 1, 0)) := by
    rw [taylorVia, taylorAtZero_eq_taylorSeries ((C.differentiable_monomialSection _).analyticAt 0),
      taylorAtZero_eq_taylorSeries ((D.differentiable_monomialSection _).analyticAt 0),
      hσ_eq C, hσ_eq D, hC]
    exact D.isCMLattice.taylorSeries_monomialSection_eq_map (PrimeSevenModEight.mod_eight (d := d))
      σ.symm.toRingEquiv (map_cmOmega σ.symm) (hC ▸ C.isCMLattice) 0 1 0
  have hv : 2 * n ^ 2 * w' ∈ D.Λ := by
    have h_zero := apply_mul_eq_zero_iff_of_transport (a := (2 * n ^ 2 : ℂ)) σ.symm hμ
      (by exact_mod_cast intCast_mem (quadInt d) (2 * n ^ (2 : ℕ))) transport
      (D.monomialSection_mem (0, 1, 0)) hσ_ser (C.monomialSection_mem (0, 1, 0)).1
    have hD0 := h_zero.1 (by simp [monomialSection, hΩ])
    simp [monomialSection] at hD0
    exact hD0
  refine ⟨2 * n ^ 2 * w', hv, fun s hsS ↦ ?_⟩
  have hs : n * (s : ℂ) ∈ quadInt d :=
    ⟨⟨n * s, by simpa [zsmul_eq_mul, mem_integralClosure_iff] using hS s hsS⟩, rfl⟩
  exact C.taylorVia_twistedTranslate_theta_eq D σ hC hΛ hv hμ hs transport

end CMLattice

end New

end ConjugateCurve
