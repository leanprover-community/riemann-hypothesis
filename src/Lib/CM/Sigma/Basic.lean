module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma
import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Legendre
import Mathlib.Algebra.Order.Star.Real
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.GroupTheory.IndexNSmul
public import Lib.General.Analysis.MeanValueAndTaylor
public import Lib.General.NumberTheory.ImaginaryQuadraticField
public import Lib.Shimura.ComplexTheta.AppellHumbertData
import Lib.Shimura.ComplexTheta.DimensionFormula

/-!
# Sigma and Weierstrass functions, lattice invariants and lattices with complex multiplication

Let `L` be a period pair with lattice Λ, Weierstrass function ℘ and invariants g₂, g₃. The sigma
function `PeriodPair.σ` is obtained from the Weierstrass sigma function
`PeriodPair.weierstrassSigma` by a quadratic exponential factor `exp(c z² / 2)` so that it is an
odd theta function for the form H(l, z) = (π/A)·l̄·z, where A is the area of Λ. Its addition
formula gives the duplication formula of σ and the classical facts on ℘.

## Main definitions and results

* `PeriodPair.σ`, `New.sigma_add_mul_sigma_sub`: for u and v outside Λ,
  σ(u + v)σ(u − v) = (℘(v) − ℘(u))σ(u)²σ(v)².
* `PeriodPair.exists_weierstrassP_eq_of_cubic`: every point of `y² = 4x³ - g₂x - g₃` is
  `(℘ z, ℘' z)`.
* `New.sigma_two_mul`: the duplication formula `σ(2z) = -℘'(z) σ(z)⁴`.
* `New.CMLattice d`: a lattice `Λ` with a point `t` of order two such that `℘''(t) = 2` and a
  square root `a₁` of `12 ℘(t)`. For `d ≠ 0` the lattice is also stable under multiplication by
  `New.quadInt d`, and neither `ω t` nor `ω̄ t` lies in it, where `ω = New.quadGen d`.
* `New.exists_lattice_eq_mul_tau`: every lattice is a(ℤτ + ℤ) with τ in the upper half plane.
* `New.g₂_pow_three_sub_g₃_sq_eq_discriminant`: g₂³ − 27 g₃² of that lattice in terms of Δ(τ).

Notions from other files:
* `New.RealComplexForm.thetaSpace` Λ B χ: the entire f with f(z + l) = χ(l)·exp(B(l, z) + B(l,
  l)/2)·f(z) for l ∈ Λ. A `New.ThetaTori.LatticeForm Λ` is a form B that carries Λ in its type.
* `New.RealComplexForm.riemannForm`: the Riemann form of B, E(u, v) = Im(B(u, v) − B(v, u))/(2π).
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on Λ one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)).

## Relation to the literature

Known result: Sigma and theta functions of a lattice, their addition and doubling formulas, and
uniformisation. Here sigma is the Weierstrass sigma product adjusted by a quadratic exponential,
and the origin is moved to a point of order two. Uniformisation comes from the vanishing of
modular forms of negative weight. Source: J. Silverman, The Arithmetic of Elliptic Curves, VI, and
Advanced Topics (1994), I.5; A. Weil, Elliptic Functions according to Eisenstein and Kronecker
(1976); for uniformisation, A. Sutherland, 18.783 Lecture 15 (2023), Cor. 15.12.
-/

@[expose] public section

noncomputable section

/-!
## The sigma function of a lattice and its addition formula
-/

section SigmaFunction

open Complex ComplexConjugate Module Basis PeriodPair Submodule New AddSubgroup Set IsAppellHumbert

variable (L : PeriodPair) {m : ℕ} {χ f g : ℂ → ℂ}

namespace PeriodPair

/-- Two entire functions `f` and `g` that agree off the translate `-t + L.lattice` of the lattice
of `L` agree everywhere. -/
lemma eq_of_eq_off_lattice (t : ℂ) (hf_diff : Differentiable ℂ f)
    (hg_diff : Differentiable ℂ g) (h_eq : ∀ z : ℂ, z + t ∉ L.lattice → f z = g z) :
    ∀ z : ℂ, f z = g z := by
  -- The exceptional set is countable, so its complement is dense; the set where `f = g` is closed.
  have h_dense : Dense (range fun l : L.lattice ↦ (l : ℂ) - t)ᶜ :=
    (countable_range _).dense_compl ℝ
  exact congrFun <| hf_diff.continuous.ext_on h_dense hg_diff.continuous fun z hz ↦
    h_eq z fun h_mem ↦ hz ⟨⟨z + t, h_mem⟩, add_sub_cancel_right z t⟩

/-- The area of the period parallelogram spanned by `ω₁` and `ω₂`. -/
def area : ℝ := |(conj L.ω₁ * L.ω₂).im|

/-- The hermitian form (l, z) ↦ (π/A)·l̄·z on ℂ, A the area of the lattice of L, as a map
real-linear in l and complex-linear in z. -/
def hermitianForm : ThetaTori.LatticeForm L.lattice :=
  (Real.pi / L.area) • (ContinuousLinearMap.mul ℂ ℂ).restrictScalars ℝ ∘L conjCLE

/-- Multiplication by a maps the lattice of L into that of M, and a·ā·area(L) = N·area(M). For a ≠ 0
this says that multiplication by a is an isogeny of degree N from L to M. -/
@[simp] def IsIsogeny (M : PeriodPair) (a : ℂ) (N : ℕ) : Prop :=
  (∀ x ∈ L.lattice, a * x ∈ M.lattice) ∧ a * conj a * L.area = N * M.area

end PeriodPair

namespace New

/-- The fundamental period parallelogram area `L.area` of a lattice is strictly positive. -/
@[simp]
lemma area_pos : 0 < L.area := by
  -- The area is the absolute value of the determinant of the basis `ω₁, ω₂` against `1, I`.
  simpa [area, det, toMatrix, Matrix.det_succ_column_zero] using basisOneI.isUnit_det L.basis

/-- The degree of a lattice endomorphism is the squared absolute value of its multiplier. -/
lemma _root_.PeriodPair.IsIsogeny.mul_conj_eq {L : PeriodPair} {a : ℂ} {N : ℕ}
    (h : L.IsIsogeny L a N) : a * conj a = N :=
  mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (area_pos L).ne') h.2

open scoped Classical in
/-- The multiplier of the sigma function: `1` on twice the lattice, `-1` elsewhere. -/
def sigmaSign (w : ℂ) : ℂ := if w / 2 ∈ L.lattice then 1 else -1

/-- The sigma multiplier sign is an even function: `sigmaSign L (-w) = sigmaSign L w`. -/
lemma sigmaSign_neg (w : ℂ) : sigmaSign L (-w) = sigmaSign L w := by
  classical
  simp [sigmaSign, neg_div]

@[simp] lemma hermitianForm_apply (l z : ℂ) :
    L.hermitianForm l z = Real.pi / L.area * (z * conj l) := by
  simp [hermitianForm, field]

/-- Scalar scaling by 2 on the lattice hermitian form evaluates to twice its value. -/
lemma two_nsmul_hermitianForm_apply (l z : ℂ) :
    (2 • L.hermitianForm) l z = 2 * L.hermitianForm l z := by
  simp [-hermitianForm_apply]

/-- The Riemann form of the hermitian form (π/A)·l̄z of a period lattice of area A takes (u, v)
to Im(ūv)/A. -/
lemma riemannForm_hermitianForm (u v : ℂ) :
    L.hermitianForm.riemannForm u v = (conj u * v).im / L.area := by
  have im_sub : (L.hermitianForm u v - L.hermitianForm v u).im =
      2 * Real.pi * ((conj u * v).im / L.area) := by simp; ring
  simp only [riemannForm, AddMonoidHom.mk'_apply, LinearMap.mk₂_apply, im_sub]
  field

/-- For some `k = ±1` the Riemann form of `L.hermitianForm` takes the value `k` at the two
periods. -/
lemma exists_riemannForm_periods_eq_sign :
    ∃ k ∈ ([1, -1] : List ℤ), L.hermitianForm.riemannForm L.ω₁ L.ω₂ = k := by
  -- The value is `Im (conj ω₁ * ω₂)` divided by its absolute value, the area.
  have abs_im : |(conj L.ω₁ * L.ω₂).im| = L.area := rfl
  simpa [riemannForm_hermitianForm, div_eq_iff (area_pos L).ne'] using eq_or_eq_neg_of_abs_eq abs_im

/-- A half-lattice vector `(m ω₁ + n ω₂)/2` lies in `L.lattice` iff both `m` and `n` are even. -/
lemma half_mem_lattice_iff_even (m n : ℤ) :
    (m * L.ω₁ + n * L.ω₂) / 2 ∈ L.lattice ↔ Even m ∧ Even n := by
  simp [even_iff_two_dvd]

variable {L}

open scoped Classical in
/-- The form H(l, z) = (π/A)·l̄·z and the multiplier `New.sigmaSign` are Appell–Humbert data
for the lattice. -/
instance isAppellHumbert_hermitianForm : IsAppellHumbert L.hermitianForm (sigmaSign L) where
  re_symm u v := by simp [field]
  norm_eq_one l _ := by simp [sigmaSign, apply_ite]
  semicharacter l hl m hm := by
    -- Write `l` and `m` in the basis `ω₁, ω₂`; the Riemann form is their determinant times
    -- `k = ±1`, so both sides depend only on the parities of the coordinates.
    obtain ⟨a, b, rfl⟩ := mem_lattice.1 hl
    obtain ⟨c, d, rfl⟩ := mem_lattice.1 hm
    obtain ⟨k, hk, h_riem⟩ := exists_riemannForm_periods_eq_sign L
    have h_det : L.hermitianForm.riemannForm (c * L.ω₁ + d * L.ω₂) (a * L.ω₁ + b * L.ω₂) =
        ((c * b - d * a) * k : ℤ) := by
      rw [Int.cast_mul, ← h_riem]
      simp [riemannForm_hermitianForm]
      ring
    have h_sum : (a * L.ω₁ + b * L.ω₂ + (c * L.ω₁ + d * L.ω₂)) / 2 ∈ L.lattice ↔
        Even (a + c) ∧ Even (b + d) := by
      rw [← half_mem_lattice_iff_even]
      push_cast
      ring_nf
    have h_parity : ((if Even (a + c) ∧ Even (b + d) then 1 else -1) : ℂ) =
        (if Even a ∧ Even b then 1 else -1) * (if Even c ∧ Even d then 1 else -1) *
          (if Even ((c * b - d * a) * k) then 1 else -1) := by
      grind [Int.even_add, Int.even_sub]
    rw [h_det, ofReal_intCast, mul_comm (_ * I), exp_intCast_mul, exp_pi_mul_I]
    simpa only [sigmaSign, h_sum, half_mem_lattice_iff_even, neg_one_zpow_eq_ite] using h_parity

/-- If multiplication by the complex number a maps the lattice of L into the lattice of M, then
a·ā·area(L) = N·area(M) for some natural number N. -/
lemma exists_isIsogeny_of_mul_mem_lattice {M : PeriodPair} {a : ℂ}
    (ha : ∀ x ∈ L.lattice, a * x ∈ M.lattice) : ∃ N : ℕ, L.IsIsogeny M a N := by
  -- The Riemann form of `M` at `a ω₁, a ω₂` is an integer `n` with `|n| = |a|² area L / area M`.
  obtain ⟨n, hn⟩ : ∃ n : ℤ, M.hermitianForm.riemannForm (a * L.ω₁) (a * L.ω₂) = n :=
    isAppellHumbert_hermitianForm.le_dualLattice (ha _ L.ω₁_mem_lattice) _ (ha _ L.ω₂_mem_lattice)
  have form_eq : (n : ℝ) = ‖a‖ ^ 2 * (conj L.ω₁ * L.ω₂).im / M.area := by
    rw [← hn, riemannForm_hermitianForm, map_mul, mul_mul_mul_comm, conj_mul', ← ofReal_pow,
      im_ofReal_mul]
  have area_eq : ‖a‖ ^ 2 * L.area = (n.natAbs : ℝ) * M.area :=
    calc ‖a‖ ^ 2 * L.area = |‖a‖ ^ 2 * (conj L.ω₁ * L.ω₂).im| := by simp [area, abs_mul]
      _ = |(n : ℝ) * M.area| := by rw [form_eq, div_mul_cancel₀ _ (area_pos M).ne']
      _ = (n.natAbs : ℝ) * M.area := by simp [abs_mul, abs_of_pos (area_pos M)]
  exact ⟨n.natAbs, ha, by rw [mul_conj']; exact_mod_cast area_eq⟩

/-- The Riemann form `E` of `L.hermitianForm` is positive: `E(u, iu) > 0` for every `u ≠ 0`. -/
instance : IsPosRiemann L.hermitianForm := ⟨by simp [← normSq_apply, riemannForm_hermitianForm]⟩

/-- Expansion of `w` in the periods through the Riemann form `E` of `L.hermitianForm`:
`E(ω₁, ω₂) w = E(w, ω₂) ω₁ - E(w, ω₁) ω₂`. -/
lemma riemannForm_periods_mul_eq_sub (L : PeriodPair) (w : ℂ) :
    (L.hermitianForm.riemannForm L.ω₁ L.ω₂ : ℂ) * w =
      L.hermitianForm.riemannForm w L.ω₂ * L.ω₁ - L.hermitianForm.riemannForm w L.ω₁ * L.ω₂ := by
  apply Complex.ext <;> simp [riemannForm_hermitianForm] <;> ring

/-- The Riemann form normalized by the area makes a period lattice its own dual. -/
lemma dualLattice_hermitianForm_eq (L : PeriodPair) :
    L.hermitianForm.dualLattice = L.lattice := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha⟩ : ∃ a : ℤ, L.hermitianForm.riemannForm x L.ω₁ = a := hx _ L.ω₁_mem_lattice
    obtain ⟨b, hb⟩ : ∃ b : ℤ, L.hermitianForm.riemannForm x L.ω₂ = b := hx _ L.ω₂_mem_lattice
    obtain ⟨k, hk, h_riem⟩ := exists_riemannForm_periods_eq_sign L
    -- If E(x,ω₁) = a, E(x,ω₂) = b and E(ω₁,ω₂) = k = ±1, then x = k b ω₁ - k a ω₂.
    have h_expand : (k : ℂ) * x = b * L.ω₁ - a * L.ω₂ := by
      have h_periods : (k : ℂ) * x = L.hermitianForm.riemannForm x L.ω₂ * L.ω₁ -
          L.hermitianForm.riemannForm x L.ω₁ * L.ω₂ := by
        simpa [h_riem] using riemannForm_periods_mul_eq_sub L x
      rw [ha, hb] at h_periods
      exact_mod_cast h_periods
    have hk_sq : (k : ℂ) * k = 1 := by fin_cases hk <;> simp
    refine mem_lattice.2 ⟨k * b, -k * a, ?_⟩
    push_cast
    linear_combination x * hk_sq - (k : ℂ) * h_expand
  · exact isAppellHumbert_hermitianForm.le_dualLattice

/-- Conjugating the multiplier of a lattice endomorphism preserves its degree. -/
lemma _root_.PeriodPair.IsIsogeny.conj_self {L : PeriodPair} {a : ℂ} {N : ℕ}
    (h : L.IsIsogeny L a N) : L.IsIsogeny L (conj a) N := by
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · rw [← dualLattice_hermitianForm_eq L]
    intro v hv
    have h_pair := isAppellHumbert_hermitianForm.le_dualLattice hu (a * v) (h.1 v hv)
    simpa only [riemannForm_hermitianForm, map_mul, conj_conj, mul_left_comm, mul_assoc] using
      h_pair
  · simpa only [conj_conj, mul_comm (conj a) a] using h.2

/-- Let `Λ` be the lattice of the period pair `L`, with covolume `A`, and let `H = L.hermitianForm`
be the hermitian form `(l, z) ↦ (π / A) · l̄ · z`. For `m ≠ 0`, `Λ` is `m` times the dual lattice of
`m H`, that is, of the points `v` at which the Riemann form of `m H` is integral against every
`l ∈ Λ`. Both sides are read as subgroups of that dual lattice. -/
lemma addSubgroupOf_dualLattice_nsmul_eq_range (L : PeriodPair) (m : ℕ) [NeZero m] :
    L.lattice.toAddSubgroup.addSubgroupOf (m • L.hermitianForm).dualLattice.toAddSubgroup =
      (nsmulAddMonoidHom m :
        (m • L.hermitianForm).dualLattice →+ (m • L.hermitianForm).dualLattice).range := by
  apply le_antisymm
  · rintro ⟨a, _⟩ (ha : a ∈ L.lattice)
    have h_mul : m • (a / m) = a := by simp [mul_div_cancel₀, NeZero.ne]
    -- The Riemann form of `H` is integral on the lattice, as `H` is part of Appell–Humbert data.
    have h_integral : a ∈ L.hermitianForm.dualLattice :=
      isAppellHumbert_hermitianForm.le_dualLattice ha
    exact ⟨⟨a / m, ThetaTori.mem_dualLattice_nsmul.2 (by rwa [h_mul])⟩, Subtype.ext h_mul⟩
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    change m • x ∈ L.lattice
    simpa only [dualLattice_hermitianForm_eq] using (ThetaTori.mem_dualLattice_nsmul.1 hx)

/-- For Appell–Humbert data `(H, χ)` with `H = L.hermitianForm` and `m ≠ 0`, the theta functions
for `(m H, χ ^ m)` form a space of dimension `m`.

This is Frobenius's dimension formula for theta functions, in one variable. -/
lemma IsAppellHumbert.finrank_thetaSpace_nsmul [h : IsAppellHumbert L.hermitianForm χ] [NeZero m] :
    finrank ℂ ((m • L.hermitianForm).thetaSpace (χ ^ m)) = m := by
  -- The square of the dimension is the index of `Λ` in the dual lattice `Λ'` for `m H`
  -- (`finrank_thetaSpace_sq`), and `Λ = m Λ'`; so the index is `m ^ 2`.
  let Λ' : Submodule ℤ ℂ := (m • L.hermitianForm).dualLattice
  have sq_eq : finrank ℂ ((m • L.hermitianForm).thetaSpace (χ ^ m)) ^ 2 = m ^ finrank ℤ Λ' :=
    calc _ = (L.lattice.toAddSubgroup.addSubgroupOf Λ'.toAddSubgroup).index :=
          (h.nsmul m).finrank_thetaSpace_sq
      _ = (nsmulAddMonoidHom m : Λ' →+ Λ').range.index :=
          congrArg index (addSubgroupOf_dualLattice_nsmul_eq_range L m)
      _ = m ^ finrank ℤ Λ' := index_range_nsmul Λ' m
  simpa [Λ', ZLattice.rank ℝ] using sq_eq

/-- The quadratic coefficient `c` relating `L.σ z = exp (c z² / 2) * L.weierstrassSigma z` to the
Weierstrass sigma function so that its quasi-periods match `L.hermitianForm`. -/
def _root_.PeriodPair.sigmaQuadCoeff (L : PeriodPair) : ℂ :=
  (Real.pi / L.area * conj L.ω₁ - L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩) / L.ω₁

/-- Adjusting the quasi-periods of the Weierstrass zeta function by `L.sigmaQuadCoeff` yields the
antilinear coefficient `(π / A) l̄` of `L.hermitianForm`. -/
private lemma quasiPeriod_add_sigmaQuadCoeff_mul (l : L.lattice) :
    L.quasiPeriod l + L.sigmaQuadCoeff * l = Real.pi / L.area * conj (l : ℂ) := by
  have hω₁ : L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ + L.sigmaQuadCoeff * L.ω₁ =
      Real.pi / L.area * conj L.ω₁ := by
    rw [sigmaQuadCoeff, div_mul_cancel₀ _ L.ω₁_ne_zero]
    ring
  -- Combine Legendre's relation with `conj ω₁ * ω₂ - ω₁ * conj ω₂ = 2 i Im(conj ω₁ * ω₂)`.
  have h_leg : L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ * L.ω₂ -
      L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ * L.ω₁ =
      Real.pi / L.area * (conj L.ω₁ * L.ω₂ - L.ω₁ * conj L.ω₂) := by
    have h_div_im : (L.ω₂ / L.ω₁).im = (conj L.ω₁ * L.ω₂).im / normSq L.ω₁ := by
      simp [div_im, mul_im]
      ring
    have h_sub_conj : conj L.ω₁ * L.ω₂ - L.ω₁ * conj L.ω₂ =
        2 * (conj L.ω₁ * L.ω₂).im * I := by
      simpa using Complex.sub_conj (conj L.ω₁ * L.ω₂)
    have h_im_ne : (conj L.ω₁ * L.ω₂).im ≠ 0 := by
      intro h0
      have := area_pos L
      simp [area, h0] at this
    have h_im_ne' : ((conj L.ω₁ * L.ω₂).im : ℂ) ≠ 0 := ofReal_ne_zero.mpr h_im_ne
    rcases lt_or_gt_of_ne h_im_ne with h_neg | h_pos
    · have h_area : L.area = -(conj L.ω₁ * L.ω₂).im := abs_of_neg h_neg
      have h_div_neg : (L.ω₂ / L.ω₁).im < 0 :=
        h_div_im ▸ div_neg_of_neg_of_pos h_neg (normSq_pos.mpr L.ω₁_ne_zero)
      rw [L.quasiPeriod_legendre_of_im_neg h_div_neg, h_sub_conj, h_area]
      push_cast
      field_simp [h_im_ne']
    · have h_area : L.area = (conj L.ω₁ * L.ω₂).im := abs_of_pos h_pos
      have h_div_pos : 0 < (L.ω₂ / L.ω₁).im :=
        h_div_im ▸ div_pos h_pos (normSq_pos.mpr L.ω₁_ne_zero)
      rw [L.quasiPeriod_legendre h_div_pos, h_sub_conj, h_area]
      field_simp [h_im_ne']
  have hω₂ : L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ + L.sigmaQuadCoeff * L.ω₂ =
      Real.pi / L.area * conj L.ω₂ := by
    apply mul_right_cancel₀ L.ω₁_ne_zero
    linear_combination -h_leg + L.ω₂ * hω₁
  obtain ⟨m, n, hl⟩ := mem_lattice.1 l.property
  rw [L.quasiPeriod_eq_intCast_mul_add l hl, ← hl]
  simp only [map_add, map_mul, map_intCast]
  linear_combination (m : ℂ) * hω₁ + (n : ℂ) * hω₂

/-- The sigma function of `L`: an odd theta function for `L.hermitianForm` and the multiplier
`sigmaSign L`, with derivative `1` at `0`, obtained from the Weierstrass sigma function by a
quadratic exponential factor. -/
def _root_.PeriodPair.σ (L : PeriodPair) (z : ℂ) : ℂ :=
  exp (L.sigmaQuadCoeff * z ^ 2 / 2) * L.weierstrassSigma z

@[fun_prop]
lemma differentiable_sigma : Differentiable ℂ L.σ := by
  unfold PeriodPair.σ
  fun_prop

lemma sigma_mem_thetaSpace : L.σ ∈ L.hermitianForm.thetaSpace (sigmaSign L) := by
  classical
  refine ⟨differentiable_sigma, fun l hl z ↦ ?_⟩
  set l' : L.lattice := ⟨l, hl⟩
  have h_exp : exp (L.sigmaQuadCoeff * (z + l) ^ 2 / 2) *
      exp (L.quasiPeriod l' * (z + l / 2)) =
      exp (L.hermitianForm l z + L.hermitianForm l l / 2) *
      exp (L.sigmaQuadCoeff * z ^ 2 / 2) := by
    rw [← exp_add, ← exp_add]
    congr 1
    simp only [hermitianForm_apply]
    linear_combination (z + l / 2) * quasiPeriod_add_sigmaQuadCoeff_mul l'
  by_cases h2 : l / 2 ∈ L.lattice
  · have hW : L.weierstrassSigma (z + l) =
        exp (L.quasiPeriod l' * (z + l / 2)) * L.weierstrassSigma z :=
      L.weierstrassSigma_add_coe_of_div_two_mem z (l := l') h2
    simp only [PeriodPair.σ, sigmaSign, h2, ↓reduceIte, hW]
    linear_combination L.weierstrassSigma z * h_exp
  · have hW : L.weierstrassSigma (z + l) =
        -exp (L.quasiPeriod l' * (z + l / 2)) * L.weierstrassSigma z :=
      L.weierstrassSigma_add_coe_of_div_two_notMem z (l := l') h2
    simp only [PeriodPair.σ, sigmaSign, h2, ↓reduceIte, hW]
    linear_combination -L.weierstrassSigma z * h_exp

/-- The functional equation of the sigma function: for a lattice point `l` and
`H = L.hermitianForm`, `σ (z + l) = sigmaSign L l * exp (H l z + H l l / 2) * σ z`. -/
lemma sigma_add_of_mem_lattice {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    L.σ (z + l) = sigmaSign L l * exp (L.hermitianForm l z + L.hermitianForm l l / 2) * L.σ z :=
  sigma_mem_thetaSpace.2 l hl z

@[simp]
lemma sigma_neg (z : ℂ) : L.σ (-z) = -L.σ z := by
  simp [PeriodPair.σ]

@[simp] lemma sigma_apply_zero : L.σ 0 = 0 := by
  simp [PeriodPair.σ]

@[simp] lemma deriv_sigma_zero : deriv L.σ 0 = 1 := by
  have h_exp : HasDerivAt (fun z : ℂ ↦ exp (L.sigmaQuadCoeff * z ^ 2 / 2)) 0 0 := by
    simpa using ((((hasDerivAt_id (0 : ℂ)).pow 2).const_mul L.sigmaQuadCoeff).div_const 2).cexp
  simpa [PeriodPair.σ.eq_unfold] using (h_exp.fun_mul L.hasDerivAt_weierstrassSigma_zero).deriv

lemma _root_.PeriodPair.sigma_ne_zero : L.σ ≠ 0 :=
  fun h_zero ↦ by simpa [h_zero] using deriv_sigma_zero (L := L)

/-- The sigma function `L.σ` of `L` vanishes at `z` if and only if `z` lies in the period lattice of
`L`. -/
@[simp] lemma sigma_eq_zero_iff {z : ℂ} : L.σ z = 0 ↔ z ∈ L.lattice := by
  simp [PeriodPair.σ, exp_ne_zero, L.weierstrassSigma_eq_zero_iff]

/-- At every point `z` of the period lattice of `L`, the derivative of the sigma function `L.σ` is
non-zero, so the zeros of `L.σ` are simple. -/
lemma deriv_sigma_ne_zero {z : ℂ} (hz : z ∈ L.lattice) : deriv L.σ z ≠ 0 := by
  have h_lhs : HasDerivAt (fun w : ℂ ↦ L.σ (w + z)) (deriv L.σ z) 0 := by
    simpa [zero_add] using (differentiable_sigma (L := L) (0 + z)).hasDerivAt.comp_add_const 0 z
  have h_exp : DifferentiableAt ℂ
      (fun w : ℂ ↦ sigmaSign L z * exp (L.hermitianForm z w + L.hermitianForm z z / 2)) 0 := by
    fun_prop
  have h_rhs : HasDerivAt
      (fun w : ℂ ↦ sigmaSign L z * exp (L.hermitianForm z w + L.hermitianForm z z / 2) * L.σ w)
      (sigmaSign L z * exp (L.hermitianForm z z / 2)) 0 := by
    simpa [deriv_sigma_zero] using
      h_exp.hasDerivAt.fun_mul (differentiable_sigma (L := L) 0).hasDerivAt
  have h_eq : deriv L.σ z = sigmaSign L z * exp (L.hermitianForm z z / 2) :=
    h_lhs.unique (h_rhs.congr_of_eventuallyEq (.of_forall (sigma_add_of_mem_lattice hz)))
  rw [h_eq]
  classical
  refine mul_ne_zero ?_ (exp_ne_zero _)
  rw [sigmaSign]
  split_ifs <;> norm_num

/-- The addition formula of the sigma function: for `u` and `v` off the lattice,
`σ (u + v) σ (u - v) = (℘ v - ℘ u) σ(u)² σ(v)²`. -/
lemma sigma_add_mul_sigma_sub {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) :
    L.σ (u + v) * L.σ (u - v) = (℘[L] v - ℘[L] u) * (L.σ u ^ 2 * L.σ v ^ 2) := by
  classical
  have hσv : L.σ v ≠ 0 := mt sigma_eq_zero_iff.1 hv
  have hσu : L.σ u ≠ 0 := mt sigma_eq_zero_iff.1 hu
  -- The even analytic function `g z = σ(z + v) σ(z - v) / ((σ z / z)² σ(v)²) + 1` vanishes to
  -- order at least two at `0`, so `g z / z²` extends analytically across `0`.
  let q : ℂ → ℂ := dslope L.σ 0
  have hq_an : AnalyticAt ℂ q 0 :=
    let ⟨_, hp⟩ := (differentiable_sigma (L := L)).analyticAt 0
    hp.dslope_fslope.analyticAt
  have hq0 : q 0 = 1 := by simp [q]
  have hq_even (z : ℂ) : q (-z) = q z := by
    by_cases hz : z = 0
    · simp [hz]
    · simp [q, dslope_of_ne _ hz, dslope_of_ne _ (neg_ne_zero.mpr hz), slope_def_field]
  let g : ℂ → ℂ := fun z ↦ L.σ (z + v) * L.σ (z - v) / (q z ^ 2 * L.σ v ^ 2) + 1
  have hg_an : AnalyticAt ℂ g 0 := by
    have hnum : AnalyticAt ℂ (fun z ↦ L.σ (z + v) * L.σ (z - v)) 0 :=
      (by fun_prop : Differentiable ℂ fun z ↦ L.σ (z + v) * L.σ (z - v)).analyticAt 0
    have hden : AnalyticAt ℂ (fun z ↦ q z ^ 2 * L.σ v ^ 2) 0 :=
      (hq_an.pow 2).fun_mul analyticAt_const
    exact (hnum.fun_div hden (by simp [hq0, hσv])).fun_add analyticAt_const
  have hg0 : g 0 = 0 := by
    simp [g, hq0, sq, neg_div, div_self (mul_ne_zero hσv hσv)]
  have hg_even (z : ℂ) : g (-z) = g z := by
    have h1 : -z + v = -(z - v) := by ring
    have h2 : -z - v = -(z + v) := by ring
    simp only [g, h1, h2, sigma_neg, hq_even]
    ring
  have hdg0 : deriv g 0 = 0 := by
    have h1 : deriv (fun z ↦ g (-z)) 0 = -deriv g 0 := by
      simpa using deriv_comp_neg g (0 : ℂ)
    rw [show (fun z ↦ g (-z)) = g from funext hg_even] at h1
    linear_combination h1 / 2
  have hddg_an : AnalyticAt ℂ (dslope (dslope g 0) 0) 0 := by
    obtain ⟨_, hp⟩ := hg_an
    obtain ⟨_, hp'⟩ := hp.dslope_fslope.analyticAt
    exact hp'.dslope_fslope.analyticAt
  -- Define the lattice-periodic entire function `F z = σ(z + v) σ(z - v) / (σ(z)² σ(v)²) + ℘ z`.
  let c₀ : ℂ := dslope (dslope g 0) 0 0 + L.weierstrassPExcept 0 0
  let F : ℂ → ℂ := fun z ↦
    if z ∈ L.lattice then c₀ else L.σ (z + v) * L.σ (z - v) / (L.σ z ^ 2 * L.σ v ^ 2) + ℘[L] z
  have hper : ∀ w ∈ L.lattice, Function.Periodic F w := by
    intro w hw z
    by_cases hz : z ∈ L.lattice
    · simp [F, hz, add_mem hz hw]
    · have hzw : z + w ∉ L.lattice := by rwa [add_mem_cancel_right hw]
      have hσz : L.σ z ≠ 0 := mt sigma_eq_zero_iff.1 hz
      have h_exp : exp (L.hermitianForm w (z + v) + L.hermitianForm w w / 2) *
          exp (L.hermitianForm w (z - v) + L.hermitianForm w w / 2) =
          exp (L.hermitianForm w z + L.hermitianForm w w / 2) ^ 2 := by
        rw [← exp_add, ← exp_natCast_mul]
        congr 1
        simp only [map_add, map_sub]
        ring
      have h_sign : sigmaSign L w ≠ 0 := by
        rw [sigmaSign]
        split_ifs <;> norm_num
      simp only [F, hz, hzw, ↓reduceIte, L.weierstrassP_add_coe z ⟨w, hw⟩,
        add_right_comm z w v, add_sub_right_comm z w v, sigma_add_of_mem_lattice hw]
      congr 1
      rw [div_eq_div_iff
        (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero h_sign (exp_ne_zero _)) hσz))
          (pow_ne_zero 2 hσv))
        (mul_ne_zero (pow_ne_zero 2 hσz) (pow_ne_zero 2 hσv))]
      linear_combination
        L.σ (z + v) * L.σ (z - v) * L.σ z ^ 2 * L.σ v ^ 2 * sigmaSign L w ^ 2 * h_exp
  have hF0 : DifferentiableAt ℂ F 0 := by
    have h_loc : AnalyticAt ℂ (fun z ↦ dslope (dslope g 0) 0 z + L.weierstrassPExcept 0 z) 0 :=
      hddg_an.add (L.analyticAt_weierstrassPExcept 0)
    refine h_loc.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    obtain rfl | hz0 := eq_or_ne z 0
    · simp [F, c₀]
    · have hzl : z ∉ L.lattice := fun h ↦ hz ⟨h, hz0⟩
      have hqz : q z = L.σ z / z := by simp [q, dslope_of_ne _ hz0, slope_def_field]
      have hddgz : dslope (dslope g 0) 0 z =
          L.σ (z + v) * L.σ (z - v) / (L.σ z ^ 2 * L.σ v ^ 2) + 1 / z ^ 2 := by
        simp only [dslope_of_ne _ hz0, slope_def_field, sub_zero, dslope_same, hdg0, hg0]
        simp only [g, hqz]
        field_simp [hz0, hσv, mt sigma_eq_zero_iff.1 hzl]
      have hP : ℘[L] z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
        simpa using (L.weierstrassPExcept_add ⟨0, zero_mem _⟩ z).symm
      simp only [F, hzl, ↓reduceIte, hddgz, hP]
      ring
  have hF_off : ∀ z ∉ L.lattice, DifferentiableAt ℂ F z := fun z hz ↦ by
    have h_an : DifferentiableAt ℂ
        (fun w ↦ L.σ (w + v) * L.σ (w - v) / (L.σ w ^ 2 * L.σ v ^ 2) + ℘[L] w) z := by
      have h1 : DifferentiableAt ℂ ℘[L] z := (L.analyticOnNhd_weierstrassP z hz).differentiableAt
      have hden : L.σ z ^ 2 * L.σ v ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (mt sigma_eq_zero_iff.1 hz)) (pow_ne_zero 2 hσv)
      fun_prop (disch := assumption)
    refine h_an.congr_of_eventuallyEq ?_
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    simp [F, show w ∉ L.lattice from hw]
  have hF_diff : Differentiable ℂ F := L.differentiable_of_periodic hper hF0 hF_off
  -- By Liouville's theorem `F` is constant, so `F u = F v = ℘ v`.
  have h_const : F u = F v := hF_diff.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice F hF_diff.continuous
      fun z w hw ↦ hper w hw z).isBounded u v
  simp only [F, hu, hv, ↓reduceIte, sub_self, sigma_apply_zero, mul_zero, zero_div,
    zero_add] at h_const
  have h_den : L.σ u ^ 2 * L.σ v ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hσu) (pow_ne_zero 2 hσv)
  have h_div : L.σ (u + v) * L.σ (u - v) / (L.σ u ^ 2 * L.σ v ^ 2) = ℘[L] v - ℘[L] u :=
    eq_sub_of_add_eq h_const
  exact (div_eq_iff h_den).1 h_div

end New

end SigmaFunction

/-!
## Points of the Weierstrass cubic and derivatives of ℘

* `PeriodPair.exists_weierstrassP_eq_of_cubic`: every point of `y² = 4x³ - g₂x - g₃` is
  `(℘ z, ℘' z)`.
* `New.sigma_two_mul`: `σ(2z) = -℘'(z) σ(z)⁴`, so off the lattice `℘'(z) = 0` exactly when `2z`
  lies in it (Tau Ceti's `PeriodPair.derivWeierstrassP_eq_zero_iff`).
-/

section WeierstrassP

open PeriodPair Set Submodule New IsAppellHumbert

/-- Every complex solution (x, y) of y² = 4x³ − g₂x − g₃ is (℘(z), ℘′(z)) for some z outside the
lattice of L. -/
lemma PeriodPair.exists_weierstrassP_eq_of_cubic (L : PeriodPair) (x y : ℂ)
    (h_cubic : y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃) :
    ∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = x ∧ ℘'[L] z = y := by
  obtain ⟨z, hz, h_wp⟩ := L.exists_weierstrassP_eq x
  have h_sq : ℘'[L] z ^ 2 = y ^ 2 := by rw [L.derivWeierstrassP_sq z hz, h_wp, h_cubic]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h_sq with h_pos | h_neg
  · exact ⟨z, hz, h_wp, h_pos⟩
  · exact ⟨-z, by simpa, by simpa, by simp [h_neg]⟩

@[fun_prop]
lemma New.analyticAt_weierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ ℘[L] z :=
  L.analyticOnNhd_weierstrassP z hz

@[fun_prop]
lemma New.analyticAt_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ ℘'[L] z :=
  L.analyticOnNhd_derivWeierstrassP z hz

/-- Duplication formula for the sigma function σ of L: for z outside the lattice,
σ(2z) = −℘′(z)·σ(z)⁴. -/
lemma New.sigma_two_mul (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    L.σ (2 * z) = -℘'[L] z * L.σ z ^ 4 := by
  -- Differentiate `σ (z + v) σ (z - v) = (℘ v - ℘ z) (σ z)² (σ v)²` in `v`, at `v = z`. As
  -- `σ 0 = 0`, `σ' 0 = 1` and `℘ v - ℘ z` vanishes there, one term is left on each side.
  have h_deriv : deriv (fun v : ℂ ↦ L.σ (z + v) * L.σ (z - v)) z =
      deriv (fun v : ℂ ↦ (℘[L] v - ℘[L] z) * (L.σ z ^ 2 * L.σ v ^ 2)) z :=
    EqOn.deriv (fun v hv ↦ sigma_add_mul_sigma_sub hz hv) L.isClosed_lattice.isOpen_compl hz
  have key : -L.σ (z + z) = ℘'[L] z * (L.σ z ^ 2 * L.σ z ^ 2) := by
    simpa (disch := fun_prop) [deriv_comp_const_sub] using h_deriv
  rw [two_mul]
  linear_combination -key

/-! The zeros of the Weierstrass derivative are the points whose double lies in the lattice,
by `PeriodPair.derivWeierstrassP_eq_zero_iff`. -/

end WeierstrassP

/-!
## Lattices with complex multiplication and their coordinates

* `New.CMLattice.translatedX`, `New.CMLattice.translatedY`: the coordinates
  `x = ℘(z + t) - ℘(t)` and `y = (℘'(z + t) - a₁ x) / 2`.
-/

section CMLatticeDefs

open Complex PeriodPair ComplexConjugate NumberField

namespace New

/-! ### Taylor series -/

/-- The Taylor series of f at 0 with the ring homomorphism ι : ℂ → K applied to its
coefficients. -/
abbrev taylorVia {K : Type*} [Semiring K] (ι : ℂ →+* K) (f : ℂ → ℂ) : PowerSeries K :=
  (taylorAtZero f).map ι

/-! ### Lattices with complex multiplication -/

/-- A lattice `Λ` with a point `t` of order two modulo `Λ`, scaled so that `℘''(t) = 2`, and a
square root `a₁` of `12 ℘(t)`. If `d ≠ 0`, then moreover `Λ` is stable under the ring of integers of
`ℚ(√-d)`, and neither `ω t` nor `ω̄ t` lies in `Λ`, where `ω = (1 + √-d) / 2`. For `d = 0` these two
conditions are void. -/
structure CMLattice (d : ℕ) extends periodPair : PeriodPair where
  /-- The point `t`, of order two modulo the lattice. -/
  t : ℂ
  /-- A square root of `12 ℘(t)`. -/
  a₁ : ℂ
  /-- The scaling of the lattice: `g₂ = 12 ℘(t)² - 4`, which says `℘''(t) = 2` because
  `℘'' = 6 ℘² - g₂ / 2` off the lattice. -/
  g₂_eq : periodPair.g₂ = 12 * ℘[periodPair] t ^ 2 - 4
  /-- If `d ≠ 0`, the lattice is stable under the ring of integers of `ℚ(√-d)`. -/
  mul_mem_of_quadInt [NeZero d] {a : ℂ} :
      a ∈ quadInt d → ∀ ⦃x : ℂ⦄, x ∈ periodPair.lattice → a * x ∈ periodPair.lattice
  /-- `2 t` lies in the lattice. -/
  two_t_mem : t + t ∈ periodPair.lattice
  /-- `t` does not lie in the lattice. -/
  t_notMem : t ∉ periodPair.lattice
  /-- If `d ≠ 0`, neither `ω t` nor `ω̄ t` lies in the lattice, where `ω = (1 + √-d) / 2`. -/
  quadGen_mul_t_notMem [NeZero d] :
      quadGen d * t ∉ periodPair.lattice ∧ conj (quadGen d) * t ∉ periodPair.lattice
  /-- `a₁² = 12 ℘(t)`. -/
  a₁_sq : a₁ ^ 2 = 12 * ℘[periodPair] t

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) (m : ℕ)

/-! ### Sections and the functions θ, x, y -/

/-- The period lattice Λ ⊂ ℂ of `C`. -/
abbrev Λ : Submodule ℤ ℂ := C.lattice

/-- The twisted translation T of degree m by the point y, for the form mH with
H = `C.hermitianForm`: (T f)(z) = exp(−mπ(zȳ + |y|²/2)/A)·f(z + y), A the area of Λ. -/
abbrev twistedTranslate (y : ℂ) (f : ℂ → ℂ) : ℂ → ℂ := (m • C.hermitianForm).thetaShift y f

/-- The multiplier χ : l ↦ ±exp(2πi E(l,t)), with sign + exactly when l/2 ∈ Λ, and E the Riemann
form of H = `C.hermitianForm`. -/
def multiplier (l : ℂ) : ℂ := sigmaSign C.periodPair l * C.hermitianForm.riemannPhase l C.t

/-- The sections of degree m: theta functions for the lattice Λ with hermitian form mH and
multiplier χ^m. -/
abbrev sections : Submodule ℂ (ℂ → ℂ) := (m • C.hermitianForm).thetaSpace (C.multiplier ^ m)

/-- The function z ↦ (T_tσ)(z)/(T_tσ)(0): the twisted translate of the sigma function by the
2-torsion point t, normalised to 1 at 0. -/
def θ (z : ℂ) : ℂ := C.twistedTranslate 1 C.t C.σ z / C.twistedTranslate 1 C.t C.σ 0

/-- The function x(z) = ℘(z + t) − ℘(t) for the lattice Λ and its 2-torsion point t. -/
def translatedX (z : ℂ) : ℂ := ℘[C.periodPair] (z + C.t) - ℘[C.periodPair] C.t

/-- The function y(z) = ½(℘′(z + t) − a₁x(z)), where x(z) = ℘(z + t) − ℘(t). -/
def translatedY (z : ℂ) : ℂ := (℘'[C.periodPair] (z + C.t) - C.a₁ * C.translatedX z) / 2

/-- The entire function G = σ·(σ′θ − σ·(θ′ + ½a₁θ)), written as a pointwise product of functions. It
equals yθ³ off t + Λ, with y = `C.translatedY`. -/
def translatedYThetaCube : ℂ → ℂ := C.σ * (deriv C.σ * C.θ - C.σ * (deriv C.θ + (C.a₁ / 2) • C.θ))

/-- The Weierstrass derivative vanishes at the distinguished point of order two. -/
lemma derivWeierstrassP_t_eq_zero : ℘'[C.periodPair] C.t = 0 :=
  (C.periodPair.derivWeierstrassP_eq_zero_iff C.t).2 (by simpa [two_mul] using C.two_t_mem)

/-- The function `y = C.translatedY`, given by `y(z) = ½(℘′(z + t) − a₁(℘(z + t) − ℘(t)))`, vanishes
at `0`, since `℘'` vanishes at the point `t` of order two. -/
@[simp]
lemma translatedY_zero : C.translatedY 0 = 0 := by
  simp [translatedY, translatedX, C.derivWeierstrassP_t_eq_zero]

end CMLattice

end New

end CMLatticeDefs

/-!
## The invariants g₂, g₃, Δ and lattices with given invariants

* `New.weierstrass_disc_ne_zero`: g₂³ − 27 g₃² ≠ 0, because Δ has no zero.
-/

section LatticeInvariants

open UpperHalfPlane ModularForm PeriodPair Real Complex

namespace New

/-- The area of the period parallelogram is |ω₂|²·|Im(ω₁/ω₂)|. -/
lemma area_eq_norm_sq_mul_abs_im (L : PeriodPair) :
    L.area = ‖L.ω₂‖ ^ 2 * |(L.ω₁ * L.ω₂⁻¹).im| := by
  have hω₂ : normSq L.ω₂ ≠ 0 := normSq_eq_zero.not.2 (L.indep.ne_zero 1)
  have h_im : -((starRingEnd ℂ) L.ω₁ * L.ω₂).im = normSq L.ω₂ * (L.ω₁ * L.ω₂⁻¹).im := by
    simp only [mul_im, conj_re, conj_im, inv_re, inv_im]
    field
  rw [area, ← abs_neg, h_im, abs_mul, abs_of_nonneg (normSq_nonneg L.ω₂), normSq_eq_norm_sq]

/-- Every period lattice is a(ℤτ + ℤ) with a ≠ 0 and τ in the upper half plane: e enumerates it by
(m, n) ↦ a(mτ + n). The area of its period parallelogram (`PeriodPair.area`) is then |a|² Im τ. -/
lemma exists_lattice_eq_mul_tau (L : PeriodPair) :
    ∃ (a : ℂ) (τ : ℍ) (e : ℤ × ℤ ≃ L.lattice),
      (∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) ∧
      a ≠ 0 ∧
      L.area = ‖a‖ ^ 2 * τ.im := by
  have hω₂ : L.ω₂ ≠ 0 := L.indep.ne_zero 1
  -- Take `a = ω₂` and `τ = k ω₁ / ω₂`, the sign `k` chosen to make the imaginary part positive.
  obtain ⟨k, hk⟩ : ∃ k : ℤˣ, |(L.ω₁ * L.ω₂⁻¹).im| = ((k : ℤˣ) * L.ω₁ * L.ω₂⁻¹).im := by
    obtain h_pos | h_neg := abs_choice (L.ω₁ * L.ω₂⁻¹).im
    · exact ⟨1, by simpa using h_pos⟩
    · exact ⟨-1, by simpa [add_comm] using h_neg⟩
  let ratio : ℂ := (k : ℤˣ) * L.ω₁ * L.ω₂⁻¹
  have h_area : L.area = ‖L.ω₂‖ ^ 2 * ratio.im := by rw [area_eq_norm_sq_mul_abs_im, hk]
  have h_im : 0 < ratio.im :=
    pos_of_mul_pos_right ((area_pos L).trans_eq h_area) (sq_nonneg ‖L.ω₂‖)
  let e : ℤ × ℤ ≃ L.lattice := (k.mulLeft.prodCongr 1).trans L.latticeEquivProd.symm.toEquiv
  refine ⟨L.ω₂, ⟨ratio, h_im⟩, e, fun p ↦ ?_, hω₂, h_area⟩
  calc (e p : ℂ) = (k : ℤˣ) * p.1 * L.ω₁ + p.2 * L.ω₂ := by simp [e, latticeEquiv_symm_apply]
    _ = L.ω₂ * (p.1 * ratio + p.2) := by simp [ratio, field]

/-- If the lattice of L is a(ℤτ + ℤ), enumerated by e, then g₂³ − 27 g₃² = (2π/a)¹² Δ(τ), where Δ
is the modular discriminant. -/
lemma g₂_pow_three_sub_g₃_sq_eq_discriminant {L : PeriodPair} {a : ℂ} {τ : ℍ}
    {e : ℤ × ℤ ≃ L.lattice} (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = (2 * π / a) ^ 12 * discriminant τ := by
  have ha : a ≠ 0 := by
    rintro rfl
    have h0 : L.ω₁ = 0 := by simpa using h_enum (e.symm ⟨L.ω₁, L.ω₁_mem_lattice⟩)
    exact L.indep.ne_zero 0 h0
  let c : ℂˣ := Units.mk0 a ha
  have hlat : L.lattice = (c • τ.periodPair).lattice := by
    ext z
    constructor
    · intro hz
      obtain ⟨p, hp⟩ := e.surjective ⟨z, hz⟩
      have hzp : z = (c : ℂ) * (p.1 * τ + p.2) := by simpa [c, hp] using h_enum p
      rw [hzp, PeriodPair.mul_mem_lattice_smul_iff]
      exact τ.intCast_mul_add_intCast_mem_lattice_periodPair p.1 p.2
    · intro hz
      rw [PeriodPair.lattice_smul, Submodule.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨m, n, rfl⟩ := mem_lattice.1 hw
      simpa [c, h_enum (m, n)] using (e (m, n)).property
  calc L.g₂ ^ 3 - 27 * L.g₃ ^ 2
    _ = L.weierstrassCurve.Δ := L.weierstrassCurve_Δ.symm
    _ = (a ^ 12)⁻¹ * τ.periodPair.weierstrassCurve.Δ := by
          rw [PeriodPair.weierstrassCurve_eq_smul_of_lattice_eq hlat,
            WeierstrassCurve.variableChange_Δ]
          simp [c]
    _ = (2 * π / a) ^ 12 * discriminant τ := by
          rw [UpperHalfPlane.weierstrassCurve_Δ_periodPair]
          ring

lemma weierstrass_disc_ne_zero (L : PeriodPair) : g₂ L ^ 3 - 27 * g₃ L ^ 2 ≠ 0 :=
  L.weierstrassCurve_Δ ▸ L.weierstrassCurve_Δ_ne_zero

end New

end LatticeInvariants

end
