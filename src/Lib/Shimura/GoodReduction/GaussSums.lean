module

public import Aesop.BuiltinRules
public import Lib.Shimura.ComplexTheta.DimensionFormula
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction.Poincare.Mean

/-!
# Hermitian tori with multiplications, Gauss sums and unfolding of the Poincaré kernel

Let `V / L` be a complex torus with multiplications `F` by a ring `R` with involution and a
polarising hermitian form `B`. The hypothesis `New.ThetaTori.IsHermitianAction` gives the
compatibilities between these data.

## Main definitions and results

* `New.ThetaTori.IsHermitianAction`: `B` is positive hermitian, its Riemann form is integral on `L`,
  `F (star a)` is adjoint to `F a`, and `star β = 1 - β`.
* `New.ThetaTori.IsHermitianAction.isAppellHumbert`: the canonical multiplier
  `New.ThetaTori.IsHermitianAction.multiplier` of `F β` gives Appell–Humbert data.
* `New.ThetaTori.IsHermitianAction.MulKernel`, `New.ThetaTori.IsHermitianAction.card_mulKernel`: the
  kernel `a⁻¹ L / L` of `a ≠ 0` on the torus has order `|det (F a)|²`.
* `New.ThetaTori.IsHermitianAction.normShift_sum_eq_char_smul`: averaging normalised translates over
  this kernel against a character gives an eigenvector.
* `New.ThetaTori.IsHermitianAction.isSelfAdjoint_quotMean_pow`: the mean of `x ↦ K(c̄ x, c x)` times
  `conj (det c̄)` has a real fourth power; unfolding writes the mean as a Gauss sum times a Gaussian
  integral.

Notions from other files:
* `New.RealComplexForm.riemannForm`: The Riemann form of B: the alternating real form
  E(u, v) = Im(B(u,v) − B(v,u))/(2π).
* `New.ThetaTori.normalizedShift`: The twisted translation `New.RealComplexForm.thetaShift`,
  f ↦ (z ↦ exp(−B(x, z) − B(x, x)/2) f(z + x)), divided by the canonical multiplier at x.
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on L one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), E the Riemann form of B.
* `New.ThetaTori.LatticeForm.poincareSeries`:
  K(x, y) = ∑_{l ∈ L} exp(B(x, y − x + l) − B(l,y) − B(l,l)/2)/χ(l), the sum of the terms
  `New.ThetaTori.LatticeForm.poincareTerm`.

## Relation to the literature

Known; see `Lib.Shimura.GoodReduction.MultiplicativeNorm` for sources.
-/

@[expose] public section

noncomputable section

section HermitianAction

open Complex ComplexConjugate QuotientAddGroup LinearMap LinearEquiv NeZero Algebra.IsAlgebraic

namespace New.ThetaTori

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R]
  (L : Submodule ℤ V) (B : LatticeForm L) (F : R →+* V →L[ℂ] V) (β : R)

/-! ### Hermitian data and invertibility of multiplications -/

/-- B : LatticeForm L is a positive definite hermitian form on V, ℂ-valued and ℂ-linear in its
second argument, with Riemann form integral on L, the action F of R on the finite-dimensional
complex space V (`FinComplexSpace V`) preserves L with ā adjoint to a, and β̄ = 1 − β. -/
structure IsHermitianAction where
  /-- Every multiplication `F a` maps the lattice `L` into itself. -/
  map_mem (a : R) : ∀ l ∈ L, F a l ∈ L
  /-- The form `B` is hermitian. -/
  conj_symm (x y : V) : B x y = conj (B y x)
  /-- The form `B` is positive definite. -/
  pos : ∀ x ≠ (0 : V), 0 < (B x x).re
  /-- The adjoint of `F a` for `B` is `F (star a)`. -/
  adjoint (a : R) (x y : V) : B (F a x) y = B x (F (star a) y)
  /-- The Riemann form of `B` takes integer values on `L`. -/
  riemannForm_integral : ∀ l ∈ L, ∀ m ∈ L, ∃ n : ℤ, B.riemannForm l m = n
  /-- The element `β` and its conjugate add up to `1`. -/
  star_eq_one_sub : star β = 1 - β

variable {L B F β} {x y : V} {f : V → ℂ} (h : IsHermitianAction L B F β) (a : R) [NeZero a]

/-- `star a` is nonzero when `a` is. -/
instance : NeZero (star a) := ⟨by simp [NeZero.ne a]⟩

omit [StarRing R] in
/-- The multiplications `F r` and `F s` commute, as `R` is commutative. -/
lemma action_comm (r s : R) (x : V) : F r (F s x) = F s (F r x) := by
  simpa using DFunLike.congr_fun (congrArg F (mul_comm r s)) x

omit [StarRing R] in
/-- A nonzero element of the domain `R`, algebraic over `ℤ`, acts injectively on `V`. -/
lemma action_injective [IsDomain R] [Algebra.IsAlgebraic ℤ R] : (⇑(F a)).Injective := by
  -- `a` divides a nonzero integer `r`, and `F r` is multiplication by `r` on a complex space.
  obtain ⟨b, r, hr, hab⟩ := exists_smul_eq_mul ℤ 1 (NeZero.ne a)
  refine Function.Injective.of_comp (f := F b) ?_
  change Function.Injective ⇑(F b * F a)
  rw [← map_mul, mul_comm b, ← hab, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ]
  exact smul_right_injective V (Int.cast_ne_zero.mpr hr : (r : ℂ) ≠ 0)

omit [StarRing R] in
/-- A nonzero element of the domain `R`, algebraic over `ℤ`, acts invertibly on the
finite-dimensional complex space `V`. -/
@[simp]
lemma action_isInvertible [IsDomain R] [Algebra.IsAlgebraic ℤ R] : (F a).IsInvertible :=
  ⟨(ofInjectiveEndo _ (action_injective a)).toContinuousLinearEquiv, rfl⟩

namespace IsHermitianAction

/-! ### Multiplier, normalised translations and kernels -/

/-- The canonical multiplier x ↦ exp(πi E(βx, x)) of the hermitian data, where E is the Riemann
form of B. The hermitian data only fix `B`, `F` and `β`. -/
@[simp]
abbrev multiplier (_ : IsHermitianAction L B F β) : V → ℂ := canonicalMultiplier B (F β)

/-- Normalised translation by x, acting on functions V → ℂ: the twisted translation
`New.RealComplexForm.thetaShift` for B, divided by exp(πi E(βx, x)), E the Riemann form of B. The
hermitian data only fix `B`, `F` and `β`. -/
@[simp]
abbrev normShift (_ : IsHermitianAction L B F β) : V → (V → ℂ) →ₗ[ℂ] V → ℂ :=
  normalizedShift B (F β)

variable (L F) in
/-- The lattice a⁻¹L: the additive subgroup of the vectors y of V with ay in L, where a acts
through F. -/
def divLattice (a : R) : AddSubgroup V :=
  L.toAddSubgroup.comap (F a).toAddMonoidHom

/-- The kernel a⁻¹L / L of multiplication by a on the torus V/L. The hermitian action
provides the finite quotient instance. -/
abbrev MulKernel (_ : IsHermitianAction L B F β) : Type :=
    divLattice L F a ⧸ L.toAddSubgroup.addSubgroupOf (divLattice L F a)

omit [StarRing R] [NeZero a] in
@[simp]
lemma map_divLattice_mem (z : divLattice L F a) : F a z ∈ L := z.prop

omit [NeZero a] in
/-- The chosen representative of a class in a⁻¹L / L lies in L exactly for the zero class. -/
lemma out_mem_iff_eq_zero (z : h.MulKernel a) : z.out.val ∈ L ↔ z = 0 := by
  conv_rhs => rw [← out_eq' z, eq_zero_iff]
  rfl

/-- For hermitian data `h` and the Riemann form `E` of `B`: `E(β u, w) = E(u, w) - E(u, β w)`, so
that `F β` behaves as one half of the identity. -/
lemma riemannForm_apply_beta_eq_sub (h : IsHermitianAction L B F β) (u w : V) :
    B.riemannForm (F β u) w = B.riemannForm u w - B.riemannForm u (F β w) := by
  -- Move `F β` across the form by adjointness, and use `star β = 1 - β`.
  simp [riemannForm, h.adjoint, h.star_eq_one_sub]
  ring

/-- For hermitian data `h`, the canonical multiplier of `F β` (`h.multiplier`) and `B` are
Appell–Humbert data (`New.IsAppellHumbert`). -/
lemma isAppellHumbert : IsAppellHumbert B h.multiplier :=
  isAppellHumbert_canonicalMultiplier h.riemannForm_apply_beta_eq_sub
    (fun x y ↦ by rw [h.conj_symm x y, conj_re])
    (fun u hu w hw ↦ h.riemannForm_integral _ (h.map_mem β u hu) _ hw)

/-- Let `x` lie in the dual lattice of `B` (`E(x, l)` is an integer for `l ∈ L`, `E` the Riemann
form) and let `F (star a) y ∈ L`. Then the phase `exp (2πi E(F a x, y))` is `1`. -/
lemma riemannPhase_eq_one (h : IsHermitianAction L B F β) {a : R} (hx : x ∈ B.dualLattice)
    (hy : F (star a) y ∈ L) :
    B.riemannPhase (F a x) y = 1 := by
  -- By adjointness the exponent is `2πi` times the integer `B.riemannForm x (F (star a) y)`.
  obtain ⟨n, _⟩ : ∃ n : ℤ, B.riemannForm x (F (star a) y) = n := hx _ hy
  have h_adj : B.riemannForm (F a x) y = n := by grind [riemannForm_def, h.adjoint, star_star]
  simp [h_adj, mul_comm _ (n : ℂ)]

/-- View `New.ThetaTori.IsHermitianAction` as a `TauCeti.IsHermitianAction`. -/
private lemma toTauCeti (h : IsHermitianAction L B F β) :
    TauCeti.IsHermitianAction L F B β where
  map_mem a _ hl := h.map_mem a _ hl
  conj_apply u v := (h.conj_symm v u).symm
  re_apply_self_pos hu := h.pos _ hu
  exists_riemannForm_eq_intCast hl hm := h.riemannForm_integral _ hm _ hl
  apply_map := h.adjoint
  star_eq := h.star_eq_one_sub

/-- The semicharacter of `h.toTauCeti` agrees with `h.multiplier` on `L`. -/
private lemma coe_semichar_toTauCeti (h : IsHermitianAction L B F β) (l : L) :
    (h.toTauCeti.appellHumbertData.semichar l : ℂ) = h.multiplier l := by
  rw [h.toTauCeti.semichar_appellHumbertData_apply, Circle.coe_exp]
  simp [canonicalMultiplier, riemannForm_def, mul_right_comm]

/-- Normalised translation for `h.toTauCeti` agrees with `h.normShift`. -/
private lemma normalizedTranslate_toTauCeti (h : IsHermitianAction L B F β) (x : V) :
    h.toTauCeti.appellHumbertData.normalizedTranslate (F β) x = h.normShift x := by
  ext f z
  simp [TauCeti.AppellHumbertData.normalizedTranslate_apply,
    TauCeti.AppellHumbertData.twistedTranslate_apply, normalizedShift, thetaShift_apply_apply,
    Circle.coe_exp, canonicalMultiplier, riemannForm_def, mul_right_comm]

/-- The canonical multiplier written with `B` and `F (star β)`, without the Riemann form: it equals
`exp (B x (F (star β) x) - B x x / 2)`. -/
lemma multiplier_eq_exp : h.multiplier x = exp (B x (F (star β) x) - B x x / 2) := by
  grind [canonicalMultiplier, h.isAppellHumbert.sub_eq_riemannForm, h.star_eq_one_sub, h.adjoint]

/-- Hermitian data stay hermitian data when `B` is multiplied by a positive integer `m`. -/
lemma nsmul (h : IsHermitianAction L B F β) {m : ℕ} (hm : m ≠ 0) :
    IsHermitianAction L (m • B) F β := by
  refine ⟨h.map_mem, fun x y ↦ ?_, fun x hx ↦ ?_, fun a x y ↦ ?_,
    (h.isAppellHumbert.nsmul m).le_dualLattice, h.star_eq_one_sub⟩
  · -- `m • B` is hermitian
    simp [← h.conj_symm]
  · -- `m • B` is positive definite
    simp [hm.pos, h.pos x hx]
  · -- `F (star a)` is adjoint to `F a` for `m • B`
    simp [h.adjoint]

variable [IsFullRankLattice L] [IsDomain R] [Module.Finite ℤ R]

include h

/-! ### Finite kernels and their eigenvectors -/

/-- For hermitian data `h` and a full-rank lattice `L`, the kernel `a⁻¹ L / L` of multiplication by
`a ≠ 0` has order `det (F a) * conj (det (F a))`. -/
lemma card_mulKernel : Nat.card (h.MulKernel a) = (F a).det * conj (F a).det :=
  relIndex_comap_eq_det_mul_conj_det (h.map_mem a) (action_injective a)

instance : Fintype (h.MulKernel a) :=
  -- The index is `|det (F a)|²`, which is not zero as `F a` is injective.
  AddSubgroup.fintypeOfIndexNeZero (ne_of_apply_ne _ ((h.card_mulKernel a).trans_ne
    (by simp [det_eq_zero_iff_ker_ne_bot, ker_eq_bot, action_injective])))

/-- Let `h` be hermitian data and `a ≠ 0`. Let `f` be fixed by the normalised translations by `a l`,
`l ∈ L`, let `ξ` be a character of the finite kernel `a⁻¹ L / L`, and let
`s = ∑_k ξ(−k) • (normalised translate of f by a k.out)`, where `k.out` is the chosen
representative of the class `k`; the terms do not depend on that choice. For `y ∈ a⁻¹ L`, the
normalised translation by `a y` multiplies `s` by `ξ(y)`. -/
lemma normShift_sum_eq_char_smul (hf : ∀ l ∈ L, h.normShift (F a l) f = f)
    (ξ : AddChar (h.MulKernel a) ℂ) (y : divLattice L F a) {s : V → ℂ}
    (hs : s = ∑ k : h.MulKernel a, ξ (-k) • h.normShift (F a k.out) f) :
    h.normShift (F a y) s = ξ y • s := by
  rw [hs, ← finsum_eq_sum_of_fintype]
  have h_res := h.toTauCeti.normalizedTranslate_finsum_eq_smul
    (fun l hl ↦ by rw [h.normalizedTranslate_toTauCeti]; exact hf l hl)
    ξ Quotient.out Quotient.out_eq' y
  simp only [h.normalizedTranslate_toTauCeti] at h_res
  exact h_res

end IsHermitianAction

end New.ThetaTori

end HermitianAction

/-!
## Gauss sums and the mean of the Poincaré kernel

Here `K = B.poincareSeries h.multiplier` is the Poincaré kernel for the multiplier
`h.multiplier`, and `New.quotMean` is the mean over `V / L` (total mass one).
-/

namespace New.ThetaTori.IsHermitianAction

open Complex ComplexConjugate MeasureTheory QuotientAddGroup

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R]
  {L : Submodule ℤ V} {B : LatticeForm L} {F : R →+* V →L[ℂ] V} {β : R}
  (h : IsHermitianAction L B F β) {x y : V}

include h

/-- The Poincaré kernel of `h.toTauCeti` agrees with `B.poincareSeries h.multiplier`. -/
private lemma poincareKernel_toTauCeti (x y : V) :
    h.toTauCeti.poincareKernel x y = B.poincareSeries h.multiplier x y := by
  rw [h.toTauCeti.poincareKernel_eq_tsum, ThetaTori.LatticeForm.poincareSeries]
  exact tsum_congr fun l ↦ by
    rw [h.coe_semichar_toTauCeti, ThetaTori.LatticeForm.poincareTerm, ← div_eq_inv_mul]

/-- For hermitian data `h` and `x, y ∈ L`, the number `B x y - B y x` lies in `2 π i ℤ`, so adding
it does not change an exponential: `s = t + B x y - B y x` gives `exp s = exp t`. -/
lemma exp_eq_of_mem_lattice {s t : ℂ} (hx : x ∈ L) (hy : y ∈ L) (hst : s = t + B x y - B y x) :
    exp s = exp t :=
  h.toTauCeti.exp_eq_of_mem_lattice hx hy hst

/-- For hermitian data `h`, the Poincaré kernel `K` (`B.poincareSeries h.multiplier`) under
translation of its first argument by a lattice vector `l`:
`K(x + l, y) = χ(l)⁻¹ exp (-(B l x + B l l / 2)) K(x, y)`, with `χ = h.multiplier`. -/
lemma poincareSeries_add (l : V) (hl : l ∈ L) :
    B.poincareSeries h.multiplier (x + l) y =
      (h.multiplier l)⁻¹ * exp (-(B l x + B l l / 2)) * B.poincareSeries h.multiplier x y := by
  rw [← h.poincareKernel_toTauCeti, ← h.poincareKernel_toTauCeti,
    ← h.coe_semichar_toTauCeti ⟨l, hl⟩]
  exact h.toTauCeti.poincareKernel_add_left x y hl

/-- For hermitian data `h`, the function `x ↦ K(ā (x + w), a (x + w))` is continuous and
`L`-periodic, where `K` is the Poincaré kernel and `ā = star a`. -/
lemma isContPeriodic_poincareSeries [IsFullRankLattice L] (a : R) (w : V) :
    IsContPeriodic L.toAddSubgroup fun x : V ↦
      B.poincareSeries h.multiplier (F (star a) (x + w)) (F a (x + w)) := by
  simp_rw [← h.poincareKernel_toTauCeti]
  refine ⟨h.toTauCeti.continuous_poincareKernel.comp
      (f := fun x ↦ (F (star a) (x + w), F a (x + w))) (by fun_prop), fun l hl x ↦ ?_⟩
  dsimp only
  rw [add_rotate l x w]
  exact h.toTauCeti.poincareKernel_map_add a (x + w) hl

variable [IsFullRankLattice L] [IsDomain R] [Module.Finite ℤ R]

/-- Let `h` say that `B` is a positive definite hermitian form whose Riemann form is integral on the
full-rank lattice `L`, and that `F` is an action of `R` preserving `L` with `F (star a)` adjoint to
`F a` and `star β = 1 - β`. Let `K(x, y) = ∑_{l ∈ L} exp(B(x, y - x + l) - B(l, y) - B(l,
l)/2) / χ(l)` be the Poincaré series of the Appell–Humbert data `h.isAppellHumbert`, and let
`κ = c - star c` be non-zero. Then the mean over `V / L` of `x ↦ K(c̄ x, c x)`, where `c̄ = star c`,
times the complex conjugate of the determinant of `F c̄` on `V`, has a real fourth power. -/
lemma isSelfAdjoint_quotMean_pow (c : R) {κ : R} [NeZero κ] (hκ : κ = c - star c) :
    IsSelfAdjoint
      ((quotMean L.toAddSubgroup
          (fun x : V ↦ B.poincareSeries h.multiplier (F (star c) x) (F c x)) *
        conj (F (star c)).det) ^ 4) := by
  borelize V
  have h_per := h.isContPeriodic_poincareSeries c 0
  -- `quotMean` uses `IsDualFamily.quotMeasurableSpace`, which coincides with
  -- `QuotientAddGroup.measurableSpace` because `V` is Polish and `L` is closed.
  have h_ms : QuotientAddGroup.measurableSpace L.toAddSubgroup =
      IsDualFamily.quotMeasurableSpace L.toAddSubgroup :=
    (QuotientAddGroup.borelSpace (G := V) (N := L.toAddSubgroup)).measurable_eq
  have h_int {m₁ m₂ : MeasurableSpace (V ⧸ L.toAddSubgroup)} (hm : m₁ = m₂)
      [h₁ : @BorelSpace _ _ m₁] [h₂ : @BorelSpace _ _ m₂] (Φ : V ⧸ L.toAddSubgroup → ℂ) :
      @integral _ _ _ _ m₁ (@Measure.addHaarMeasure _ _ _ _ m₁ h₁ ⊤) Φ =
        @integral _ _ _ _ m₂ (@Measure.addHaarMeasure _ _ _ _ m₂ h₂ ⊤) Φ := by
    subst hm; rfl
  rw [quotMean, ← h_int h_ms]
  refine h.toTauCeti.isSelfAdjoint_integral_poincareKernel_mul_conj_det_pow_four c
    (hκ ▸ action_injective κ) (Measure.addHaarMeasure ⊤) fun x ↦ ?_
  have hx := h_per.apply_out_mk x
  simp only [add_zero] at hx
  rw [h.poincareKernel_toTauCeti, hx]

end New.ThetaTori.IsHermitianAction

end
