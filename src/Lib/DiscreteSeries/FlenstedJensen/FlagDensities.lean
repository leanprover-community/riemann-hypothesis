module

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Unitary.GroupOf
import TauCeti.RepresentationTheory.DiscreteSeries.Flag.Jacobian
import TauCeti.RepresentationTheory.DiscreteSeries.Flag.Orbit
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
public import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Lib.DiscreteSeries.Haar.TotalMass
import Lib.General.Measure.IdempotentKernel

/-!
# Integrals of densities over unitary groups and over the flag variety of `K_ℂ`

We study integrals over unitary groups `G = U(diag ε)` (`New.USign ε`) of functions that are
continuous on invertible matrices and transform under triangular matrices by the modulus character.
Here `New.IsBorelMatrix o b` says that `b` is invertible and upper triangular for the order `o`, `B`
denotes these triangular matrices, `New.diagChar (New.twoRho o _) b = ∏ i, b i i ^ (2ρ) i`, and `o`
is assumed injective. Integrals of such functions over `G` become integrals over an open part of
`U(n)`, and their integral over `U(n)` is invariant under left translation by invertible matrices.
As a consequence, a continuous function on the invertible block diagonal matrices `K_ℂ` that obeys
the same rule block by block has an integral over `K` that is invariant under `K_ℂ`.

## Main definitions and results

* `New.openOrbit`: the set `G B` of products of an element of `G` and a triangular matrix.
* `New.IsFlagDensity`: the transformation rule under triangular matrices.
* `New.integral_mul_left_eq_setIntegral_openOrbit`: the integral over `G` of a translate
  `F (x * g)` equals the integral over the part of `U(n)` in `x G B`.
* `New.integral_unitary_mul_left_of_density`: the integral over `U(n)` of such a function is
  invariant under left translation by an invertible matrix.
* `New.integral_haarK_mul_left_of_density`: the same for densities on `K_ℂ`, integrated over `K`.

Notions from other files:
* `New.USign ε`: the unitary group `U(J)` of the diagonal matrix of signs `J = New.signMatrix ε`.
* `New.twoRho l r`: the sum of the roots selected by `r` that are positive for `l`; its `i`-th entry
  is `#{j | r i j ∧ l j < l i} - #{j | r i j ∧ l i < l j}`.
* `New.skewOfReal`, `New.skewCoords`: real coordinates on skew-Hermitian matrices (real plus
  imaginary part over `√2` off the diagonal).
* `New.maxCompactU ε`, `New.haarK ε`: the group `K` of the elements of `U(J)` that commute with `J`,
  and its Haar measure of mass one.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Character.FormalDegree` and
`Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` for sources.
-/

@[expose] public section

namespace New

/-!
## The open orbit of U(p,q) on flags and change of variables

* `New.lintegral_openOrbit_le`: an inequality between integrals over two unitary groups, each
  restricted to a translate of an open orbit.

The inequality holds for any two signatures, so using it both ways gives an equality.
-/

section OpenFlagOrbit

open Matrix MeasureTheory Complex ComplexOrder Norms.L2Operator LinearMap Finset U

variable {n : Type} [Fintype n] [DecidableEq n] {o : n → ℤ}

/-- The set `G B` of matrices `g * b` with `g` in `U(diag ε)` and `b` invertible and upper
triangular for the order `o`: the preimage of an open orbit of `G` on flags. -/
def openOrbit (ε : n → ℤˣ) (o : n → ℤ) : Set (Matrix n n ℂ) :=
  {y : Matrix n n ℂ | ∃ g : USign ε, ∃ b : Matrix n n ℂ, IsBorelMatrix o b ∧ y = g * b}

/-- The function `F` on matrices is a density on the flags of the order `o`:
`F (y * b) = |∏ i, b i i ^ (2ρ) i| ^ 2 • F y` for `y` invertible and `b` invertible and upper
triangular for `o`, where `2ρ = twoRho o ⊤`. The matrices `b` are upper triangular in the order of
increasing `o`, so this `2ρ` is minus the sum of the roots of the triangular group. -/
def IsFlagDensity {E : Type*} [SMul ℝ E] (o : n → ℤ) (F : Matrix n n ℂ → E) : Prop :=
  ∀ (y : GL n ℂ) (b : Matrix n n ℂ), IsBorelMatrix o b →
    F (y * b) = ‖diagChar (twoRho o ⊤) b‖ ^ 2 • F y

/-- `New.USign ε` agrees with `TauCeti.Fock.unitaryGroup ε`. -/
private lemma uSign_eq_fock (ε : n → ℤˣ) : USign ε = TauCeti.Fock.unitaryGroup ε :=
  congrArg unitaryGroupOf (TauCeti.Fock.signMatrix_eq_diagonal ε).symm

/-- `New.openOrbit ε o` agrees with `TauCeti.DiscreteSeries.openFlagOrbit ε o`. -/
private lemma openOrbit_eq_openFlagOrbit (ε : n → ℤˣ) (o : n → ℤ) :
    openOrbit ε o = TauCeti.DiscreteSeries.openFlagOrbit ε o := by
  ext y
  rw [TauCeti.DiscreteSeries.mem_openFlagOrbit_iff]
  constructor
  · rintro ⟨g, b, ⟨hb_tri, hb_det⟩, rfl⟩
    obtain ⟨u, rfl⟩ := (isUnit_iff_isUnit_det b).2 (isUnit_iff_ne_zero.2 hb_det)
    exact ⟨g.val, uSign_eq_fock ε ▸ g.property, u,
      TauCeti.mem_blockTriangularGroup_iff.2 hb_tri, rfl⟩
  · rintro ⟨g, hg, b, hb, rfl⟩
    exact ⟨⟨g, uSign_eq_fock ε ▸ hg⟩, b,
      ⟨TauCeti.mem_blockTriangularGroup_iff.1 hb, GeneralLinearGroup.det_ne_zero b⟩, rfl⟩

/-- The set `openOrbit ε o` of products `g * b` is open in the space of complex matrices. -/
lemma isOpen_openOrbit (ε : n → ℤˣ) (o : n → ℤ) : IsOpen (openOrbit ε o) := by
  rw [openOrbit_eq_openFlagOrbit]
  exact TauCeti.DiscreteSeries.isOpen_openFlagOrbit ε o

/-- Real matrix coordinates `skewCoords` / `skewOfReal` as a linear equivalence on skew-Hermitian
matrices. -/
private noncomputable def skewCoordEquiv :
    skewAdjoint.submodule ℝ (Matrix n n ℂ) ≃ₗ[ℝ] Matrix n n ℝ :=
  .ofLinearMap (skewCoords.domRestrict _)
    (skewOfReal.codRestrict _ fun y ↦ conjTranspose_skewOfReal y)
    (LinearMap.ext fun y ↦ skewCoords_skewOfReal y)
    (LinearMap.ext fun s ↦ Subtype.ext (skewOfReal_skewCoords s.property))

/-- Let `o` be injective and `y = Φ y * B y` for `y` in the open orbit, with `Φ y` in `U(diag ε)`
and `B y` triangular with positive diagonal. Let `c` map real matrices to `U(diag ε')`, be
differentiable at `y`, and let `x * c y` lie in the orbit. Then the Jacobian of `z ↦ Φ (x * c z)` at
`y` (the absolute value of the determinant of the logarithmic derivative
`logDerivU f y v = (f y)ᴴ * J * f' v` (`J` the sign matrix of the group of `f`, `f'` the derivative
of `f` at `y`) in the real coordinates `skewCoords`) is `|∏ i, b i i ^ (2ρ) i| ^ 2` times that of
`c`, where `b = B (x * c y)` and `2ρ = twoRho o ⊤`. -/
private lemma abs_det_logDerivU_unitary_factor (ho : o.Injective) {ε ε' : n → ℤˣ}
    {Φ : Matrix n n ℂ → USign ε} {B : Matrix n n ℂ → GL n ℂ}
    (hB : ∀ y ∈ openOrbit ε o, B y ∈ TauCeti.blockTriangularGroup ℂ o)
    (h_pos : ∀ y ∈ openOrbit ε o, ∀ i : n, 0 < (B y : Matrix n n ℂ) i i)
    (h_factor : ∀ y ∈ openOrbit ε o, (((Φ y).val * B y : GL n ℂ) : Matrix n n ℂ) = y)
    (x : GL n ℂ) {c : Matrix n n ℝ → USign ε'} {y : Matrix n n ℝ} (c_diff : DifferentiableAtU c y)
    (hy : (x : Matrix n n ℂ) * c y ∈ openOrbit ε o) :
    |(skewCoords ∘ₗ logDerivU (fun z : Matrix n n ℝ ↦ Φ (x * c z)) y).det| =
      ‖diagChar (twoRho o ⊤) (B (x * c y))‖ ^ 2 * |(skewCoords ∘ₗ logDerivU c y).det| := by
  rw [openOrbit_eq_openFlagOrbit] at hB h_pos h_factor hy
  have hJ (ε : n → ℤˣ) : signMatrix ε = TauCeti.Fock.signMatrix ε :=
    (TauCeti.Fock.signMatrix_eq_diagonal ε).symm
  let ℓ : Matrix n n ℝ →ₗ[ℝ] skewAdjoint.submodule ℝ (Matrix n n ℂ) :=
    (logDerivU c y).codRestrict _ fun v ↦ conjTranspose_logDerivU c_diff v
  have h_comp : skewCoords ∘ₗ logDerivU (fun z : Matrix n n ℝ ↦ Φ (x * c z)) y =
      skewCoordEquiv.toLinearMap ∘ₗ
        TauCeti.DiscreteSeries.flagTangentMap ε ε' o (B (x * c y)) ∘ₗ ℓ := by
    refine LinearMap.ext fun v ↦ congrArg skewCoords ?_
    have hv : star (c y : Matrix n n ℂ) * TauCeti.Fock.signMatrix ε' *
        fderiv ℝ (fun z ↦ (c z : Matrix n n ℂ)) y v ∈ skewAdjoint.submodule ℝ (Matrix n n ℂ) := by
      rw [← hJ ε']
      exact conjTranspose_logDerivU c_diff v
    have h_tan :=
      TauCeti.DiscreteSeries.coe_flagTangentMap_eq_star_mul_mul_fderiv_unitaryFactor_comp
        (c := fun z ↦ (c z : Matrix n n ℂ)) ho (fun u _ ↦ uSign_eq_fock ε ▸ (Φ u).property)
        hB h_pos h_factor (x : Matrix n n ℂ) (hJ ε' ▸ mem_unitaryGroupOf_iff.1 (c y).property)
        c_diff.hasFDerivAt hy hv
    have h_arg : (⟨_, hv⟩ : skewAdjoint.submodule ℝ (Matrix n n ℂ)) = ℓ v :=
      Subtype.ext (by simp [ℓ, logDerivU, hJ ε', star_eq_conjTranspose, mul_assoc])
    rw [h_arg] at h_tan
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, h_tan, ← hJ ε, logDerivU,
      LinearMap.mulLeft_apply, ContinuousLinearMap.coe_coe, star_eq_conjTranspose]
  have h_diagChar : diagChar (twoRho o ⊤) (B (x * c y) : Matrix n n ℂ) =
      Matrix.diagChar (TauCeti.twoRhoOn o fun _ _ ↦ True) (B (x * c y) : Matrix n n ℂ) := by
    rw [Matrix.diagChar_def]
    exact prod_congr rfl fun i _ ↦ by rw [twoRho, TauCeti.twoRhoOn_def]; rfl
  rw [h_comp, h_diagChar]
  exact TauCeti.DiscreteSeries.abs_det_comp_flagTangentMap_comp ho ε ε' (hB _ hy) (h_pos _ hy)
    skewCoordEquiv ℓ

private lemma unitary_factor_inv_mul {x g u b : GL n ℂ}
    (h : (↑(u * b) : Matrix n n ℂ) = (x : Matrix n n ℂ) * g) :
    x⁻¹ * u = g * b⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul]
  exact Units.ext h

/-- Change of variables in Cayley's chart along the unitary factor `y ↦ Φ (x * cayleyChart y)`:
for any choice of unitary-Borel factorisation `Φ y * B y = y` on `openOrbit ε o`, there is a
scalar rotation `u ∈ USign ε` bounding the pulled-back integral on `S ∩ D` by the Haar integral
over `USign ε`. -/
private lemma exists_lintegral_cayleyChart_unitary_factor_le (ho : o.Injective) (ε ε' : n → ℤˣ)
    (x : GL n ℂ) {Φ : Matrix n n ℂ → USign ε} {B : Matrix n n ℂ → GL n ℂ}
    (hB : ∀ y ∈ openOrbit ε o, B y ∈ TauCeti.blockTriangularGroup ℂ o)
    (h_pos : ∀ y ∈ openOrbit ε o, ∀ i : n, 0 < (B y : Matrix n n ℂ) i i)
    (h_factor : ∀ y ∈ openOrbit ε o, (((Φ y).val * B y : GL n ℂ) : Matrix n n ℂ) = y)
    (hS : MeasurableSet
      {y : Matrix n n ℝ | (x : Matrix n n ℂ) * cayleyChart (signMatrix ε') y ∈ openOrbit ε o}) :
    let c : Matrix n n ℝ → USign ε' := cayleyChart (signMatrix ε')
    let D : Set (Matrix n n ℝ) := {y | (cayleyDenom (signMatrix ε') y).det ≠ 0}
    let S : Set (Matrix n n ℝ) := {y | (x : Matrix n n ℂ) * c y ∈ openOrbit ε o}
    ∃ u : USign ε, ∀ F : USign ε → ENNReal,
      ∫⁻ y in S ∩ D,
        .ofReal (‖diagChar (twoRho o ⊤) (B (x * c y))‖ ^ 2 *
          cayleyDensity (signMatrix ε') y / volU (Fintype.card n)) * F (u * Φ (x * c y)) ≤
        ∫⁻ g, F g := by
  intro c D S
  -- `c y * (B (x * c y))⁻¹ = x⁻¹ * Φ (x * c y)` is a factorisation for `U(ε')`, which is unique.
  have h_inv_pos (y : Matrix n n ℝ) (hy : y ∈ S) (i : n) :
      0 < (↑(B (x * c y))⁻¹ : Matrix n n ℂ) i i := by
    rw [TauCeti.val_inv_apply_self_of_mem_blockTriangularGroup ho (hB _ hy)]
    exact inv_pos.2 (h_pos _ hy i)
  have inj : (S ∩ D).InjOn fun y ↦ Φ (x * c y) := by
    rintro z ⟨hzS, hzD⟩ y ⟨hyS, hyD⟩ (hΦ : Φ (x * c z) = Φ (x * c y))
    have h_eq : (c z).val * (B (x * c z))⁻¹ = (c y).val * (B (x * c y))⁻¹ := by
      rw [← unitary_factor_inv_mul (x := x) (g := (c z).val) (h_factor _ hzS),
        ← unitary_factor_inv_mul (x := x) (g := (c y).val) (h_factor _ hyS), hΦ]
    have h_c : (c z).val = (c y).val :=
      TauCeti.unitaryFactor_eq_of_mul_eq_mul_of_posDiag
        (fun i ↦ left_ne_zero_of_mul_eq_one (TauCeti.Fock.sign_mul_sign i)) ho
        (c z).property (c y).property (inv_mem (hB _ hzS)) (inv_mem (hB _ hyS))
        (h_inv_pos z hzS) (h_inv_pos y hyS) h_eq
    exact cayleyChart_injOn hzD hyD (Subtype.ext h_c)
  -- The Jacobian is the density of `c` times the modulus character of `B (x * c y)`.
  have jac (y : Matrix n n ℝ) (hy : y ∈ S ∩ D) : DifferentiableAtU (fun z ↦ Φ (x * c z)) y ∧
      |(skewCoords ∘ₗ logDerivU (fun z ↦ Φ (x * c z)) y).det| =
        ‖diagChar (twoRho o ⊤) (B (x * c y))‖ ^ 2 * cayleyDensity (signMatrix ε') y := by
    obtain ⟨hyS, hyD⟩ := hy
    obtain ⟨c_diff : DifferentiableAtU c y, c_jac⟩ := abs_det_logDerivU_cayleyChart hyD
    have Φ_diff : DifferentiableAt ℝ (fun v : Matrix n n ℂ ↦ (Φ v : Matrix n n ℂ)) (x * c y) := by
      rw [openOrbit_eq_openFlagOrbit] at hB h_pos h_factor
      exact (TauCeti.DiscreteSeries.hasFDerivAt_unitaryFactor ho
        (fun v _ ↦ uSign_eq_fock ε ▸ (Φ v).property) hB h_pos h_factor
        (openOrbit_eq_openFlagOrbit ε o ▸ hyS)).differentiableAt
    refine ⟨Φ_diff.comp (f := fun z ↦ (x : Matrix n n ℂ) * c z) y (c_diff.const_mul _), ?_⟩
    rw [abs_det_logDerivU_unitary_factor ho hB h_pos h_factor x c_diff hyS, c_jac]
  exact (Haar.lintegral_chart_rotate_le (.refl ℝ (Matrix n n ℝ)) (.id volume)
    (hS.inter (by measurability)) inj (fun y hy ↦ (jac y hy).1)
    fun y hy ↦ (jac y hy).2).exists.elim fun t ht ↦ ⟨circleScalar t, ht⟩

/-- Change of variables on flags. Let `o` be injective, `B` its triangular group, `x` invertible and
`f` a real density on flags (it scales under `B` by the modulus character). Then the integral of the
positive part of `f` over `x U(ε') ∩ U(ε) B`, for the Haar measure `volume` of `U(ε')` (in Cayley's
chart `cayleyChart`, the density `cayleyDensity / volU (card n)`, as for every signature) moved by
`x`, is at most that over `U(ε) ∩ x U(ε') B`. -/
lemma lintegral_openOrbit_le (ho : o.Injective) (ε ε' : n → ℤˣ) (x : GL n ℂ) (f : Matrix n n ℂ → ℝ)
    (hf : IsFlagDensity o f) :
    ∫⁻ g : USign ε', (openOrbit ε o).indicator (ENNReal.ofReal ∘ f) (x * g) ≤
      ∫⁻ g : USign ε, {y : Matrix n n ℂ | (x : Matrix n n ℂ)⁻¹ * y ∈ openOrbit ε' o}.indicator
        (ENNReal.ofReal ∘ f) g := by
  -- Factor each `y` of the orbit as `Φ y * B y`, with `B y` triangular with positive diagonal.
  have h_exists (y : Matrix n n ℂ) (hy : y ∈ openOrbit ε o) :
      ∃ g : USign ε, ∃ b : GL n ℂ, b ∈ TauCeti.blockTriangularGroup ℂ o ∧
        (∀ i : n, 0 < (b : Matrix n n ℂ) i i) ∧
        (((g.val * b : GL n ℂ) : Matrix n n ℂ) = y) := by
    obtain ⟨g, hg, b, hb, hpos, hy_eq⟩ := TauCeti.DiscreteSeries.exists_eq_mul_of_mem_openFlagOrbit
      ho (openOrbit_eq_openFlagOrbit ε o ▸ hy)
    exact ⟨⟨g, uSign_eq_fock ε ▸ hg⟩, b, hb, hpos, hy_eq.symm⟩
  choose! Φ B hB h_pos h_factor using h_exists
  -- Change variables by `g ↦ Φ (x * g)` from `U(ε')`, in Cayley's chart `c` on `D`, to `U(ε)`.
  let c : Matrix n n ℝ → USign ε' := cayleyChart (signMatrix ε')
  let D : Set (Matrix n n ℝ) := {y | (cayleyDenom (signMatrix ε') y).det ≠ 0}
  let S : Set (Matrix n n ℝ) := {y | (x : Matrix n n ℂ) * c y ∈ openOrbit ε o}
  have h_open : IsOpen {g : USign ε' | (x : Matrix n n ℂ) * g ∈ openOrbit ε o} :=
    (isOpen_openOrbit ε o).preimage (by fun_prop)
  have hS : MeasurableSet S := measurable_cayleyChart h_open.measurableSet
  let w (y : Matrix n n ℝ) : ℝ := cayleyDensity (signMatrix ε') y
  let m (y : Matrix n n ℝ) : ℝ := ‖diagChar (twoRho o ⊤) (B (x * c y))‖ ^ 2
  let vol : ℝ := volU (Fintype.card n)
  -- Change of variables, up to a scalar `u = exp (i t)` that left invariance removes again.
  obtain ⟨u, change⟩ :=
    exists_lintegral_cayleyChart_unitary_factor_le ho ε ε' x hB h_pos h_factor hS
  let F (g : USign ε) : ENNReal :=
    {y : Matrix n n ℂ | (x : Matrix n n ℂ)⁻¹ * y ∈ openOrbit ε' o}.indicator (.ofReal ∘ f) g
  have pointwise (y : Matrix n n ℝ) :
      .ofReal (w y / vol) * (openOrbit ε o).indicator (ENNReal.ofReal ∘ f) (x * c y) =
        S.indicator (fun y ↦ .ofReal (m y * w y / vol) * F (Φ (x * c y))) y := by
    -- For `g = c y`: `x⁻¹ Φ (x g) = g (B (x g))⁻¹` lies in `U(ε') B`, and `x g = Φ (x g) B (x g)`.
    by_cases mem : (x : Matrix n n ℂ) * c y ∈ openOrbit ε o
    · have hB_borel : IsBorelMatrix o (B (x * c y) : Matrix n n ℂ) :=
        ⟨TauCeti.mem_blockTriangularGroup_iff.1 (hB _ mem), GeneralLinearGroup.det_ne_zero _⟩
      have mem_inv : (x : Matrix n n ℂ)⁻¹ * Φ (x * c y) ∈ openOrbit ε' o := by
        refine ⟨c y, (B (x * c y) : Matrix n n ℂ)⁻¹, hB_borel.inv, ?_⟩
        rw [← Matrix.coe_units_inv, ← Matrix.coe_units_inv, ← Units.val_mul, ← Units.val_mul]
        exact congrArg Units.val (unitary_factor_inv_mul (x := x) (g := (c y).val) (h_factor _ mem))
      have f_eq : f (x * c y) = m y * f (Φ (x * c y)) := by
        have h := hf (Φ (x * c y)).val (B (x * c y) : Matrix n n ℂ) hB_borel
        rw [smul_eq_mul] at h
        rwa [← Units.val_mul, h_factor _ mem] at h
      have hm : 0 ≤ m y := sq_nonneg _
      simp only [S, F, Set.indicator_of_mem mem, Function.comp_apply,
        Set.indicator_of_mem (s := {y : Matrix n n ℝ | (x : Matrix n n ℂ) * c y ∈ openOrbit ε o})
          mem,
        Set.indicator_of_mem
          (s := {z : Matrix n n ℂ | (x : Matrix n n ℂ)⁻¹ * z ∈ openOrbit ε' o}) mem_inv]
      rw [f_eq, ENNReal.ofReal_mul hm, ← mul_assoc, mul_comm (ENNReal.ofReal (w y / vol)),
        ← ENNReal.ofReal_mul hm, mul_div_assoc]
    · simp [S, mem]
  calc _ = ∫⁻ y in D, .ofReal (w y / vol) * (openOrbit ε o).indicator (.ofReal ∘ f) (x * c y) :=
        lintegral_eq_cayleyChart _
    _ = ∫⁻ y in S ∩ D, .ofReal (m y * w y / vol) * F (Φ (x * c y)) := by
        rw [lintegral_congr pointwise, setLIntegral_indicator hS]
    _ ≤ ∫⁻ g, F (u⁻¹ * g) := by simpa only [inv_mul_cancel_left] using change fun g ↦ F (u⁻¹ * g)
    _ = ∫⁻ g, F g := lintegral_mul_left_eq_self F u⁻¹

/-- By Gram-Schmidt every invertible matrix is a unitary times a triangular matrix. -/
lemma mem_openOrbit_one (o : n → ℤ) (y : GL n ℂ) : (y : Matrix n n ℂ) ∈ openOrbit 1 o := by
  rw [openOrbit_eq_openFlagOrbit]
  exact TauCeti.DiscreteSeries.coe_mem_openFlagOrbit_one o y
end OpenFlagOrbit

/-!
## Integrals of densities over unitary groups

Both directions of the inequality `New.lintegral_openOrbit_le` give an integral formula for complex
valued densities on the flags of `GL n ℂ`.
-/

section UnitaryIntegrals

open Matrix MeasureTheory Complex ComplexOrder Norms.L2Operator LinearMap Finset U

variable {n : Type} [Fintype n] [DecidableEq n] {o : n → ℤ} (ho : o.Injective) (ε : n → ℤˣ)

include ho

/-- Let `o` be injective, `B` its triangular group, `f` a real density on flags and `x`
invertible. Then the integral of the positive part of `g ↦ f (x * g)` over `U(ε)` is that of the
positive part of `f` over `U(n) ∩ x U(ε) B`. -/
lemma lintegral_mul_left_eq_setLIntegral_openOrbit {f : Matrix n n ℂ → ℝ}
    (hf : IsFlagDensity o f) (x : GL n ℂ) :
    ∫⁻ g : USign ε, ENNReal.ofReal (f (x * g)) =
      ∫⁻ k in {k : USign (1 : n → ℤˣ) | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit ε o},
        ENNReal.ofReal (f k) := by
  classical
  have h_meas : MeasurableSet {k : USign (1 : n → ℤˣ) | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit ε o} :=
    ((isOpen_openOrbit ε o).preimage (by fun_prop)).measurableSet
  have h_mem (g : USign ε) : (x : Matrix n n ℂ) * g ∈ openOrbit 1 o := mem_openOrbit_one o (x * g)
  have hf_translate : IsFlagDensity o fun y : Matrix n n ℂ ↦ f (x * y) :=
    fun y b hb ↦ by simpa [mul_assoc] using hf (x * y) b hb
  rw [← lintegral_indicator h_meas]
  apply le_antisymm
  · simpa [h_mem, Set.indicator] using lintegral_openOrbit_le ho 1 ε x f hf
  · simpa [h_mem, Set.indicator, ← mul_assoc] using lintegral_openOrbit_le ho ε 1 x⁻¹ _ hf_translate

variable {F : Matrix n n ℂ → ℂ} (hF_density : IsFlagDensity o F)
  (hF_cont : Continuous fun y : GL n ℂ ↦ F y)
include hF_density hF_cont

/-- Let `o` be injective, `F` a density on flags that is continuous on `GL n ℂ`, and `x`
invertible. Then `g ↦ F (x * g)` is integrable on `U(ε)`. -/
lemma integrable_mul_left_of_isFlagDensity (x : GL n ℂ) :
    Integrable fun g : USign ε ↦ F (x * g) := by
  -- The integral of `‖F (x * g)‖` equals an integral over a part of the compact group `U(n)`.
  have h_norm : IsFlagDensity o fun y : Matrix n n ℂ ↦ ‖F y‖ :=
    fun y b hb ↦ by simp [hF_density y b hb]
  have int_K : Integrable fun k : USign (1 : n → ℤˣ) ↦ F k :=
    DiscreteSeries.integrable_of_compactSpace (hF_cont.comp' continuous_subtypeVal)
  refine ⟨(hF_cont.comp' (f := fun g : USign ε ↦ x * g) (by fun_prop)).aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, ← ofReal_norm, lintegral_mul_left_eq_setLIntegral_openOrbit ho ε h_norm]
    using int_K.restrict.hasFiniteIntegral

/-- Let `o` be injective, `B` its triangular group, `F` a density on flags that is continuous on
`GL n ℂ`, and `x` invertible. Then the integral of `g ↦ F (x * g)` over `U(ε)` is that of `F` over
`U(n) ∩ x U(ε) B`. -/
lemma integral_mul_left_eq_setIntegral_openOrbit (x : GL n ℂ) :
    ∫ g : USign ε, F (x * g) =
      ∫ k in {k : USign (1 : n → ℤˣ) | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit ε o}, F k := by
  have int_K : Integrable fun k : USign (1 : n → ℤˣ) ↦ F k :=
    DiscreteSeries.integrable_of_compactSpace (hF_cont.comp' continuous_subtypeVal)
  have int_G := integrable_mul_left_of_isFlagDensity ho ε hF_density hF_cont x
  -- Test against real linear forms `φ`, and split `φ ∘ F` into its positive and negative parts.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_
  have hφ (ψ : ℂ →L[ℝ] ℝ) : IsFlagDensity o fun y : Matrix n n ℂ ↦ ψ (F y) :=
    fun y b hb ↦ by simp only [hF_density y b hb, map_smul]
  rw [← φ.integral_comp_comm int_G, ← φ.integral_comp_comm int_K.restrict,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (φ.integrable_comp int_G),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (φ.integrable_comp int_K.restrict),
    lintegral_mul_left_eq_setLIntegral_openOrbit ho ε (hφ φ),
    lintegral_mul_left_eq_setLIntegral_openOrbit ho ε (f := fun y ↦ -φ (F y)) (hφ (-φ))]

/-- Let `o` be injective and `F` a density on flags that is continuous on `GL n ℂ`. Then `F` is
integrable on `U(diag ε)`. -/
lemma integrable_haar_of_isFlagDensity : Integrable fun g : USign ε ↦ F g := by
  simpa using integrable_mul_left_of_isFlagDensity ho ε hF_density hF_cont 1

/-- Let `G = U(diag ε)`, let `o` be injective, `B` its triangular group and `F` a density on flags
that is continuous on `GL n ℂ`. Then the integral of `F` over `G` is its integral over the part of
`U(n)` in `openOrbit ε o = G B`. Both groups carry their Haar measure `volume`, which in Cayley's
chart has density `cayleyDensity (signMatrix ε) / volU (card n)`, the same rule for every `ε`. -/
lemma integral_haar_eq_setIntegral_openOrbit :
    ∫ g : USign ε, F g =
      ∫ k in {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε o}, F k := by
  simpa using integral_mul_left_eq_setIntegral_openOrbit ho ε hF_density hF_cont 1

/-- Let `o` be injective and `F` a density on flags that is continuous on `GL n ℂ`. Then `F` is
integrable on `U(diag ε)`, and its integral is the integral over `U(n)` less the integral over the
part of `U(n)` outside `openOrbit ε o`. -/
lemma integral_eq_sub_setIntegral_compl_openOrbit :
    Integrable (fun g : USign ε ↦ F g) ∧
    ∫ g : USign ε, F g = (∫ k : USign (1 : n → ℤˣ), F k) -
      ∫ k in {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε o}ᶜ, F k := by
  have h_meas : MeasurableSet {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε o} :=
    ((isOpen_openOrbit ε o).preimage (by fun_prop)).measurableSet
  refine ⟨integrable_haar_of_isFlagDensity ho ε hF_density hF_cont, ?_⟩
  rw [integral_haar_eq_setIntegral_openOrbit ho ε hF_density hF_cont, eq_sub_iff_add_eq,
    integral_add_compl h_meas (integrable_haar_of_isFlagDensity ho 1 hF_density hF_cont)]

/-- Let `o` be injective and `F` a density on flags that is continuous on `GL n ℂ`. Then its
integral over `U(n)` is invariant under left translation by any invertible matrix. -/
lemma integral_unitary_mul_left_of_density (x : GL n ℂ) :
    ∫ k : USign (1 : n → ℤˣ), F (x * k) = ∫ k : USign (1 : n → ℤˣ), F k := by
  have h_mem (k : USign (1 : n → ℤˣ)) : (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit 1 o := by
    simpa using mem_openOrbit_one o (x⁻¹ * k)
  simp [integral_mul_left_eq_setIntegral_openOrbit ho 1 hF_density hF_cont, h_mem]

end UnitaryIntegrals

/-!
## Densities on the flag variety of `K_ℂ`

The group `K = maxCompactU ε` is a product of two unitary groups, one for each sign, and the
invariance follows from the case of one unitary group by Fubini's theorem.
-/

section Densities

open Matrix MeasureTheory Finset

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- The indices `i` of sign `ε i = 1`. -/
abbrev PosIndex (ε : n → ℤˣ) : Type := {i : n // ε i = 1}

/-- The indices `i` of sign `ε i ≠ 1`, that is `ε i = -1`. -/
abbrev NegIndex (ε : n → ℤˣ) : Type := {i : n // ¬ε i = 1}

/-- The block diagonal matrix with the block `a` on the indices of sign `1` and the block `b` on
the others. -/
noncomputable def signBlocks (ε : n → ℤˣ) (a : Matrix (PosIndex ε) (PosIndex ε) ℂ)
    (b : Matrix (NegIndex ε) (NegIndex ε) ℂ) : Matrix n n ℂ :=
  reindex (Equiv.sumCompl (ε · = 1)) (Equiv.sumCompl (ε · = 1)) (fromBlocks a 0 0 b)

section

variable {a a' : Matrix (PosIndex ε) (PosIndex ε) ℂ} {b b' : Matrix (NegIndex ε) (NegIndex ε) ℂ}

omit [DecidableEq n] in
/-- The block matrix construction `signBlocks` is multiplicative across block factors. -/
theorem signBlocks_mul :
    signBlocks ε a b * signBlocks ε a' b' = signBlocks ε (a * a') (b * b') := by
  simp [signBlocks, fromBlocks_multiply]

/-- The determinant of `signBlocks ε a b` factors as `a.det * b.det`. -/
theorem det_signBlocks : (signBlocks ε a b).det = a.det * b.det := by simp [signBlocks]

section

omit [Fintype n]

/-- Evaluating `signBlocks` on identity matrix blocks yields the identity matrix `1`. -/
theorem signBlocks_one : signBlocks ε 1 1 = 1 := by simp [signBlocks]

omit [DecidableEq n] in
/-- The conjugate transpose of `signBlocks ε a b` is `signBlocks ε aᴴ bᴴ`. -/
theorem conjTranspose_signBlocks : (signBlocks ε a b)ᴴ = signBlocks ε aᴴ bᴴ := by
  simp [signBlocks, fromBlocks_conjTranspose]

omit [DecidableEq n] in
/-- The entries of `signBlocks ε a b`: those of `a` or `b` at indices of equal sign, else zero. -/
theorem signBlocks_apply (i j : n) : signBlocks ε a b i j =
    if hi : ε i = 1 then if hj : ε j = 1 then a ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if hj : ε j = 1 then 0 else b ⟨i, hi⟩ ⟨j, hj⟩ := by
  by_cases hi : ε i = 1 <;> by_cases hj : ε j = 1 <;> simp [signBlocks, hi, hj]

end

/-- The matrix `signBlocks ε a b` lies in `blockDiagAlg ε`: its entries vanish at indices of
different sign. -/
theorem signBlocks_mem_blockDiagAlg : signBlocks ε a b ∈ blockDiagAlg ε :=
  mem_blockDiagAlg.2 fun i j _ ↦ by
    grind [signBlocks_apply, Int.units_eq_one_or (ε i), Int.units_eq_one_or (ε j)]

omit [Fintype n] in
/-- The sign block matrix equals `1` if and only if both constituent blocks equal `1`. -/
theorem signBlocks_eq_one_iff : signBlocks ε a b = 1 ↔ a = 1 ∧ b = 1 := by
  rw [← signBlocks_one (ε := ε), signBlocks, signBlocks, Equiv.apply_eq_iff_eq, fromBlocks_inj]
  simp

/-- A block diagonal matrix with unitary blocks preserves the form `signMatrix ε = diag ε`. -/
theorem signBlocks_preserves_form (ha : aᴴ * a = 1) (hb : bᴴ * b = 1) :
    (signBlocks ε a b)ᴴ * signMatrix ε * signBlocks ε a b = signMatrix ε := by
  rw [mul_assoc, DiscreteSeries.mem_blockDiagAlg_iff_commute.1 signBlocks_mem_blockDiagAlg,
    ← mul_assoc,
    conjTranspose_signBlocks, signBlocks_mul, ha, hb, signBlocks_one, one_mul]

/-- A block diagonal matrix is invertible and triangular for the order `o` if both blocks are. -/
theorem isBorelMatrix_signBlocks {o : n → ℤ} (ha : IsBorelMatrix (fun i : PosIndex ε ↦ o i) a)
    (hb : IsBorelMatrix (fun i : NegIndex ε ↦ o i) b) : IsBorelMatrix o (signBlocks ε a b) := by
  obtain ⟨ha_tri, ha_det⟩ := ha
  obtain ⟨hb_tri, hb_det⟩ := hb
  refine ⟨fun i j h_lt ↦ ?_, by simp [det_signBlocks, ha_det, hb_det]⟩
  rw [signBlocks_apply]
  split_ifs
  exacts [ha_tri h_lt, rfl, rfl, hb_tri h_lt]

omit [DecidableEq n] in
/-- The product `diagChar w m = ∏ i, m i i ^ w i` of a block diagonal matrix splits over the two
blocks. -/
theorem diagChar_signBlocks (w : n → ℤ) : diagChar w (signBlocks ε a b) =
    diagChar (fun i : PosIndex ε ↦ w i) a * diagChar (fun i : NegIndex ε ↦ w i) b := by
  simp [diagChar, ← (Equiv.sumCompl fun i : n ↦ ε i = 1).prod_comp, signBlocks]

end

/-- Every matrix in `blockDiagAlg ε` (entries vanish at indices of different sign) has the form
`signBlocks ε a b`. -/
theorem exists_eq_signBlocks {y : Matrix n n ℂ} (hy : y ∈ blockDiagAlg ε) :
    ∃ (a : Matrix (PosIndex ε) (PosIndex ε) ℂ) (b : Matrix (NegIndex ε) (NegIndex ε) ℂ),
      y = signBlocks ε a b := by
  refine ⟨y.toBlock (ε · = 1) (ε · = 1), y.toBlock (¬ε · = 1) (¬ε · = 1), ext fun i j ↦ ?_⟩
  grind [signBlocks_apply, toBlock_apply, mem_blockDiagAlg.1 hy i j]

omit [Fintype n] [DecidableEq n] in
/-- A block diagonal matrix depends continuously on its two blocks. -/
@[fun_prop] theorem continuous_signBlocks {X : Type*} [TopologicalSpace X]
    {a : X → Matrix (PosIndex ε) (PosIndex ε) ℂ} {b : X → Matrix (NegIndex ε) (NegIndex ε) ℂ}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x : X ↦ signBlocks ε (a x) (b x) := by
  unfold signBlocks
  fun_prop

/-- The homomorphism `U(p) × U(q) → K = maxCompactU ε` that puts two unitary matrices on the
diagonal; `p` and `q` count the indices of sign `1` and `-1`. -/
noncomputable def signBlocksHom (ε : n → ℤˣ) :
    USign (1 : PosIndex ε → ℤˣ) × USign (1 : NegIndex ε → ℤˣ) →* maxCompactU ε :=
  MonoidHom.mk'
    (fun u ↦ ⟨U.of IsHermitianInvolution.isUnit (signBlocks ε u.1 u.2)
        (signBlocks_preserves_form
          (by simpa [star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 u.1.property)
          (by simpa [star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 u.2.property)),
      mem_maxCompactU.2 signBlocks_mem_blockDiagAlg⟩)
    fun u v ↦ Subtype.ext <| Subtype.ext <| Units.ext (by simp [signBlocks_mul])

theorem coe_signBlocksHom (u : USign (1 : PosIndex ε → ℤˣ)) (v : USign (1 : NegIndex ε → ℤˣ)) :
    (signBlocksHom ε (u, v) : Matrix n n ℂ) = signBlocks ε u v := rfl

theorem continuous_signBlocksHom : Continuous (signBlocksHom ε) := by
  rw [continuous_induced_rng, continuous_U_iff_matrix]
  exact continuous_signBlocks (by fun_prop) (by fun_prop)

/-- Every element of `K = maxCompactU ε` is block diagonal with unitary blocks. -/
theorem signBlocksHom_surjective : Function.Surjective (signBlocksHom ε) := by
  intro k
  obtain ⟨a, b, hk : (k : Matrix n n ℂ) = signBlocks ε a b⟩ :=
    exists_eq_signBlocks (mem_maxCompactU.1 k.prop)
  have h_unitary : signBlocks ε (aᴴ * a) (bᴴ * b) = 1 := by
    rw [← signBlocks_mul, ← conjTranspose_signBlocks, ← hk, maxCompactU.conjTranspose_mul_self]
  obtain ⟨ha, hb⟩ := signBlocks_eq_one_iff.1 h_unitary
  refine ⟨(U.of IsHermitianInvolution.isUnit a (by simpa using ha),
    U.of IsHermitianInvolution.isUnit b (by simpa using hb)), ?_⟩
  ext : 3
  simp [coe_signBlocksHom, hk]

/-- The map `U(p) × U(q) → K = maxCompactU ε`, `(a, b) ↦ signBlocks ε a b`, carries the product of
the Haar measures of mass one to the Haar measure `haarK ε` of mass one. -/
theorem measurePreserving_signBlocksHom :
    MeasurePreserving (signBlocksHom ε) (volume.prod volume) (haarK ε) :=
  MonoidHom.measurePreserving continuous_signBlocksHom signBlocksHom_surjective (by simp)

/-- Fubini's theorem on `K = maxCompactU ε ≃ U(p) × U(q)`: the integral of a continuous function
over `K` is the double integral over the unitary blocks. -/
theorem integral_haarK_eq_integral_signBlocksHom {φ : maxCompactU ε → ℂ} (hφ : Continuous φ) :
    ∫ k : maxCompactU ε, φ k ∂haarK ε = ∫ u : USign (1 : PosIndex ε → ℤˣ),
      ∫ v : USign (1 : NegIndex ε → ℤˣ), φ (signBlocksHom ε (u, v)) :=
  (measurePreserving_signBlocksHom.fubini (DiscreteSeries.integrable_of_compactSpace hφ)).right.symm

omit [DecidableEq n] in
/-- Let `p` select the indices of one sign. On these indices `-2 ρ_c`, minus the sum of the compact
roots (those `e i - e j` with `ε i = ε j`) positive for `l`, is the sum `2 ρ` of all roots of the
block positive for `-l`. -/
theorem twoRho_subtype (l : n → ℤ) {p : n → Prop} [DecidablePred p]
    (hp : ∀ i j : n, p i → (p j ↔ ε i = ε j)) :
    twoRho (fun i : {i : n // p i} ↦ (-l) i) ⊤ =
      fun i : {i : n // p i} ↦ (-twoRho l fun i j : n ↦ ε i = ε j) i := by
  ext i
  have h_class (j : n) : ε i = ε j ↔ p j := (hp i j i.prop).symm
  have h_card (q : n → Prop) [DecidablePred q] :
      #{j : {i : n // p i} | q j} = #{j : n | ε i = ε j ∧ q j} :=
    card_bij (fun j _ ↦ (j : n)) (by simp +contextual [h_class, Subtype.property]) (by simp)
      (by simp +contextual [h_class])
  simp [twoRho, ← h_card]

/-- Let `F` scale under right multiplication by `b` in `blockDiagAlg ε`, triangular for `-l`, by
`|∏ i, b i i ^ (-2 ρ_c) i| ^ 2`. On block diagonal matrices `signBlocks ε y z` this is the rule
for each block, with `-2 ρ_c` replaced by the `2 ρ` of the block for the order `-l`. -/
private lemma apply_signBlocks_mul_of_isBorelMatrix {l : n → ℤ} {F : Matrix n n ℂ → ℂ}
    (hF_borel : ∀ y ∈ blockDiagAlg ε, y.det ≠ 0 → ∀ b ∈ blockDiagAlg ε, IsBorelMatrix (-l) b →
      F (y * b) = ‖diagChar (-twoRho l fun i j : n ↦ ε i = ε j) b‖ ^ 2 * F y)
    (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ)
    (hdet : (signBlocks ε y z).det ≠ 0)
    {s : Matrix (PosIndex ε) (PosIndex ε) ℂ} {t : Matrix (NegIndex ε) (NegIndex ε) ℂ}
    (hs : IsBorelMatrix (fun i : PosIndex ε ↦ (-l) i) s)
    (ht : IsBorelMatrix (fun i : NegIndex ε ↦ (-l) i) t) :
    F (signBlocks ε (y * s) (z * t)) =
      ‖diagChar (twoRho (fun i : PosIndex ε ↦ (-l) i) ⊤) s *
        diagChar (twoRho (fun i : NegIndex ε ↦ (-l) i) ⊤) t‖ ^ 2 * F (signBlocks ε y z) := by
  have sign_pos (i j : n) (hi : ε i = 1) : ε j = 1 ↔ ε i = ε j := by grind
  have sign_neg (i j : n) (hi : ¬ε i = 1) : ¬ε j = 1 ↔ ε i = ε j := by
    grind [Int.units_eq_one_or (ε i), Int.units_eq_one_or (ε j)]
  rw [twoRho_subtype l sign_pos, twoRho_subtype l sign_neg, ← signBlocks_mul,
    ← diagChar_signBlocks]
  exact hF_borel _ signBlocks_mem_blockDiagAlg hdet _ signBlocks_mem_blockDiagAlg
    (isBorelMatrix_signBlocks hs ht)

/-- A Borel density `F` on the invertible block-diagonal matrices `K_ℂ` induces a flag density in
each sign block separately, for the orders that `-l` restricts to on `PosIndex ε` and
`NegIndex ε`. -/
private lemma isFlagDensity_signBlocks {l : n → ℤ} {F : Matrix n n ℂ → ℂ}
    (hF_borel : ∀ y ∈ blockDiagAlg ε, y.det ≠ 0 → ∀ b ∈ blockDiagAlg ε, IsBorelMatrix (-l) b →
      F (y * b) = ‖diagChar (-twoRho l fun i j : n ↦ ε i = ε j) b‖ ^ 2 * F y)
    (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ) :
    IsFlagDensity (fun i : PosIndex ε ↦ (-l) i) (fun s ↦ F (signBlocks ε s z)) ∧
    IsFlagDensity (fun i : NegIndex ε ↦ (-l) i) (fun t ↦ F (signBlocks ε y t)) := by
  have h_det (a : GL (PosIndex ε) ℂ) (b : GL (NegIndex ε) ℂ) : (signBlocks ε a b).det ≠ 0 := by
    simp [det_signBlocks, GeneralLinearGroup.det_ne_zero]
  refine ⟨fun y' s hs ↦ ?_, fun z' t ht ↦ ?_⟩
  · simpa [diagChar] using
      apply_signBlocks_mul_of_isBorelMatrix hF_borel y' z (h_det y' z) hs
        ⟨blockTriangular_one, by simp⟩
  · simpa [diagChar] using
      apply_signBlocks_mul_of_isBorelMatrix hF_borel y z' (h_det y z')
        ⟨blockTriangular_one, by simp⟩ ht

/-- For a function `F` continuous on the invertible block-diagonal matrices, integrating
`k ↦ F (signBlocks ε y z * k)` over `K = maxCompactU ε` splits by Fubini into the double integral
over the unitary groups of the positive and negative sign blocks. -/
private lemma integral_haarK_signBlocks_mul {F : Matrix n n ℂ → ℂ}
    (hF_cont : ContinuousOn F {y : Matrix n n ℂ | y ∈ blockDiagAlg ε ∧ y.det ≠ 0})
    (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ) :
    ∫ k : maxCompactU ε, F (signBlocks ε y z * k) ∂haarK ε =
      ∫ u : USign (1 : PosIndex ε → ℤˣ), ∫ v : USign (1 : NegIndex ε → ℤˣ),
        F (signBlocks ε (y * u) (z * v)) := by
  have h_det : (signBlocks ε y z).det ≠ 0 := by
    simp [det_signBlocks, GeneralLinearGroup.det_ne_zero]
  have h_cont : Continuous fun k : maxCompactU ε ↦ F (signBlocks ε y z * k) := by
    refine hF_cont.comp_continuous (by fun_prop) fun k ↦ ⟨?_, ?_⟩
    · exact mul_mem signBlocks_mem_blockDiagAlg (mem_maxCompactU.1 k.prop)
    · simp [h_det, GeneralLinearGroup.det_ne_zero]
  simp [integral_haarK_eq_integral_signBlocksHom h_cont, coe_signBlocksHom, signBlocks_mul]

/-- Let `K_ℂ` be the group of invertible matrices in `blockDiagAlg ε` (entries vanish at indices of
different sign), let `K = maxCompactU ε` be its unitary subgroup with Haar measure `haarK ε`, and
let `l` have distinct entries. Let `B_K` be the subgroup of `K_ℂ` of matrices upper triangular in
the order of decreasing `l`, and let `2 ρ_c` be the sum of the compact roots (those `e i - e j` with
`ε i = ε j`) positive for `l`. If `F` is continuous on `K_ℂ` and
`F (y * b) = |∏ i, b i i ^ (-2 ρ_c) i| ^ 2 * F y` for `y` in `K_ℂ` and `b` in `B_K`, then the
integral of `F (x * k)` over `K` equals that of `F k`, for all `x` in `K_ℂ`.

Classically this invariance follows from the Iwasawa decomposition `K_ℂ = K B_K` and the form
`dk d_r b` of the Haar measure of `K_ℂ`; here the invariance is proved block by block, by Fubini's
theorem and `integral_unitary_mul_left_of_density`, without using the Haar measure of `K_ℂ`. -/
theorem integral_haarK_mul_left_of_density {l : n → ℤ} (hl : l.Injective) {F : Matrix n n ℂ → ℂ}
    (hF_cont : ContinuousOn F {y : Matrix n n ℂ | y ∈ blockDiagAlg ε ∧ y.det ≠ 0})
    (hF_borel : ∀ y ∈ blockDiagAlg ε, y.det ≠ 0 → ∀ b ∈ blockDiagAlg ε, IsBorelMatrix (-l) b →
      F (y * b) = ‖diagChar (-twoRho l fun i j : n ↦ ε i = ε j) b‖ ^ 2 * F y)
    {x : Matrix n n ℂ} (hx_mem : x ∈ blockDiagAlg ε) (hx_det : x.det ≠ 0) :
    ∫ k : maxCompactU ε, F (x * k) ∂haarK ε = ∫ k : maxCompactU ε, F k ∂haarK ε := by
  -- Let `f y z` be `F` at the matrix with blocks `y`, `z`. It is a density in each variable (for
  -- the orders that `-l` induces on the blocks), and the integral over `K` is the double integral
  -- over the unitary groups `Up`, `Uq` of the blocks.
  let f (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ) : ℂ := F (signBlocks ε y z)
  let Up : Subgroup (GL (PosIndex ε) ℂ) := USign 1
  let Uq : Subgroup (GL (NegIndex ε) ℂ) := USign 1
  have h_det (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ) : (signBlocks ε y z).det ≠ 0 := by
    simp [det_signBlocks, GeneralLinearGroup.det_ne_zero]
  have hf_cont : Continuous f.uncurry :=
    hF_cont.comp_continuous (by fun_prop) fun (y, z) ↦ ⟨signBlocks_mem_blockDiagAlg, h_det y z⟩
  have h_inj : (-l).Injective := neg_injective.comp hl
  have h_pos (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ) :
      ∫ u : Up, f (y * u) z = ∫ u : Up, f u z :=
    integral_unitary_mul_left_of_density (h_inj.comp Subtype.val_injective)
      (isFlagDensity_signBlocks hF_borel y z).1 (hf_cont.uncurry_right z) y
  have h_neg (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ) :
      ∫ v : Uq, f y (z * v) = ∫ v : Uq, f y v :=
    integral_unitary_mul_left_of_density (h_inj.comp Subtype.val_injective)
      (isFlagDensity_signBlocks hF_borel y z).2 (hf_cont.uncurry_left y) z
  have h_swap (y : GL (PosIndex ε) ℂ) :
      ∫ u : Up, ∫ v : Uq, f (y * u) v = ∫ v : Uq, ∫ u : Up, f (y * u) v :=
    integral_integral_swap (DiscreteSeries.integrable_of_compactSpace (by fun_prop))
  obtain ⟨a, b, rfl⟩ := exists_eq_signBlocks hx_mem
  obtain ⟨⟨y, rfl⟩, ⟨z, rfl⟩⟩ : IsUnit a ∧ IsUnit b := by
    simpa [det_signBlocks, isUnit_iff_isUnit_det] using hx_det
  calc _ = ∫ u : Up, ∫ v : Uq, f (y * u) (z * v) := integral_haarK_signBlocks_mul hF_cont y z
    _ = ∫ u : Up, ∫ v : Uq, f (1 * u) v := by simp only [h_neg, h_swap, h_pos]
    _ = ∫ k : maxCompactU ε, F k ∂haarK ε := by
      simpa [signBlocks_one] using (integral_haarK_signBlocks_mul hF_cont 1 1).symm

end Densities

end New
