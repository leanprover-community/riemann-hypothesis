module

import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Linter.Style
import TauCeti.Analysis.Analytic.ZeroSet.Chart
import TauCeti.Analysis.Calculus.ContDiff.VanishingOnAxes
import TauCeti.Topology.Algebra.Group.ChartExponential.Analytic
import TauCeti.Topology.Algebra.Group.ChartExponential.Factorization
import TauCeti.Topology.Algebra.Group.ChartExponential.Lattice
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.General.Analysis.HolomorphicIntegrals
import Lib.General.Geometry.GeometricPoints
import Lib.PadicComparison.Descent.TestCategory

/-!
# Exponential of compact commutative Lie groups and uniformisation of abelian varieties

The complex points `New.ComplexPoint A` of a scheme `A` over ℂ carry the classical topology. Here
`A` is an object of `Over (Spec ℂ)`, and a point is a morphism from `Spec ℂ` over it. A smooth
scheme has holomorphic charts, and a projective variety has compact complex points. For an abelian
variety A with a projective embedding (`New.LineBundle.IsProjEmbedding`), the group A(ℂ) is
therefore compact and commutative with a holomorphic chart at 0. An exponential map exists for any
such group, and it gives a uniformisation of A by ℂᵈ, where d is the dimension of A.

## Main definitions and results

* `New.exists_lie_exponential` constructs the exponential map of a compact commutative group with a
  chart at `0` in which addition is complex analytic. The value at `v` is a limit of `n • ψ (v / n)`
  along an ultrafilter on `ℕ`, which exists by compactness; no differential equation is solved.
* `New.exists_holomorphic_chart`: a smooth scheme has a holomorphic chart at every complex point.
* `New.LineBundle.IsProjEmbedding.compactSpace_complexPoint`: the complex points of a projective
  variety are compact.
* `New.LineBundle.IsProjEmbedding.nonempty_uniformisation`: an abelian variety of dimension d is
  uniformised by ℂᵈ.

Notions from other files:
* `New.IsFullRankLattice L`: the `ℤ`-submodule `L` of `V` is discrete and spans `V` over `ℝ`. Here
  `V` is a `FinComplexSpace`, that is, a finite-dimensional complex normed space.
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.
* `New.Uniformisation`: a surjective homomorphism from a complex vector space V to the complex
  points of A, with kernel a lattice, holomorphic and immersive, through which homomorphisms
  holomorphic at 0 factor ℂ-linearly.
* `New.LineBundle.IsProjEmbedding`: The linear system N embeds the proper scheme X in projective
  space: points in one chart with the same affine coordinates and the same base point are equal.
* `New.HasGermAt`: For each open U of X containing φ(w₀) and each f regular on U: φ(w) lies in U for
  w near w₀, and the function f∘φ satisfies Q. `New.HolomorphicAt` is the case where Q is
  analyticity at w₀.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

@[expose] public section

/-! ## The exponential map of a compact commutative complex Lie group -/

namespace New

section LieExponential

open Filter Topology

variable {G V : Type*} [AddCommGroup G] [TopologicalSpace G] [FinComplexSpace V]
  {φ : G → V} {ψ : V → G}

/-- The exponential map. Let `G` be a compact commutative topological group and `φ : G → V` a chart
at `0`: `φ 0 = 0`, and `φ`, `ψ` are inverse to each other near `0`, with `φ` continuous near `0` and
`ψ` at `0`. Let addition be analytic in the chart. Then some homomorphism `e : V → G` has (a) a
lattice as kernel; (b) `ψ ∘ φ ∘ e = e` near `0`, and `φ ∘ e` analytic at `0` with derivative the
identity; (c) image of finite index; (d) every homomorphism `γ` from a finite-dimensional complex
normed space, continuous at `0` and differentiable at `0` in the chart, is `e ∘ F` for a continuous
linear `F`.

This generalizes [Milne, *Abelian Varieties* (Chapter I, Proposition 2.1, p. 11)][milne2008av]. -/
lemma exists_lie_exponential [IsTopologicalAddGroup G] [CompactSpace G] (h0 : φ 0 = 0)
    (h_left : ∀ᶠ x : G in 𝓝 0, ψ (φ x) = x) (hφ_cont : ∀ᶠ x : G in 𝓝 0, ContinuousAt φ x)
    (h_right : φ ∘ ψ =ᶠ[𝓝 0] id) (hψ : ContinuousAt ψ 0)
    (h_add : AnalyticAt ℂ (fun p : V × V ↦ φ (ψ p.1 + ψ p.2)) 0) :
    ∃ e : V →+ G,
      -- (a) the kernel is a lattice
      IsFullRankLattice e.ker.toIntSubmodule ∧
      -- (b) near `0`, `e` lies in the chart, is analytic and has derivative `1`
      ψ ∘ φ ∘ e =ᶠ[𝓝 0] e ∧
      AnalyticAt ℂ (φ ∘ e) 0 ∧
      HasFDerivAt (φ ∘ e) (ContinuousLinearMap.id ℂ V) 0 ∧
      -- (c) the image has finite index
      e.range.FiniteIndex ∧
      -- (d) universal property
      ∀ {P : Type*} [FinComplexSpace P] (γ : P →+ G), ContinuousAt γ 0 →
        DifferentiableAt ℂ (φ ∘ γ) 0 → ∃ F : P →L[ℂ] V, ∀ z : P, e (F z) = γ z := by
  have ψ_zero : ψ 0 = 0 := by rw [← h0]; exact h_left.self_of_nhds
  -- Analyticity of addition in the chart, with `φ ∘ ψ = id` on both axes, gives the quadratic
  -- remainder bound `‖φ (ψ p + ψ q) - p - q‖ ≤ C ‖p‖ ‖q‖` needed for `TauCeti.chartExp`.
  have h_bound : ∃ C : ℝ, ∀ᶠ p : V × V in 𝓝 0,
      ‖φ (ψ p.1 + ψ p.2) - p.1 - p.2‖ ≤ C * ‖p.1‖ * ‖p.2‖ :=
    (h_add.contDiffAt.restrict_scalars ℝ).exists_norm_comp_add_sub_sub_le_mul_norm_mul_norm
      ψ_zero h_right
  have : DiscreteTopology (TauCeti.chartExp ψ).ker.toIntSubmodule :=
    TauCeti.discreteTopology_chartExpLattice h0 h_left hφ_cont hψ h_bound
  have : IsZLattice ℝ (TauCeti.chartExp ψ).ker.toIntSubmodule :=
    TauCeti.isZLattice_chartExpLattice h0 h_left hφ_cont hψ h_bound
  refine ⟨TauCeti.chartExp ψ, inferInstance,
    TauCeti.eventually_ψ_φ_chartExp h0 h_left hφ_cont hψ h_bound,
    TauCeti.analyticAt_φ_chartExp h0 h_left hφ_cont hψ h_bound h_add,
    (TauCeti.hasStrictFDerivAt_φ_chartExp_comp h0 h_left hφ_cont hψ h_bound
      (.id ℂ V)).hasFDerivAt,
    TauCeti.finiteIndex_range_chartExp h0 h_left hφ_cont hψ h_bound,
    fun γ _ γ_diff ↦ ⟨fderiv ℂ (φ ∘ γ) 0, fun z ↦
      (TauCeti.eq_chartExp_of_hasFDerivAt h0 h_left hφ_cont hψ h_bound
        γ_diff.hasFDerivAt z).symm⟩⟩

end LieExponential

end New

/-! ## Classical topology, charts, compactness and uniformisation -/

namespace New

open CategoryTheory AlgebraicGeometry Topology PointFn ProjSpace IsLocalRing Matrix Over Spec
  Function AnalyticAt TopologicalSpace MvPolynomial

attribute [local instance low] Fintype.ofFinite

variable {A : Over (Spec (CommRingCat.of ℂ))} {T : Type*} {ι : Type} {d : ℕ}
  {t₀ : T} [TopologicalSpace T] {γ : T → ComplexPoint A} [Finite ι] {N : LineBundle A.left ι}

/-- The classical topology on the complex points of `A`. It is generated by the sets of points that
lie in an open `U` (`LandsIn x.1 U`) and at which a function `f : PointFn` regular on `U`
(`IsRegularOn f U`), evaluated at `ℂ` and the point, takes a value in a given open set `O`. -/
instance : TopologicalSpace (ComplexPoint A) :=
  .induced (fun x U f O ↦ IsRegularOn f U ∧ IsOpen O ∧ LandsIn x.1 U ∧ f _ x.1 ∈ O) inferInstance

/-- A family `γ` of complex points is continuous at `t₀` for the classical topology iff, for
every open `U` containing `γ t₀` and every function `f` regular on `U`, the point `γ t` lies
in `U` for `t` near `t₀` and `t ↦ f (γ t)` is continuous at `t₀`. -/
lemma continuousAt_complexPoint_iff :
    ContinuousAt γ t₀ ↔ HasGermAt (fun g : T → ℂ ↦ ContinuousAt g t₀) (fun t : T ↦ (γ t).1) t₀ := by
  -- Unfold the induced topology on `ComplexPoint A` and the germ condition on `ℂ`.
  simp [ContinuousAt, HasGermAt, tendsto_pi_nhds, nhds_induced, tendsto_nhds_Prop,
    (nhds_basis_opens (_ : ℂ)).tendsto_right_iff]
  constructor
  · intro h U f hf hU
    -- Taking `O = univ` shows that `γ` stays in `U` near `t₀`.
    exact ⟨(h U f Set.univ hf isOpen_univ hU (Set.mem_univ _)).2.2.1,
      fun O hO hO_open ↦ (h U f O hf hO_open hU hO).2.2.2⟩
  · intro h U f O hf hO_open hU hO
    exact ⟨hf, hO_open, (h hf hU).1, (h hf hU).2 O hO hO_open⟩

/-- The zeros of an analytic map `F : ℂ^ι → ℂ^σ` near a zero `p₀` with onto derivative have an
analytic chart `c` to `ℂᵈ`, `d = #ι - #σ`, with analytic local inverse `g`. -/
lemma exists_zero_set_chart {ι σ : Type} [Finite ι] [Finite σ] {d : ℕ} {F : (ι → ℂ) → σ → ℂ}
    {p₀ : ι → ℂ} (hF : ∀ p : ι → ℂ, AnalyticAt ℂ F p) (hF0 : F p₀ = 0)
    (h_onto : Function.Surjective (fderiv ℂ F p₀)) (h_dim : Nat.card ι - Nat.card σ = d) :
    ∃ (c : (ι → ℂ) → Fin d → ℂ) (g : (Fin d → ℂ) → ι → ℂ),
      (∀ p : ι → ℂ, AnalyticAt ℂ c p) ∧
      c p₀ = 0 ∧ AnalyticAt ℂ g 0 ∧
      (∀ᶠ z : Fin d → ℂ in 𝓝 0, F (g z) = 0 ∧ c (g z) = z) ∧
      ∀ᶠ p : ι → ℂ in 𝓝 p₀, F p = 0 → g (c p) = p := by
  obtain ⟨L, g, hg, -, hfg, hgf⟩ :=
    (hF p₀).exists_zero_set_chart (K := Fin d → ℂ) hF0 h_onto (by simpa using h_dim)
  exact ⟨fun p ↦ L (p - p₀), g, fun p ↦ (L.analyticAt _).comp (analyticAt_id.sub analyticAt_const),
    by simp, hg, hfg, hgf⟩

/-- Let `P` present `Γ(A, U)` over `Γ(Spec ℂ, V)`, the algebra map being `A.hom.appLE V U e`. At
a complex point `y` of `U`, a polynomial `q` in the generators takes the value of the polynomial
function of `q` (constants evaluated at the base point) at the coordinates of `y`. -/
private lemma ofSection_aeval_eq_eval {V : (Spec (CommRingCat.of ℂ)).Opens} {U : A.left.Opens}
    (e : U ≤ A.hom ⁻¹ᵁ V) {ι σ : Type} [Finite σ]
    [Algebra Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U)]
    (h_alg : algebraMap Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U) = (A.hom.appLE V U e).hom)
    (P : Algebra.SubmersivePresentation Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U) ι σ)
    (hV1 : LandsIn (𝟙 (Spec (CommRingCat.of ℂ))) V) (y : ComplexPoint A) (hy : LandsIn y.left U)
    (q : P.Ring) :
    PointFn.ofSection (aeval P.val q) (CommRingCat.of ℂ) y.left =
      MvPolynomial.eval (fun i : ι ↦ PointFn.ofSection (P.val i) (CommRingCat.of ℂ) y.left)
        (MvPolynomial.map (evalSection (𝟙 (Spec (CommRingCat.of ℂ))) hV1).hom q) := by
  simp only [ofSection_eq hy, map_aeval, coe_eval₂Hom, MvPolynomial.eval_map]
  congr 1 with r
  -- The constants are evaluated along `A.hom`, which sends `y` to the base point.
  simpa [ofSection_eq, hy, hV1, h_alg] using ofSection_appLE A.hom e r hy

/-- Let `P` be a submersive presentation of `Γ(A, U)` over `Γ(Spec ℂ, V)` and `x` a complex point of
`U` at which each `aeval P.val q` takes the value of the polynomial function of `q` at the
coordinates of `x`. Read the relations of `P` as polynomial functions on `ℂ^ι`; their derivative at
the coordinates of `x` is onto, because the Jacobian minor of `P` is a unit. -/
private lemma surjective_fderiv_relations {V : (Spec (CommRingCat.of ℂ)).Opens} {U : A.left.Opens}
    {ι σ : Type} [Finite ι] [Finite σ] [Algebra Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U)]
    (P : Algebra.SubmersivePresentation Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U) ι σ)
    (hV1 : LandsIn (𝟙 (Spec (CommRingCat.of ℂ))) V) (x : ComplexPoint A) (hx : LandsIn x.left U)
    (h_eval : ∀ q : P.Ring, PointFn.ofSection (aeval P.val q) (CommRingCat.of ℂ) x.left =
      MvPolynomial.eval (fun i : ι ↦ PointFn.ofSection (P.val i) (CommRingCat.of ℂ) x.left)
        (MvPolynomial.map (evalSection (𝟙 (Spec (CommRingCat.of ℂ))) hV1).hom q)) :
    Function.Surjective (fderiv ℂ
      (fun (p : ι → ℂ) (j : σ) ↦ MvPolynomial.eval p
        (MvPolynomial.map (evalSection (𝟙 (Spec (CommRingCat.of ℂ))) hV1).hom (P.relation j)))
      (fun i : ι ↦ PointFn.ofSection (P.val i) (CommRingCat.of ℂ) x.left)) := by
  classical
  have h_jac : IsUnit (P.aevalDifferentialEquiv : Module.End Γ(A.left, U) (σ → Γ(A.left, U))) :=
    (Module.End.isUnit_iff _).mpr P.aevalDifferentialEquiv.bijective
  have h_unit : IsUnit ((evalSection x.left hx).hom.mapMatrix (LinearMap.toMatrix'
      (P.aevalDifferentialEquiv : Module.End Γ(A.left, U) (σ → Γ(A.left, U))))) :=
    (LinearMap.isUnit_toMatrix'_iff.mpr h_jac).map (evalSection x.left hx).hom.mapMatrix
  refine (vecMul_surjective_iff_isUnit.mpr h_unit).forall.mpr fun v ↦
    ⟨∑ j, v j • Pi.single (P.map j) 1, ?_⟩
  rw [(hasFDerivAt_pi.mpr fun _ ↦ hasFDerivAt_mvPolynomial_eval ..).fderiv]
  ext
  simp [h_eval, ← ofSection_eq hx, vecMul_eq_sum, Pi.single_apply, pderiv_map]

/-- Let `P` present `Γ(A, U)` over `Γ(Spec ℂ, V)`, the algebra map being `A.hom.appLE V U e`, for
affine opens `U` and `V`. Every zero `p` of the relations of `P`, read as polynomial functions on
`ℂ^ι`, is the vector of coordinates of a complex point of `U`. -/
private lemma exists_point_of_relations_eq_zero {V : (Spec (CommRingCat.of ℂ)).Opens}
    {U : A.left.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U) (e : U ≤ A.hom ⁻¹ᵁ V)
    {ι σ : Type} [Finite σ] [Algebra Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U)]
    (h_alg : algebraMap Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U) = (A.hom.appLE V U e).hom)
    (P : Algebra.SubmersivePresentation Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U) ι σ)
    (hV1 : LandsIn (𝟙 (Spec (CommRingCat.of ℂ))) V) (p : ι → ℂ)
    (hp : ∀ j : σ, MvPolynomial.eval p
      (MvPolynomial.map (evalSection (𝟙 (Spec (CommRingCat.of ℂ))) hV1).hom (P.relation j)) = 0) :
    ∃ y : ComplexPoint A, LandsIn y.left U ∧
      (fun i : ι ↦ PointFn.ofSection (P.val i) (CommRingCat.of ℂ) y.left) = p := by
  -- Evaluation at `p` kills the relations, so it factors through `Γ(A, U)` as `lift`.
  let ev : P.Ring →+* ℂ := (MvPolynomial.eval p).comp
    (MvPolynomial.map (evalSection (𝟙 (Spec (CommRingCat.of ℂ))) hV1).hom)
  have h_ker : P.ker ≤ RingHom.ker ev := by
    rw [← P.span_range_relation_eq_ker]
    exact Ideal.span_le.mpr (Set.forall_mem_range.mpr hp)
  let lift : Γ(A.left, U) →+* ℂ :=
    (algebraMap P.Ring Γ(A.left, U)).liftOfSurjective P.algebraMap_surjective ⟨ev, h_ker⟩
  have h_lift (q : P.Ring) : lift (algebraMap P.Ring Γ(A.left, U) q) = ev q :=
    RingHom.liftOfSurjective_comp_apply _ P.algebraMap_surjective ⟨ev, h_ker⟩ q
  refine ⟨homMk (map (CommRingCat.ofHom lift : Γ(A.left, U) ⟶ CommRingCat.of ℂ) ≫ hU.fromSpec)
      (point_eq_of_ofSection_eq hV (landsIn_preimage.mp ((landsIn_fromSpec hU _).mono e)) hV1
        fun r ↦ ?_),
    landsIn_fromSpec hU _, funext fun i ↦ ?_⟩
  · -- The point lies over `Spec ℂ`, since the constants are evaluated as before.
    rw [← ofSection_appLE A.hom e r (landsIn_fromSpec hU _)]
    simpa [landsIn_fromSpec hU, ofSection_eq hV1, h_alg, ev] using!
      h_lift (C r)
  · -- Its `i`-th coordinate is `p i`: the generator `X i` evaluates to `p i`.
    simpa [Algebra.Generators.algebraMap_apply, ev] using h_lift (X i)

/-- The `ℂ^ι`-valued coordinates of a complex point of `A` given by evaluating a family of
sections `u` over an open `U`. -/
private noncomputable abbrev sectionCoords {U : A.left.Opens} {ι : Type} (u : ι → Γ(A.left, U))
    (y : ComplexPoint A) (i : ι) : ℂ :=
  PointFn.ofSection (u i) (CommRingCat.of ℂ) y.left

/-- Transport an analytic chart `(c, g)` for a subset `Z ⊆ ℂ^ι` back to a holomorphic chart on
`ComplexPoint A` near `x`, via a finite family of coordinate sections `u` on an affine open
`U ∋ x`. Once every section on `U` is an analytic function of these coordinates, `U` maps into
`Z`, and every point of `Z` arises from a point of `U`, the composite `φ = c ∘ sectionCoords u` and
local inverse `ψ ∘ g` inherit the chart properties: points of the affine open `U` are determined by
their sections (left inverse), regular sections are continuous in the classical topology (continuity
of `φ`), and pullbacks of sections along `ψ ∘ g` or any holomorphic family are analytic
(holomorphicity of `ψ ∘ g` and the chain-rule derivative property). -/
private lemma exists_holomorphic_chart_of_sectionCoords {U : A.left.Opens} (hU : IsAffineOpen U)
    {x : ComplexPoint A} (hx : LandsIn x.left U) {ι : Type} [Finite ι]
    (u : ι → Γ(A.left, U))
    (hu_an : ∀ s : Γ(A.left, U), ∃ E : (ι → ℂ) → ℂ, (∀ p : ι → ℂ, AnalyticAt ℂ E p) ∧
      ∀ y : ComplexPoint A, LandsIn y.left U →
        PointFn.ofSection s (CommRingCat.of ℂ) y.left = E (sectionCoords u y))
    {Z : Set (ι → ℂ)}
    (hZ : ∀ {y : ComplexPoint A}, LandsIn y.left U → sectionCoords u y ∈ Z)
    (h_pt : ∀ p ∈ Z, ∃ y : ComplexPoint A, LandsIn y.left U ∧ sectionCoords u y = p)
    {c : (ι → ℂ) → Fin d → ℂ} {g : (Fin d → ℂ) → ι → ℂ}
    (hc : ∀ p : ι → ℂ, AnalyticAt ℂ c p) (hc0 : c (sectionCoords u x) = 0)
    (hg_an : AnalyticAt ℂ g 0)
    (hg : ∀ᶠ z : Fin d → ℂ in 𝓝 0, g z ∈ Z ∧ c (g z) = z)
    (h_inv : ∀ᶠ p : ι → ℂ in 𝓝 (sectionCoords u x), p ∈ Z → g (c p) = p) :
    ∃ φ : ComplexPoint A → Fin d → ℂ, ∃ ψ : (Fin d → ℂ) → ComplexPoint A,
      φ x = 0 ∧
      (∀ᶠ y : ComplexPoint A in 𝓝 x, ψ (φ y) = y ∧ ContinuousAt φ y) ∧
      φ ∘ ψ =ᶠ[𝓝 0] id ∧
      HolomorphicAt (fun z : Fin d → ℂ ↦ (ψ z).left) 0 ∧
      ∀ {P : Type} [FinComplexSpace P] {γ : P → ComplexPoint A} {w : P}, γ w = x →
        HolomorphicAt (fun z : P ↦ (γ z).1) w →
        AnalyticAt ℂ (φ ∘ γ) w ∧
        ∀ v : P, IsFirstOrderConst (fun z : P ↦ (γ z).1) w v → fderiv ℂ (φ ∘ γ) w v = 0 := by
  have : Nonempty (ComplexPoint A) := ⟨x⟩
  choose! ψ hψ using h_pt
  -- `U` is a neighbourhood of its points, and sections over `U` (so the coordinates) are
  -- continuous.
  have h_near (y : ComplexPoint A) (s : Γ(A.left, U)) (hy : LandsIn y.left U) :
      (∀ᶠ t : ComplexPoint A in 𝓝 y, LandsIn t.left U) ∧
        ContinuousAt (fun t : ComplexPoint A ↦ ofSection s (CommRingCat.of ℂ) t.left) y :=
    continuousAt_complexPoint_iff.mp (continuousAt_id' y) (isRegularOn_ofSection s) hy
  have ha (y : ComplexPoint A) (hy : LandsIn y.left U) : ContinuousAt (sectionCoords u) y :=
    continuousAt_pi' (f := sectionCoords u) fun i ↦ (h_near y (u i) hy).right
  refine ⟨c ∘ sectionCoords u, ψ ∘ g, hc0, ?_, ?_, ?_,
    fun {Q} [FinComplexSpace Q] {γ'} {w} hγ h_hol ↦ ?_⟩
  · -- Left inverse: a point of `U` near `x` is determined by its coordinates, and
    -- `g (c (sectionCoords u y)) = sectionCoords u y`.
    filter_upwards [(h_near x 0 hx).left, (ha x hx).eventually h_inv] with y hy h_inv
    obtain ⟨h_in, h_a⟩ := hψ (sectionCoords u y) (hZ hy)
    refine ⟨?_, (hc _).continuousAt.comp (ha y hy)⟩
    simp only [Function.comp_apply, h_inv (hZ hy)]
    refine OverMorphism.ext (point_eq_of_ofSection_eq hU h_in hy fun s ↦ ?_)
    obtain ⟨E, -, hE⟩ := hu_an s
    rw [hE _ h_in, hE _ hy, h_a]
  · -- Right inverse: `ψ (g z)` has coordinates `g z`, and `c (g z) = z`.
    filter_upwards [hg] with z ⟨hFz, hcz⟩
    simp [(hψ (g z) hFz).2, hcz]
  · -- The inverse is holomorphic: its coordinates `g` are analytic.
    refine .of_affine hU (hg.mono fun z hz ↦ (hψ _ hz.left).left) fun s ↦ ?_
    obtain ⟨E, hE, hE_eq⟩ := hu_an s
    refine ((hE _).comp hg_an).congr (hg.mono fun z hz ↦ ?_)
    simp [hE_eq, hψ _ hz.left]
  · -- The coordinates of a holomorphic family are analytic; then use the chain rule.
    have h_lands : LandsIn (γ' w).left U := by rwa [hγ]
    have h_an (i : ι) :
        AnalyticAt ℂ (fun z : Q ↦ ofSection (u i) (CommRingCat.of ℂ) (γ' z).left) w :=
      (h_hol (isRegularOn_ofSection (u i)) h_lands).right
    refine ⟨(hc _).comp (pi h_an), fun v hv ↦ ?_⟩
    rw [show (c ∘ sectionCoords u) ∘ γ' = c ∘ fun z i ↦ ofSection (u i) _ (γ' z).left from rfl,
      fderiv_comp w (hc _).differentiableAt (pi h_an).differentiableAt]
    simp [isFirstOrderConst_iff.mp hv, ← Pi.zero_def, fderiv_pi, differentiableAt, h_an, h_lands]

/-- A scheme smooth of relative dimension `d` over ℂ has a holomorphic chart at every complex point
`x`: maps `φ` to ℂᵈ and `ψ` back with `φ x = 0`, such that `ψ` inverts `φ` near `x` and near `0`,
`φ` is continuous near `x`, `ψ` is a holomorphic family at `0`, and along every holomorphic family
`γ` through `x` the map `φ ∘ γ` is analytic, with derivative zero in each direction in which `γ`
is constant to first order. -/
lemma exists_holomorphic_chart (hd : SmoothOfRelativeDimension d A.hom) (x : ComplexPoint A) :
    ∃ φ : ComplexPoint A → Fin d → ℂ, ∃ ψ : (Fin d → ℂ) → ComplexPoint A,
      φ x = 0 ∧
      -- (a) `ψ` is a left inverse of `φ` near `x`, where `φ` is continuous
      (∀ᶠ y : ComplexPoint A in 𝓝 x, ψ (φ y) = y ∧ ContinuousAt φ y) ∧
      -- (b) `ψ` is a right inverse of `φ` near `0`
      φ ∘ ψ =ᶠ[𝓝 0] id ∧
      -- (c) `ψ` is a holomorphic family of points
      HolomorphicAt (fun z : Fin d → ℂ ↦ (ψ z).left) 0 ∧
      -- (d) `φ` takes holomorphic families through `x` to analytic maps, and a zero
      -- tangent vector of the family to a zero derivative
      ∀ {P : Type} [FinComplexSpace P] {γ : P → ComplexPoint A} {w : P}, γ w = x →
        HolomorphicAt (fun z : P ↦ (γ z).1) w →
        AnalyticAt ℂ (φ ∘ γ) w ∧
        ∀ v : P, IsFirstOrderConst (fun z : P ↦ (γ z).1) w v → fderiv ℂ (φ ∘ γ) w v = 0 := by
  -- Near x the scheme is cut out of affine space ℂ^ι by equations F with onto derivative. The
  -- chart of the scheme is the chart c of the zeros of F (`exists_zero_set_chart`), applied to
  -- the coordinates of a point.
  -- `P` is a submersive presentation of Γ(A, U) over Γ(Spec ℂ, V), for affine opens U ∋ x and V,
  -- with variables ι, relations σ and #ι - #σ = d; the two `_` are the finiteness instances.
  obtain ⟨V, hV, U, hU, hxU, e, ι, σ, _, _, P, (h_dim : Nat.card ι - Nat.card σ = d)⟩ :=
    hd.exists_isStandardSmoothOfRelativeDimension (x.left (closedPoint ℂ))
  have hx : LandsIn x.left U := landsIn_iff_mem.mpr hxU
  have hV1 : LandsIn (𝟙 _) V := by simpa using hx.mono e
  algebraize [(A.hom.appLE V U e).hom]
  -- `E q` is the polynomial function on ℂ^ι of `q`; `a y` are the coordinates of a point `y` of
  -- `U`.
  let E (q : P.Ring) (p : ι → ℂ) : ℂ :=
    (MvPolynomial.eval p).comp (MvPolynomial.map (evalSection _ hV1).hom) q
  have hE {p : ι → ℂ} {q : P.Ring} : AnalyticAt ℂ (E q) p := AnalyticOnNhd.eval_mvPolynomial _ _ ⟨⟩
  let a := sectionCoords P.val
  have ev_aeval (y : ComplexPoint A) (hy : LandsIn y.left U) (q : P.Ring) :
      PointFn.ofSection (aeval P.val q) _ y.left = E q (a y) :=
    ofSection_aeval_eq_eval e (RingHom.algebraMap_toAlgebra _) P hV1 y hy q
  let F (p : ι → ℂ) (j : σ) : ℂ := E (P.relation j) p
  have hF {y : ComplexPoint A} (hy : LandsIn y.left U) : F (a y) = 0 := by
    simp [F, ← ev_aeval, hy, funext_iff]
  -- The Jacobian minor of the presentation is a unit, so the derivative of `F` at `a x` is onto,
  -- and the zeros of `F` near `a x` have a chart `c` with local inverse `g`.
  obtain ⟨c, g, hc, hc0, hg_an, hg, h_inv⟩ :=
    exists_zero_set_chart (F := F) (fun _ ↦ pi fun _ ↦ hE) (hF hx)
      (surjective_fderiv_relations P hV1 x hx (ev_aeval x hx)) h_dim
  -- Every zero p of F is the vector of coordinates of a point of U: evaluation at p kills the
  -- relations, so it factors through Γ(A, U).
  have h_pt (p : ι → ℂ) (hp : F p = 0) : ∃ y : ComplexPoint A, LandsIn y.left U ∧ a y = p :=
    exists_point_of_relations_eq_zero hV hU e (RingHom.algebraMap_toAlgebra _) P hV1 p
      (fun j ↦ congrFun hp j)
  exact exists_holomorphic_chart_of_sectionCoords hU hx P.val
    (fun s ↦ by
      obtain ⟨q, rfl⟩ := P.aeval_val_surjective s
      exact ⟨E q, fun _ ↦ hE, fun y hy ↦ ev_aeval y hy q⟩)
    (Z := {p : ι → ℂ | F p = 0}) hF h_pt hc hc0 hg_an hg h_inv

/-- Each unit vector `c` in `ℂ^ι` gives a complex point `t c` of `ProjSpace ι × Spec ℂ` with
homogeneous coordinates `c`, varying continuously with `c`. -/
private lemma exists_unitSphere_projSpace_points :
    ∃ t : Metric.sphere (0 : ι → ℂ) 1 → (Spec ⟨ℂ⟩ ⟶ ProjSpace ι ⨯ Spec ⟨ℂ⟩),
      (∀ c, t c ≫ Limits.prod.snd = 𝟙 (Spec ⟨ℂ⟩)) ∧
      (∀ c, ((hyperplaneBundle ι).pull Limits.prod.fst).IsHomogeneousCoords (t c) (c : ι → ℂ)) ∧
      ∀ c, HasGermAt (ContinuousAt · c) t c := by
  have h_points (c : Metric.sphere (0 : ι → ℂ) 1) : ∃ t : Spec ⟨ℂ⟩ ⟶ ProjSpace ι ⨯ Spec ⟨ℂ⟩,
      t ≫ Limits.prod.snd = 𝟙 (Spec ⟨ℂ⟩) ∧
        ((hyperplaneBundle ι).pull Limits.prod.fst).IsHomogeneousCoords t (c : ι → ℂ) := by
    -- A unit vector has a nonzero coordinate `i`.
    obtain ⟨i, hi⟩ := ne_iff.mp (ne_zero_of_mem_unit_sphere c)
    exact exists_isHomogeneousCoords (𝟙 (Spec ⟨ℂ⟩)) hi.isUnit
  choose t ht_over ht_lifts using h_points
  refine ⟨t, ht_over, ht_lifts, fun c ↦ .of_isHomogeneousCoords isProjEmbedding_projSpace
    (continuousAt_pi.mp (by fun_prop)) (.of_forall ht_lifts) ht_over⟩

/-- Normalising homogeneous coordinates `p` of a complex point `x` of `A` along a morphism `j` to
`ProjSpace ι × Spec ℂ` over `Spec ℂ` produces a unit vector `c` whose projective point `t c`
agrees with `x.left ≫ j`. -/
private lemma exists_unitSphere_comp_eq_of_isHomogeneousCoords
    {j : A.left ⟶ ProjSpace ι ⨯ Spec (CommRingCat.of ℂ)} (hj : j ≫ Limits.prod.snd = A.hom)
    {t : Metric.sphere (0 : ι → ℂ) 1 → (Spec ⟨ℂ⟩ ⟶ ProjSpace ι ⨯ Spec ⟨ℂ⟩)}
    (ht_over : ∀ c, t c ≫ Limits.prod.snd = 𝟙 (Spec ⟨ℂ⟩))
    (ht_lifts : ∀ c,
      ((hyperplaneBundle ι).pull Limits.prod.fst).IsHomogeneousCoords (t c) (c : ι → ℂ))
    {x : ComplexPoint A} {p : ι → ℂ}
    (hp : (((hyperplaneBundle ι).pull Limits.prod.fst).pull j).IsHomogeneousCoords x.left p) :
    ∃ c : Metric.sphere (0 : ι → ℂ) 1, x.left ≫ j = t c := by
  have hp_ne : p ≠ 0 := hp.ne_zero
  let c : Metric.sphere (0 : ι → ℂ) 1 :=
    ⟨(‖p‖ : ℂ)⁻¹ • p, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hp_ne)⟩
  have h_unit : IsUnit ((‖p‖ : ℂ)⁻¹) := by simpa using hp_ne
  have h_over : (x.left ≫ j) ≫ Limits.prod.snd = t c ≫ Limits.prod.snd := by simp [hj, ht_over]
  -- points with the same homogeneous coordinates are equal
  exact ⟨c, isProjEmbedding_projSpace.eq_of_isHomogeneousCoords h_over
    ((LineBundle.IsHomogeneousCoords.pull_iff.mp hp).smul h_unit) (ht_lifts c)
    (LineBundle.exists_landsIn _ _)⟩

/-- The complex points of a projective variety `A`, embedded by the linear system
`N : LineBundle A.left ι` with `ι` finite, are compact in the classical topology: they are a
continuous image of a closed subset of the unit sphere. -/
lemma LineBundle.IsProjEmbedding.compactSpace_complexPoint (hN : N.IsProjEmbedding A.hom) :
    CompactSpace (ComplexPoint A) := by
  -- The points are the continuous image of a closed subset K of the unit sphere in ℂ^ι.
  -- First the homogeneous coordinates of each point, and the closed immersion j into projective
  -- space along which N is pulled back.
  have h_coord (x : ComplexPoint A) : ∃ p : ι → ℂ, N.IsHomogeneousCoords x.left p :=
    ⟨_, hN.isLinearSystem.isHomogeneousCoords_transition (N.exists_landsIn x.left).choose_spec⟩
  obtain ⟨j, hj_closed, hj, rfl⟩ : ∃ j : A.left ⟶ ProjSpace ι ⨯ Spec (CommRingCat.of ℂ),
      IsClosedImmersion j ∧ j ≫ Limits.prod.snd = A.hom ∧
        ((hyperplaneBundle ι).pull Limits.prod.fst).pull j = N :=
    hN.exists_isClosedImmersion
  -- Each unit vector `c` gives a point `t c` of projective space, continuously in `c`.
  obtain ⟨t, ht_over, ht_lifts, ht_cont⟩ := exists_unitSphere_projSpace_points (ι := ι)
  -- So the unit vectors whose point is outside the image of `j` form an open set; `K` is the rest.
  let W : Scheme.Opens (ProjSpace ι ⨯ Spec (CommRingCat.of ℂ)) :=
    ⟨(Set.range j)ᶜ, j.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have h_open : IsOpen {c | LandsIn (t c) W} :=
    isOpen_iff_mem_nhds.mpr fun c hc ↦ (ht_cont c (isRegularOn_ofSection 0) hc).left
  let K : Compacts (Metric.sphere (0 : ι → ℂ) 1) :=
    ⟨{c | LandsIn (t c) W}ᶜ, h_open.isClosed_compl.isCompact⟩
  -- For `c` in `K` the point `t c` factors through `j`.
  have h_lift (c : K) : ∃ s : Spec ⟨ℂ⟩ ⟶ A.left, s ≫ j = t c := by
    have h_mem : t c (closedPoint ℂ) ∈ Set.range j :=
      by_contra fun h ↦ c.prop (landsIn_iff_mem.mpr h)
    exact exists_lift_of_dense_preimage j _ (dense_indiscrete ⟨closedPoint ℂ, h_mem⟩)
  choose s hs using h_lift
  let f (c : K) : ComplexPoint A := homMk (s c) (by simp [← hj, reassoc_of% hs, ht_over])
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun c ↦ continuousAt_complexPoint_iff.mpr ?_
    have hv_coords (c : K) : (((hyperplaneBundle ι).pull Limits.prod.fst).pull
        j).IsHomogeneousCoords (f c).left (c.val : ι → ℂ) := by
      rw [IsHomogeneousCoords.pull_iff, show (f c).left ≫ j = t c from hs c]
      exact ht_lifts c
    exact .of_isHomogeneousCoords hN (continuousAt_pi.mp (by fun_prop)) (.of_forall hv_coords)
      fun c ↦ Over.w (f c)
  refine Function.Surjective.compactSpace (f := f) hf fun x ↦ ?_
  -- Onto: normalise the coordinates `p` of `x` to a unit vector `c`; then `t c` is the image of `x`
  -- under `j`.
  obtain ⟨p, hp⟩ := h_coord x
  obtain ⟨c, hc⟩ := exists_unitSphere_comp_eq_of_isHomogeneousCoords hj ht_over ht_lifts hp
  have h_base : (x.left ≫ j) (closedPoint ℂ) = (t c) (closedPoint ℂ) := by rw [hc]
  have hcK : c ∈ K := fun h ↦ landsIn_iff_mem.mp h ⟨_, h_base⟩
  exact ⟨⟨c, hcK⟩, OverMorphism.ext (by simpa [f, ← cancel_mono j, hs] using hc.symm)⟩

/-- On the complex points of an abelian variety with a projective embedding, addition and negation
are continuous: they are morphisms of schemes. -/
private lemma isTopologicalAddGroup_complexPoint [IsAbelianScheme A]
    (hN : N.IsProjEmbedding A.hom) : IsTopologicalAddGroup (ComplexPoint A) := by
  refine { continuous_add := ?_, continuous_neg := ?_ }
  · refine continuous_iff_continuousAt.mpr fun _ ↦
      continuousAt_complexPoint_iff.mpr (.comp_hom ?_ _)
    -- Every goal that `apply_rules` leaves is a continuity side condition.
    apply_rules [HasGermAt.lift, continuousAt_complexPoint_iff.mp] <;> fun_prop
  · exact continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_complexPoint_iff.mpr
      (.comp_hom (continuousAt_complexPoint_iff.mp continuousAt_id) _)

/-- Let `φ`, `ψ` be a chart at `0` of the complex points of `A`, with `φ 0 = 0` and `ψ` holomorphic
at `0`, and let `e` be a homomorphism from `ℂᵈ` with `φ ∘ e` analytic at `0` and `ψ ∘ φ ∘ e = e`
near `0`. Then `e` is a holomorphic family of points at `0`. -/
private lemma holomorphicAt_of_analyticAt_chart_comp [IsAbelianScheme A]
    {φ : ComplexPoint A → Fin d → ℂ} {ψ : (Fin d → ℂ) → ComplexPoint A} (hφ0 : φ 0 = 0)
    (hψ_hol : HolomorphicAt (fun z : Fin d → ℂ ↦ (ψ z).left) 0)
    (e : (Fin d → ℂ) →+ ComplexPoint A) (he_an : AnalyticAt ℂ (φ ∘ e) 0)
    (he_near : ψ ∘ φ ∘ e =ᶠ[𝓝 0] e) :
    HolomorphicAt (fun z : Fin d → ℂ ↦ (e z).left) 0 := by
  have hψ_hol_at : HolomorphicAt (fun w ↦ (ψ w).left) ((φ ∘ e) 0) := by simpa [hφ0] using hψ_hol
  have h_comp : HolomorphicAt (fun z ↦ (ψ (φ (e z))).left) 0 :=
    .comp (φ := fun w ↦ (ψ w).left) hψ_hol_at he_an
  intro U f hf hU
  replace he_near : ∀ᶠ z in 𝓝 0, ψ (φ (e z)) = e z := he_near
  have hU_comp : LandsIn (ψ (φ (e 0))).left U := by simpa only [he_near.self_of_nhds] using hU
  obtain ⟨h_in, h_an⟩ : (∀ᶠ z in 𝓝 0, LandsIn (ψ (φ (e z))).left U) ∧
      AnalyticAt ℂ (fun z ↦ f (CommRingCat.of ℂ) (ψ (φ (e z))).left) 0 :=
    h_comp hf hU_comp
  have h_lands_e : ∀ᶠ z in 𝓝 0, LandsIn (e z).left U := by
    filter_upwards [h_in, he_near] with z hz_in hz_eq
    rwa [hz_eq] at hz_in
  exact ⟨h_lands_e, h_an.congr (he_near.mono fun z hz ↦ by simp only [hz])⟩

/-- An additive homomorphism `e` into the complex points of an abelian variety `A` whose image has
finite index is surjective. -/
private lemma surjective_of_finiteIndex_range [IsAbelianScheme A] {V : Type*} [AddCommGroup V]
    (e : V →+ ComplexPoint A) (h_index : e.range.FiniteIndex) : Function.Surjective e := by
  intro y
  -- Multiplication by the index `m ≠ 0` of the image is surjective, so `y` lifts to a complex
  -- point `x`; then `y = m • x` lies in the image.
  obtain ⟨x, hx⟩ :
      ∃ x : Spec (CommRingCat.of ℂ) ⟶ A.left, x ≫ (e.range.index • 𝟙 A).left = y.left :=
    (Scheme.Hom.exists_comp_eq_iff_mem_range _ _).2
      ((IsAbelianScheme.nsmul_surjective _ h_index.index_ne_zero).surj _)
  have hxy : homMk x (by simp [← y.w, ← hx]) ≫ (e.range.index • 𝟙 A) = y := OverMorphism.ext hx
  rw [← hxy]
  simpa [comp_nsmul] using e.range.nsmul_index_mem _

/-- An additive homomorphism `e : (Fin d → ℂ) →+ ComplexPoint A` that is holomorphic at `0` and has
identity derivative at `0` in a holomorphic chart `φ` around `0` is a holomorphic immersion at
every point `z`. -/
private lemma isHolomorphicImmersionAt_of_holomorphicAt_zero [IsAbelianScheme A]
    {φ : ComplexPoint A → Fin d → ℂ}
    (h_chart : ∀ {W : Type} [FinComplexSpace W] {γ : W → ComplexPoint A} {w : W},
      γ w = 0 → HolomorphicAt (fun p ↦ (γ p).left) w →
      AnalyticAt ℂ (φ ∘ γ) w ∧ ∀ v : W, IsFirstOrderConst (fun p ↦ (γ p).left) w v →
        fderiv ℂ (φ ∘ γ) w v = 0)
    (e : (Fin d → ℂ) →+ ComplexPoint A) (he_hol : HolomorphicAt (fun z ↦ (e z).left) 0)
    (he_deriv : HasFDerivAt (φ ∘ e) (.id ℂ _) 0) (z : Fin d → ℂ) :
    IsHolomorphicImmersionAt (fun w ↦ (e w).left) z := by
  -- Its shift `w ↦ e (-z + w)` is holomorphic at `z`.
  have h_shift : HolomorphicAt (fun w ↦ (e (-z + w)).left) z := by
    have he_hol_at : HolomorphicAt (fun w ↦ (e w).left) (-z + z) := by simpa using he_hol
    exact .comp (φ := fun w ↦ (e w).left) he_hol_at (by fun_prop)
  refine ⟨?_, fun v hv ↦ ?_⟩
  · -- Holomorphic at `z`: `e w` is the translate of `e (-z + w)` by `e z`.
    simpa [← comp_left, comp_translation] using h_shift.comp_hom (translation (e z)).left
  · -- Immersive at `z`: the translate `w ↦ e (-z + w)` by `-e z` is still constant to first order
    -- in the direction `v`, and in the chart it has derivative `1` at `z`.
    have h_still : IsFirstOrderConst (fun w ↦ (e (-z + w)).left) z v := by
      simpa [IsFirstOrderConst, ← comp_left, add_comm, comp_translation] using
        hv.comp_hom (translation (-e z)).left
    have he_deriv_at : HasFDerivAt (φ ∘ e) (.id ℂ _) (-z + z) := by simpa using he_deriv
    have h_deriv : HasFDerivAt (φ ∘ fun w ↦ e (-z + w)) (.id ℂ _) z :=
      (hasFDerivAt_comp_add_left (f := φ ∘ e) _).mpr he_deriv_at
    have h_zero : fderiv ℂ (φ ∘ fun w ↦ e (-z + w)) z v = 0 :=
      (h_chart (γ := fun w ↦ e (-z + w)) (w := z) (by simp) h_shift).right v h_still
    rw [h_deriv.fderiv] at h_zero
    simpa using h_zero

/-- Uniformisation: an abelian variety A over ℂ, smooth of relative dimension d and embedded in
projective space by a linear system N, admits a uniformisation ℂ^d/L ≅ A(ℂ), with L a lattice in
ℂ^d.

References: [Milne, *Abelian Varieties* (Chapter I, Proposition 2.1, p. 11)][milne2008av];
[Milne, *Introduction to Shimura Varieties*
(§6, Complex abelian varieties, p. 73)][milne2017svi]. -/
lemma LineBundle.IsProjEmbedding.nonempty_uniformisation [IsAbelianScheme A]
    (hN : N.IsProjEmbedding A.hom) (hd : SmoothOfRelativeDimension d A.hom) :
    Nonempty (Uniformisation A (Fin d → ℂ)) := by
  -- `A(ℂ)` is a compact commutative topological group with a holomorphic chart at `0` in which
  -- addition is analytic, so it has an exponential map `e` (`exists_lie_exponential`). It remains
  -- to see that `e` is onto, holomorphic and immersive; translations carry the last two from `0` to
  -- any point.
  obtain ⟨φ, ψ, hφ0, hψφ, hφψ, hψ_hol, h_chart⟩ := exists_holomorphic_chart hd 0
  -- Addition and negation are morphisms of schemes, hence continuous on complex points.
  have h_group : IsTopologicalAddGroup (ComplexPoint A) := isTopologicalAddGroup_complexPoint hN
  have h_compact : CompactSpace (ComplexPoint A) := hN.compactSpace_complexPoint
  have hψ_cont : ContinuousAt ψ 0 := continuousAt_complexPoint_iff.mpr fun U f hf hU ↦
    (hψ_hol hf hU).imp_right AnalyticAt.continuousAt
  have hψ0 : ψ 0 = 0 := by simpa [hφ0] using hψφ.self_of_nhds.left
  -- Addition read in the chart is analytic: it is a holomorphic family of points through `0`.
  have h_fst : HolomorphicAt (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ (ψ p.1).left) 0 :=
    .comp (φ := fun w ↦ (ψ w).left) hψ_hol analyticAt_fst
  have h_snd : HolomorphicAt (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ (ψ p.2).left) 0 :=
    .comp (φ := fun w ↦ (ψ w).left) hψ_hol analyticAt_snd
  have h_add_hol : HolomorphicAt (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ (ψ p.1 + ψ p.2).left) 0 :=
    (HasGermAt.lift hN h_fst h_snd).comp_hom _
  have h_add : AnalyticAt ℂ (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ φ (ψ p.1 + ψ p.2)) 0 :=
    (h_chart (γ := fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ ψ p.1 + ψ p.2) (w := 0) (by simp [hψ0])
      h_add_hol).left
  -- `e` has a lattice as kernel and image of finite index, `φ ∘ e` is analytic at `0` with
  -- derivative `1`, and homomorphisms differentiable in the chart factor linearly through `e`.
  obtain ⟨e, h_lat, he_near, he_an, he_deriv, h_index, h_univ⟩ :=
    exists_lie_exponential hφ0 (hψφ.mono fun _ ↦ And.left) (hψφ.mono fun _ ↦ And.right) hφψ hψ_cont
      h_add
  -- Near `0` we have `e = ψ ∘ (φ ∘ e)`, so `e` is a holomorphic family of points at `0`.
  have he_hol : HolomorphicAt (fun z ↦ (e z).left) 0 :=
    holomorphicAt_of_analyticAt_chart_comp hφ0 hψ_hol e he_an he_near
  refine ⟨{ expMap := e
            lattice := e.ker.toIntSubmodule
            surjective := surjective_of_finiteIndex_range e h_index
            eq_zero_iff := fun z ↦ by tauto
            immersive := isHolomorphicImmersionAt_of_holomorphicAt_zero h_chart e he_hol he_deriv
            universal := fun γ hγ ↦ ?_ }⟩
  -- Universal: a homomorphism holomorphic at `0` is continuous, and differentiable in the chart.
  exact h_univ γ (continuousAt_complexPoint_iff.mpr fun U f hf hU ↦
    (hγ hf hU).imp_right AnalyticAt.continuousAt) (h_chart γ.map_zero hγ).left.differentiableAt

end New
