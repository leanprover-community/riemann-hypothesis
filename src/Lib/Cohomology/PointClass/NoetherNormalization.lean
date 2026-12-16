module

public import Aesop.BuiltinRules
import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.NoetherNormalization.AffineChart
import TauCeti.RingTheory.NoetherNormalization.Cone.Basic
import TauCeti.RingTheory.NoetherNormalization.GaloisClosure
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Lib.General.Geometry.ProjectiveSpace
public import Lib.General.Geometry.EtaleCharts
import Lib.General.Algebra.ValuativeIntegrality
import Lib.General.Geometry.PointsOfProperSchemes

/-!
# Projective Noether normalisation and homogeneous coordinates of embedded points

Let k be a field. For a tuple `g : ι → L`, `New.Variety.CutsOutLocus.IsHomogeneousSolution k g w`
says that every homogeneous polynomial over k that vanishes at g also vanishes at w. The file proves
projective Noether normalisation by linear forms in characteristic zero and constructs its Galois
closure.

## Main definitions and results

* `New.Variety.CutsOutLocus.IsNoetherNormalization Λ g`: the linear forms `Λ₀, …, Λ_d` are a Noether
  normalisation of the cone, that is, their values at `g` are independent and the cone is integral
  over them.
* `New.Variety.CutsOutLocus.exists_isNoetherNormalization`: such forms exist for a non-zero finite
  tuple `g` over a field `k` of characteristic zero.
* `New.Variety.CutsOutLocus.IsNoetherNormalization.GaloisClosure`,
  `New.Variety.CutsOutLocus.IsNoetherNormalization.nonempty_galoisClosure`: the Galois closure of
  the normalisation, a finite algebra `B` over `k[X₀, …, X_d]` with points `b σ` of the cone,
  indexed by a finite group.
* `New.Variety.IsCoordsWithUnit.exists_universal_chart`,
  `New.Variety.IsCoordsWithUnit.exists_mem_open_of_isUnit`: a point ξ over a field F with
  coordinates g spreads out and specialises to the vectors w with w i (resp. aeval w b) a unit that
  satisfy the homogeneous relations of g.
* `New.Variety.IsCoordsWithUnit.exists_app_eq_algebraMap_of_isHomogeneousSolution`: over an
  algebraically closed k, a global function takes one constant value on all such specialisations.

Notions from other files:
* `New.LineBundle.IsHomogeneousCoords`: v is a vector of homogeneous coordinates of the point t for
  L: t lands in U_j exactly when v_j is a unit, and then g_jk(t) = v_k/v_j.
* `New.Variety.IsOpenSubfunctor`: V is an open subfunctor of X: each x ∈ X(A) has an ideal I of A
  such that, for φ: A → B, φ(x) ∈ V(B) iff φ(I)B = B.

## Relation to the literature

Known; see `Lib.Cohomology.PointClass.LinearIndependence` for sources.
-/

@[expose] public section

/-!
## Noether normalisation of a cone by linear forms

Noether normalisation is stated for coordinate vectors instead of varieties. A tuple `g : ι → L`
stands for the cone cut out by the homogeneous polynomials over `k` that vanish at `g`.
-/

section NoetherNormalization

open MvPolynomial Function RingHom

namespace New.Variety.CutsOutLocus

section

variable {k ι A B C : Type} [CommSemiring k] [CommSemiring A] [Algebra k A]
  {u : A} [CommSemiring B] [Algebra k B] [CommSemiring C] [Algebra k C] {g : ι → B} {v : ι → A}
  {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1) {F : MvPolynomial ι k} (φ : A →ₐ[k] C)

/-! ### The cone of a coordinate vector -/

variable (k g v) in
/-- The point `v` lies on the cone of `g`: every homogeneous polynomial over `k` that vanishes at
`g` vanishes at `v`. The two tuples may have entries in different `k`-algebras. -/
def IsHomogeneousSolution : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃F : MvPolynomial ι k⦄, F.IsHomogeneous n → F.aeval g = 0 → F.aeval v = 0

/-- The tuple of values of the polynomials `Λ j` at `v`. -/
noncomputable abbrev evalForms (v : ι → A) (j : Fin (d + 1)) : A := ((Λ j).val.aeval v : A)

/-- If `χ` kills the kernel of `φ` and `φ ∘ v` lies on the cone of `g`, then so does `χ ∘ v`. -/
lemma IsHomogeneousSolution.of_ker {D : Type} [CommSemiring D] [Algebra k D] (χ : A →ₐ[k] D)
    (h_ker : ∀ r : A, φ r = 0 → χ r = 0) (h_sol : IsHomogeneousSolution k g (φ ∘ v)) :
    IsHomogeneousSolution k g (χ ∘ v) := fun _ F hF h_g ↦
  -- `F (χ ∘ v) = χ (F v)`, and `φ (F v) = F (φ ∘ v) = 0`
  (comp_aeval_apply v χ F).symm.trans (h_ker _ ((comp_aeval_apply v φ F).trans (h_sol hF h_g)))

lemma IsHomogeneousSolution.map : IsHomogeneousSolution k g v → IsHomogeneousSolution k g (φ ∘ v) :=
  of_ker 1 φ (by simp)

lemma IsHomogeneousSolution.smul (u : C) (h : IsHomogeneousSolution k g v) :
    IsHomogeneousSolution k g (u • φ ∘ v) := by
  intro n F hF h_g
  have h_map : aeval (φ ∘ v) F = 0 := h.map φ hF h_g
  rw [hF.aeval_smul_of_algebra, h_map, smul_zero]

@[simp]
lemma evalForms_map (v : ι → A) : evalForms Λ (φ ∘ v) = φ ∘ evalForms Λ v := by
  simp [comp_aeval_apply, comp_def]

@[simp]
lemma evalForms_smul : evalForms Λ (u • v) = u • evalForms Λ v := by
  simp [funext_iff, IsHomogeneous.aeval_smul_of_algebra (Λ _).prop]

lemma IsHomogeneousSolution.refl : IsHomogeneousSolution k v v := by tauto

end

variable {k L ι A C : Type} [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A]
  [CommRing C] [Algebra k C] {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
  (φ : A →ₐ[k] C) (ψ : A →ₐ[k] L)

/-! ### Noether normalisation -/

/-- Λ is a Noether normalisation of g: the Λ_0, …, Λ_d are linear forms, the values Λ_j(g) have no
non-zero homogeneous relation, and every field-valued point v of the cone of g is integral over
any image of a `k`-algebra that contains the values Λ_j(v). -/
def IsNoetherNormalization (g : ι → L) : Prop :=
  -- the values of the forms `Λ j` at `g` satisfy no non-zero homogeneous relation over `k`
  IsHomogeneousSolution k (evalForms Λ g) (X (R := k)) ∧
  -- a solution `v` of the homogeneous equations of `g` is integral over every ring `R` whose
  -- image contains the values of `Λ` at `v`
  ∀ {K R : Type} [Field K] [Algebra k K] [CommRing R] [Algebra k R] (φ : R →ₐ[k] K)
      (p : Fin (d + 1) → R) (v : ι → K),
    IsHomogeneousSolution k g v → evalForms Λ v = φ ∘ p → ∀ i : ι,
    φ.IsIntegralElem (v i)

/-- Let `φ : A → C` be integral and `ψ : A → L` a map to an algebraically closed field whose
kernel contains that of `φ`. Then `ψ = χ ∘ φ` for some map `χ : C → L` of `k`-algebras. -/
lemma exists_algHom_comp_eq_of_integral [IsAlgClosed L] (hφ_int : φ.IsIntegral)
    (h_ker : ker (φ : A →+* C) ≤ ker (ψ : A →+* L)) :
    ∃ χ : C →ₐ[k] L, χ.comp φ = ψ :=
  φ.exists_algHom_comp_eq_of_isIntegral ψ hφ_int h_ker

variable {Λ} {g : ι → L}

/-- Noether normalisation. Let `g` be a non-zero tuple, indexed by a finite type `ι`, in a field `L`
over a field `k` of characteristic zero. Then there are linear forms `Λ₀, …, Λ_d` over `k` with
`Λ₀(g) ≠ 0` that form a Noether normalisation of `u • g` for every unit `u` of `L`. This means the
values `Λ_j(u • g)` satisfy no non-zero homogeneous polynomial relation over `k`, and every
field-valued point `v` on the cone of `u • g` is integral over any image of a `k`-algebra that
contains the values `Λ_j(v)`. -/
lemma exists_isNoetherNormalization [CharZero k] [Finite ι] (hg : g ≠ 0) :
    ∃ (d : ℕ) (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1),
      evalForms Λ g 0 ≠ 0 ∧ ∀ u : Lˣ, IsNoetherNormalization (k := k) (d := d) Λ (u • g) := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨d, Λ, h0, hΛ⟩ := TauCeti.exists_isNoetherNormalization_of_charZero.{0} (k := k) hg
  let Λ' : Fin (d + 1) → homogeneousSubmodule ι k 1 := fun j ↦
    ⟨∑ i, Λ j i • X i, Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (isHomogeneous_X k i)⟩
  have heval {A : Type} [CommRing A] [Algebra k A] (v : ι → A) :
      evalForms Λ' v = fun j ↦ ∑ i, Λ j i • v i := by
    ext j
    simp [evalForms, Λ']
  refine ⟨d, Λ', (congrFun (heval g) 0).symm ▸ h0, fun u ↦ ?_⟩
  have hΛu := hΛ u u.ne_zero
  refine ⟨fun n P hP h ↦ ?_, fun {K R} _ _ _ _ φ p v hv hval i ↦ ?_⟩
  · rw [aeval_X_left_apply]
    exact (TauCeti.isNoetherNormalization_iff.mp hΛu).1 P n hP (by rwa [← Units.smul_def, ← heval])
  · algebraize [φ.toRingHom]
    have : IsScalarTower k R K := .of_algebraMap_eq' φ.comp_algebraMap.symm
    exact hΛu.isIntegral_of_mem_range
      (TauCeti.liesOnCone_iff.mpr fun _ _ hP h ↦ hv hP h)
      (fun j ↦ ⟨p j, (congrFun hval j).symm.trans (congrFun (heval v) j)⟩) i

/-- The coefficient matrix of a family of degree-`1` homogeneous forms. -/
private noncomputable def formCoeffs (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
    (j : Fin (d + 1)) (i : ι) : k :=
  (Λ j).val.coeff (Finsupp.single i 1)

/-- Each degree-`1` homogeneous form evaluates as the linear combination given by `formCoeffs`. -/
private lemma evalForms_eq_sum [Fintype ι] {A : Type} [CommSemiring A] [Algebra k A]
    (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1) (v : ι → A) (j : Fin (d + 1)) :
    evalForms Λ v j = ∑ i, formCoeffs Λ j i • v i := by
  have h : (Λ j).val = ∑ i, formCoeffs Λ j i • X i :=
    (homogeneousComponent_eq_self ((mem_homogeneousSubmodule 1 _).mp (Λ j).prop)).symm.trans
      (homogeneousComponent_one_eq_sum (Λ j).val)
  simp [evalForms, h]

/-- Every `IsNoetherNormalization` induces Tau Ceti's coefficient-matrix Noether normalisation. -/
private lemma IsNoetherNormalization.toTauCeti [Fintype ι] (hΛ : IsNoetherNormalization Λ g) :
    TauCeti.IsNoetherNormalization.{0} k (formCoeffs Λ) g := by
  refine TauCeti.isNoetherNormalization_iff.mpr ⟨fun P n hP h ↦ ?_, fun K _ _ v hv S hS i ↦ ?_⟩
  · rw [← aeval_X_left_apply P]
    refine hΛ.1 hP ?_
    rwa [funext (evalForms_eq_sum Λ g)]
  · exact hΛ.2 S.val (fun j ↦ ⟨∑ l, formCoeffs Λ j l • v l, hS j⟩) v
      (fun _ _ hP h0 ↦ TauCeti.liesOnCone_iff.mp hv _ _ hP h0) (funext (evalForms_eq_sum Λ v)) i

variable [CharZero k] [Finite ι]

/-- The Galois closure of a Noether normalisation `Λ` of a finite tuple `g`: a finite group `G`, a
finite injective map `f : k[X₀, …, X_d] → B` of `k`-algebras and tuples `b σ` over `B`, `σ ∈ G`, on
the cone of `g`, that `Λ` takes to the variables and that `G` permutes up to proportionality. -/
structure IsNoetherNormalization.GaloisClosure (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
    (g : ι → L) where
  /-- The finite group that permutes the tuples `b σ`. -/
  G : GrpCat.{0}
  /-- The algebra over `k[X₀, …, X_d]` in which the tuples lie. -/
  B : CommAlgCat k
  /-- The group `G` is finite. -/
  fintype : Fintype G
  /-- The map from `k[X₀, …, X_d]`. -/
  f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B
  /-- The tuples, indexed by `G`. -/
  b : G → ι → B
  /-- Each `b σ` lies on the cone of `g`. -/
  isHomogeneousSolution (σ : G) : IsHomogeneousSolution k g (b σ)
  /-- The forms `Λ` take each `b σ` to the variables: `Λ j (b σ) = f (X j)`. -/
  evalForms_eq (σ : G) : evalForms Λ (b σ) = f ∘ X
  /-- The map `f` is finite. -/
  finite : f.toRingHom.Finite
  /-- The map `f` is injective. -/
  injective : Injective f
  /-- If `φ`, `ψ` map `B` to an algebraically closed field and `ψ (f (X j)) = u φ (f (X j))` for
  all `j`, then for some `τ ∈ G`, `ψ (b σ) = u φ (b (τ σ))` for all `σ`. -/
  exists_shift {K : Type} [Field K] [IsAlgClosed K] [Algebra k K] (φ ψ : B →ₐ[k] K) (u : K) :
    u • φ ∘ f ∘ X = ψ ∘ f ∘ X → ∃ τ : G, ∀ σ : G, ψ ∘ b σ = u • φ ∘ b (τ * σ)

/-- A Noether normalisation `Λ` of a finite tuple `g` with entries in a field `L`, over a field `k`
of characteristic zero, has a Galois closure
(`New.Variety.CutsOutLocus.IsNoetherNormalization.GaloisClosure`). -/
lemma IsNoetherNormalization.nonempty_galoisClosure (hΛ : IsNoetherNormalization Λ g) :
    Nonempty (IsNoetherNormalization.GaloisClosure Λ g) := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨gc⟩ := TauCeti.IsNoetherNormalization.nonempty_galoisClosure.{0, 0} hΛ.toTauCeti
  refine ⟨{
    G := .of gc.G, B := .of k gc.B, fintype := Fintype.ofFinite gc.G, f := gc.f, b := gc.b,
    isHomogeneousSolution := fun σ _ _ hF h0 ↦
      TauCeti.liesOnCone_iff.mp (gc.liesOnCone σ) _ _ hF h0,
    evalForms_eq := fun σ ↦ funext fun j ↦
      (evalForms_eq_sum Λ (gc.b σ) j).trans (gc.eval_forms σ j),
    finite := gc.finite, injective := gc.injective,
    exists_shift := fun φ ψ u hu ↦ by
      obtain ⟨τ, hτ⟩ := gc.exists_shift φ ψ u (congrFun hu)
      exact ⟨τ, fun σ ↦ funext (hτ σ)⟩ }⟩

/-- The Galois closure of a Noether normalisation `Λ` of a finite tuple `g` with entries in a field
`L`, over a field `k` of characteristic zero. There are a finite group `G`, a map of `k`-algebras
`f : k[X₀, …, X_d] → B` and tuples `b σ` over `B`, `σ ∈ G`, such that: (a) each `b σ` lies on the
cone of `g`, and `Λ j` takes the value `f (X j)` at it; (b) `f` is finite and injective; (c) if `φ`,
`ψ` map `B` to an algebraically closed field and `ψ (f (X j)) = u φ (f (X j))` for all `j`, then for
some `τ ∈ G` we have `ψ (b σ) = u φ (b (τ σ))` for all `σ`. -/
lemma IsNoetherNormalization.exists_galois_closure (hΛ : IsNoetherNormalization Λ g) :
    ∃ (G : GrpCat.{0}) (B : CommAlgCat k) (_ : Fintype G)
        (f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B)
        (b : G → ι → B),
      -- (a)
      (∀ σ : G, IsHomogeneousSolution k g (b σ) ∧ evalForms Λ (b σ) = f ∘ X) ∧
      -- (b)
      f.toRingHom.Finite ∧ Injective f ∧
      -- (c)
      ∀ {K : Type} [Field K] [IsAlgClosed K] [Algebra k K] (φ ψ : B →ₐ[k] K) (u : K),
        u • φ ∘ f ∘ X = ψ ∘ f ∘ X → ∃ τ : G, ∀ σ : G, ψ ∘ b σ = u • φ ∘ b (τ * σ) := by
  obtain ⟨⟨G, B, fintypeG, f, b, hb_hom, hb_lv, h_fin, h_inj, h_conj⟩⟩ :=
    hΛ.nonempty_galoisClosure
  exact ⟨G, B, fintypeG, f, b, fun σ ↦ ⟨hb_hom σ, hb_lv σ⟩, h_fin, h_inj, h_conj⟩

end New.Variety.CutsOutLocus

end NoetherNormalization

/-!
## Homogeneous coordinates of points of an embedded variety

Points of a scheme Y over Spec R with values in k-algebras A (`New.Variety.PointsIn`) are described
by homogeneous coordinates for a line bundle L that embeds Y (`New.LineBundle.IsProjEmbedding`,
finite index set ι).
-/

namespace New.Variety

open CategoryTheory Function AlgebraicGeometry MvPolynomial CutsOutLocus CommAlgCat ProjSpace Ideal
  Over Category

variable {k ι : Type} {F : Type} [Field k]
  {R : CommRingCat} [Algebra R.carrier k] {Y : Over (Spec R)}
  (L : LineBundle Y.left ι) {A B : CommAlg k} (x x' : PointsIn Y A)
  (v : ι → A) [Field F] [Algebra k F] [hL : Fact (L.IsProjEmbedding Y.hom)]

/-- The vector v in A^ι is a vector of homogeneous coordinates, for L, of the A-point x of Y,
and some coordinate v_i is a unit. -/
abbrev IsCoordsWithUnit : Prop := L.IsHomogeneousCoords x.down.left v ∧ ∃ i : ι, IsUnit (v i)

/-- If étale charts of dimension d cover Y (`IsChartCovered`), a point x over a field comes, along
some κ, from the universal point of such a chart that has coordinates with a unit entry. -/
lemma IsCoordsWithUnit.exists_chart_coords (hK : IsField A) {d : ℕ}
    [IsChartCovered d (algPointsOf k R Y)] :
    ∃ (c : EtaleChart d (algPointsOf k R Y)) (κ : c.coordRing ⟶ A) (w : ι → c.coordRing),
      PointsIn.map κ c.point = x ∧ IsCoordsWithUnit L c.point w := by
  -- `x` lands in some `L.opens i`. Shrink a chart around `x` into that open set; there the
  -- functions `L.transition i j` are homogeneous coordinates whose `i`-th entry is a unit.
  let fieldA : Field A := hK.toField
  obtain ⟨i, hi⟩ : ∃ i : ι, LandsIn x.down.left (L.opens i) := L.exists_landsIn x.down.left
  -- The points that land in `L.opens i` form an open subfunctor `U`, which contains `x`.
  let U : Subfunctor (algPointsOf k R Y) :=
    ⟨fun _ ↦ {y | LandsIn y.down.left (L.opens i)}, by tauto⟩
  -- Along `ψ : A ⟶ B` the point `PointsIn.map ψ y` is `Spec ψ` followed by `y`.
  have h_map_left : ∀ (A B : CommAlg k) (ψ : A ⟶ B) (y : PointsIn Y A),
      (PointsIn.map ψ y).down.left = specMap ψ.hom ≫ y.down.left := by tauto
  have hU : IsOpenSubfunctor U :=
    isOpenSubfunctor_of_landsIn (fun y ↦ y.down.left) h_map_left U fun _ _ ↦ .rfl
  obtain ⟨c, ⟨κ, hκ⟩, hc⟩ := hU.exists_mem_locus_and_point_mem hK hi
  have h_coords : L.IsHomogeneousCoords c.point.down.left
      (fun j : ι ↦ L.transition i j _ c.point.down.left) :=
    hL.out.isLinearSystem.isHomogeneousCoords_transition hc
  exact ⟨c, _, fun j ↦ L.transition i j _ c.point.down.left, hκ, h_coords, i,
    L.isUnit_transition hc hc⟩

variable {L x x' v} {ξ : PointsIn Y (of k F)} {g : ι → of k F} {i : ι}

omit [Fact (L.IsProjEmbedding Y.hom)] in
/-- Two vectors of coordinates with a unit entry of the same point `x` differ by a unit of `A`. -/
lemma IsCoordsWithUnit.exists_unit_smul_eq {w : ι → A} (hv : IsCoordsWithUnit L x v)
    (hw : IsCoordsWithUnit L x w) :
    ∃ u : Aˣ, u • v = w := by
  -- The unit is `w i / v i`, for a coordinate `v i` that is a unit; `w i` is a unit too, as `x`
  -- lands in `L.opens i`.
  obtain ⟨hv_coords, i, hvi⟩ := hv
  obtain ⟨hv_lands_iff, hv_transition⟩ := hv_coords i
  obtain ⟨hw_lands_iff, hw_transition⟩ := hw.left i
  have hwi : IsUnit (w i) := hw_lands_iff.mp (hv_lands_iff.mpr hvi)
  refine ⟨(hvi.ringInverse.mul hwi).unit, funext fun j ↦ ?_⟩
  -- Both `v j / v i` and `w j / w i` are the value of the chart function `L.transition i j` at `x`.
  have h_chart : v j * Ring.inverse (v i) = w j * Ring.inverse (w i) :=
    (hv_transition j hvi).symm.trans (hw_transition j hwi)
  calc Ring.inverse (v i) * w i * v j = v j * Ring.inverse (v i) * w i := by ring
    _ = w j := by rw [h_chart, Ring.inverse_mul_cancel_right _ _ hwi]

/-- If `v` is a vector of coordinates with a unit entry of `x`, `φ : A ⟶ B` is a map of
`k`-algebras and `u` is a unit of `B`, then `u • φ ∘ v` is a vector of coordinates with a unit entry
of the image of `x` under `φ`. -/
lemma IsCoordsWithUnit.map_unit_smul (hv : IsCoordsWithUnit L x v) (φ : A ⟶ B) (u : Bˣ) :
    IsCoordsWithUnit L (x.map φ) (u • φ ∘ v) := by
  obtain ⟨h_lifts, i, hi⟩ := hv
  -- the coordinates map along `φ` and scale by `u`; the entry `i` stays a unit
  have h_coords : L.IsHomogeneousCoords (x.map φ).down.left (u • φ ∘ v) :=
    (h_lifts.map hL.out.isLinearSystem hi _).smul u.isUnit
  exact ⟨h_coords, i, u.isUnit.mul (hi.map φ.hom)⟩

lemma IsCoordsWithUnit.comp (h : IsCoordsWithUnit L x v) (φ : A ⟶ B) :
    IsCoordsWithUnit L (x.map φ) (φ ∘ v) := by
  simpa using h.map_unit_smul φ 1

/-- Two `A`-points of `Y` with the same vector `v` of coordinates with a unit entry are equal. -/
lemma IsCoordsWithUnit.ext (h : IsCoordsWithUnit L x v) (H : IsCoordsWithUnit L x' v) :
    x = x' := by
  -- `L` is an embedding: two points over the base with the same coordinates agree.
  obtain ⟨hx_coords, i, hvi⟩ := h
  obtain ⟨hx'_coords, -⟩ := H
  have h_base : x.down.left ≫ Y.hom = x'.down.left ≫ Y.hom :=
    (Over.w x.down).trans (Over.w x'.down).symm
  have h_lands : LandsIn x.down.left (L.opens i) := ((hx_coords i).left).mpr hvi
  have h_left : x.down.left = x'.down.left :=
    hL.out.eq_of_isHomogeneousCoords h_base hx_coords hx'_coords ⟨i, h_lands⟩
  exact ULift.down_injective (OverMorphism.ext h_left)

/-! ### Points over a field: descent, spreading out and specialisation -/

variable [Finite ι]

/-- The morphism of affine schemes induced by a `k`-algebra homomorphism `φ : A ⟶ of k F`. -/
private noncomputable abbrev specOfAlgHom (φ : A ⟶ of k F) :
    Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom φ.hom.toRingHom)

/-- If `ξ` is an `F`-point of `Y` with homogeneous coordinates `g` via a morphism
`j : Y.left ⟶ ProjSpace ι ⨯ Spec R` over `Spec R`, and `t` is an `A`-point of
`ProjSpace ι ⨯ Spec R` over `Spec R` with homogeneous coordinates `v` (with unit entry `v i`),
then `g i • φ ∘ v = g` with `g i` a unit implies `ξ.down.left ≫ j = specOfAlgHom φ ≫ t`. -/
private lemma comp_eq_specMap_comp_of_isHomogeneousCoords
    {j : Y.left ⟶ ProjSpace ι ⨯ Spec R} (hj : j ≫ Limits.prod.snd = Y.hom)
    (hξ : (((hyperplaneBundle ι).pull Limits.prod.fst).pull j).IsHomogeneousCoords ξ.down.left g)
    (φ : A ⟶ of k F) {t : Spec (CommRingCat.of A) ⟶ ProjSpace ι ⨯ Spec R}
    (ht_over : t ≫ Limits.prod.snd = (Opposite.unop ((specAlg k R).obj A)).hom)
    (ht : ((hyperplaneBundle ι).pull Limits.prod.fst).IsHomogeneousCoords t v)
    (hv : IsUnit (v i)) (hgi_unit : IsUnit (g i)) (h_coord : g i • φ ∘ v = g) :
    ξ.down.left ≫ j = specOfAlgHom φ ≫ t := by
  have h_coords_image : LineBundle.IsHomogeneousCoords ((hyperplaneBundle ι).pull Limits.prod.fst)
      (specOfAlgHom φ ≫ t) g :=
    h_coord ▸ (ht.map (isLinearSystem_hyperplaneBundle.pull _) hv _).smul hgi_unit
  refine isProjEmbedding_projSpace.eq_of_isHomogeneousCoords ?_ hξ h_coords_image
    (LineBundle.exists_landsIn _ _)
  let u := ((specAlg k R).map φ).unop
  change (ξ.down.left ≫ j) ≫ Limits.prod.snd = (u.left ≫ t) ≫ Limits.prod.snd
  calc
    _ = ξ.down.left ≫ Y.hom :=
      (assoc ..).trans (congrArg (ξ.down.left ≫ ·) hj)
    _ = u.left ≫ (t ≫ Limits.prod.snd) :=
      ξ.down.w.trans (u.w.symm.trans (congrArg (u.left ≫ ·) ht_over).symm)
    _ = _ := (assoc ..).symm

/-- Descent. Let ξ be a point over a field F with coordinates g, and φ : A → F injective. If
g = g_i φ(v) for a vector v over A, then ξ comes from a point over A with coordinates v. -/
lemma IsCoordsWithUnit.exists_descend_of_injective (hξ : IsCoordsWithUnit L ξ g) (φ : A ⟶ of k F)
    (φ_inj : Function.Injective φ) (h_coord : g i • φ ∘ v = g) :
    ∃ x : PointsIn Y A, IsCoordsWithUnit L x v ∧ ξ = x.map φ := by
  -- View `Y` as a closed subscheme of projective space. The vector `v` gives a point `t` of
  -- projective space over `A` with image `ξ` under `φ`; as `φ` is injective, `t` lies in `Y`.
  -- Some entry `g l = g i * φ (v l)` is a unit, so `g i` is a unit; then `g i * φ (v i) = g i`
  -- gives `v i = 1`.
  obtain ⟨l, hgl_unit⟩ : ∃ l : ι, IsUnit (g l) := hξ.right
  have hgi_unit : IsUnit (g i) := by
    rw [← congrFun h_coord l] at hgl_unit
    exact isUnit_of_mul_isUnit_left hgl_unit
  have hvi : v i = 1 :=
    (map_eq_one_iff _ φ_inj).mp (hgi_unit.mul_eq_left.mp (congrFun h_coord i))
  have hv : IsUnit (v i) := by simp [hvi]
  obtain ⟨j, _, hj, rfl⟩ := hL.out.exists_isClosedImmersion
  obtain ⟨t, ht_over, ht⟩ := exists_isHomogeneousCoords (Opposite.unop ((specAlg k R).obj A)).hom hv
  let q := specOfAlgHom φ
  -- `ξ` and the image of `t` both have coordinates `g` and lie over the same point of `Spec R`.
  have h_image : ξ.down.left ≫ j = q ≫ t :=
    comp_eq_specMap_comp_of_isHomogeneousCoords hj hξ.left φ ht_over ht hv hgi_unit h_coord
  -- Schematic dominance of `q` implies that `t` and `q ≫ t` have the same kernel ideal sheaf.
  have : IsSchemeTheoreticallyDominant q := (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr φ_inj
  have h_ker : j.ker ≤ t.ker := by
    rw [← q.ker_comp_of_isSchemeTheoreticallyDominant t, ← h_image]
    exact Scheme.Hom.le_ker_comp _ _
  obtain ⟨x, rfl⟩ : ∃ x : Spec (CommRingCat.of A) ⟶ Y.left, x ≫ j = t :=
    ⟨IsClosedImmersion.lift j t h_ker, IsClosedImmersion.lift_fac j t h_ker⟩
  -- `x` lies over `Spec R`, since `x ≫ j` does
  have h_x_over : x ≫ Y.hom = (Opposite.unop ((specAlg k R).obj A)).hom := by
    rw [← hj, ← Category.assoc]
    exact ht_over
  let y : PointsIn Y A := ⟨homMk x h_x_over⟩
  refine ⟨y, ⟨ht, i, hv⟩, ULift.down_injective (OverMorphism.ext ?_)⟩
  -- The two points have the same image under the closed immersion.
  apply (cancel_mono j).mp
  change ξ.down.left ≫ j = (q ≫ x) ≫ j
  rwa [Category.assoc]

/-- Spreading out. Let ξ be a point over a field F with coordinates g, and let v_i ≠ 0 for some v
satisfying the homogeneous relations of g. Then there are a k-algebra D, a point y over D, a map j :
D → F and polynomials G_d (d ∈ D) with two properties. (a) j is injective and ξ = j(y). (b) Let w
over a k-algebra C satisfy the homogeneous relations of g, with w_i a unit. Then some φ : D → C has
φ(d) associated to G_d(w) for all d, and φ(y) has coordinates w. -/
lemma IsCoordsWithUnit.exists_universal_chart (hξ : IsCoordsWithUnit L ξ g)
    (hv : CutsOutLocus.IsHomogeneousSolution k g v) (hvi : v i ≠ 0) :
    ∃ (D : CommAlgCat k) (y : PointsIn Y D), ∃ (j : D ⟶ of k F) (G : D → MvPolynomial ι k),
      -- (a)
      (Function.Injective j ∧ ξ = PointsIn.map j y) ∧
      -- (b)
      ∀ {C : CommAlgCat k} {w : ι → C},
        CutsOutLocus.IsHomogeneousSolution k g w →
        IsUnit (w i) →
        ∃ φ : D ⟶ C,
          (∀ d : D, Associated (aeval w (G d)) (φ d)) ∧ IsCoordsWithUnit L (y.map φ) w := by
  -- `D` is the affine chart `X i = 1` of the cone of `g`; its universal coordinates descend `ξ`
  -- along the injective specialisation to `g`, and specialise to every `w` on the cone with `w i`
  -- a unit.
  have hgi : IsUnit (g i) := Ne.isUnit fun h ↦
    hvi (aeval_X (R := k) v i ▸ hv (isHomogeneous_X k i) ((aeval_X (R := k) g i).trans h))
  let j₀ := TauCeti.ConeAffineChart.specialize (k := k) hgi (TauCeti.liesOnCone_refl g) hgi
  have hj_inj : Function.Injective j₀ := TauCeti.ConeAffineChart.specialize_self_injective hgi
  obtain ⟨y, hy, hξy⟩ := hξ.exists_descend_of_injective (ofHom j₀) hj_inj
    (v := TauCeti.ConeAffineChart.coord (k := k) g hgi)
    (TauCeti.ConeAffineChart.smul_specialize_coord hgi (TauCeti.liesOnCone_refl g) hgi)
  refine ⟨.of k (TauCeti.ConeAffineChart k g hgi), y, ofHom j₀,
    fun d ↦ d.out.homogenizeWith (X i) d.out.totalDegree, ⟨hj_inj, hξy⟩, fun {C} {w} hw u ↦ ?_⟩
  have hwc : TauCeti.LiesOnCone k g w := TauCeti.liesOnCone_iff.mpr fun _ _ hP h0 ↦ hw hP h0
  refine ⟨ofHom (TauCeti.ConeAffineChart.specialize hgi hwc u), fun d ↦ ?_, ?_⟩
  · conv_rhs => rw [← Quotient.out_eq d]
    exact TauCeti.ConeAffineChart.associated_aeval_homogenizeWith_X_mk hgi hwc u d.out
  · -- The image of `y` has coordinates `w i • specialize ∘ coord = w`.
    exact (TauCeti.ConeAffineChart.smul_specialize_coord hgi hwc u).subst
      (hy.map_unit_smul _ u.unit)

/-- Let `Y` be a scheme over `Spec R` with a line bundle `L` embedding it in projective space, and
let `k` be an algebraically closed `R`-algebra. Let `ξ` be an `F`-point of `Y` over a field `F ⊇ k`
with `L`-coordinates `g`, one of them a unit, and let `f` be a map from the functor `A ↦ Y(A)` on
`k`-algebras to the affine line. Then there is `c ∈ k` such that `f(x) = c` for every point
`x ∈ Y(A)` over a nonzero `k`-algebra `A` whose `L`-coordinates `v` have a unit entry and lie on the
cone of `g`, i.e. every homogeneous polynomial over `k` vanishing at `g` vanishes at `v`. -/
lemma IsCoordsWithUnit.exists_app_eq_algebraMap_of_isHomogeneousSolution
    (hξ : IsCoordsWithUnit L ξ g) [IsAlgClosed k] (f : algPointsOf k R Y ⟶ affineSpace k 1) :
    ∃ c : k, ∀ {A : CommAlg k} [Nontrivial A] {x : PointsIn Y A} {v : ι → A},
      IsCoordsWithUnit L x v →
      CutsOutLocus.IsHomogeneousSolution k g v → (f A x).down 0 = algebraMap k A c := by
  have h_nonempty : Nonempty ι := hξ.right.nonempty
  have h_f_map {A B : CommAlg k} (φ : A ⟶ B) (y : PointsIn Y A) :
      (f.app B (PointsIn.map φ y)).down 0 = φ ((f.app A y).down 0) :=
    congrArg (fun a ↦ a.down 0) (f.naturality_apply φ y)
  -- The value at `ξ` lies in every valuation ring `V` over `k`: dividing by the coordinate of
  -- largest valuation shows that `ξ` comes from a point over `V`. So it is integral over `k`.
  have h_integral : (algebraMap k F).IsIntegralElem ((f.app _ ξ).down 0) := by
    refine (RingHom.isIntegralElem_iff_forall_valuationSubring _ _).2 fun V hV ↦ ?_
    have h_max : ∃ i : ι, ∀ l : ι, ∃ x : V, x • g i = g l := Finite.exists_max (V.valuation ∘ g)
    choose i w hw using h_max
    -- the inclusion of `V`, as a subalgebra of `F`
    let toF : of k (⟨V.toSubsemiring, hV⟩ : Subalgebra k F) ⟶ of k F :=
      ofHom (Subalgebra.val ⟨V.toSubsemiring, hV⟩)
    have h_scaled : g i • ⇑toF ∘ w = g := funext fun l ↦ (mul_comm _ _).trans (hw l)
    obtain ⟨y, -, rfl⟩ := hξ.exists_descend_of_injective toF Subtype.val_injective h_scaled
    rw [h_f_map]
    exact Subtype.prop _
  -- As `k` is algebraically closed, this value is a constant `c`.
  obtain ⟨c, hc⟩ : ∃ c, algebraMap k F c = (f.app _ ξ).down 0 :=
    IsAbsIntegrallyClosed.mem_range_of_isIntegralElem h_integral
  refine ⟨c, fun {A} _ {x v} hx hv ↦ ?_⟩
  -- Both `ξ` and `x` are images of one point `y` over `D`, and `j : D ⟶ F` is injective.
  obtain ⟨i, hvi⟩ : ∃ i : ι, IsUnit (v i) := hx.right
  obtain ⟨D, y, j, G, ⟨j_inj, rfl⟩, h_spec⟩ := hξ.exists_universal_chart hv hvi.ne_zero
  obtain ⟨φ, -, hφ⟩ := h_spec hv hvi
  have h_f_y : (f.app D y).down 0 = algebraMap k D c :=
    j_inj ((h_f_map j y).symm.trans <| hc.symm.trans (j.hom.commutes c).symm)
  rw [hx.ext hφ, h_f_map, h_f_y]
  exact φ.hom.commutes c

/-- Let ξ be a point over a field F with coordinates g, lying in an open subfunctor V. Some
polynomial b with b(g) ≠ 0 has the property: every w that satisfies the homogeneous relations
of g and makes b(w) a unit is a vector of coordinates of a point of V. -/
lemma IsCoordsWithUnit.exists_mem_open_of_isUnit (hξ : IsCoordsWithUnit L ξ g)
    {V : Subfunctor (algPointsOf k R Y)} (hV : IsOpenSubfunctor V) (hξV : ξ ∈ V (of k F)) :
    ∃ b : MvPolynomial ι k,
      aeval g b ≠ 0 ∧
      ∀ {C : CommAlg k} {w : ι → C},
        CutsOutLocus.IsHomogeneousSolution k g w →
        IsUnit (aeval w b) →
        ∃ z ∈ V C, IsCoordsWithUnit L z w := by
  -- Spread `ξ` out to a point `z` over a subalgebra `D` of `F`; openness of `V` gives `b ∈ D` whose
  -- invertibility forces the specialisations of `z` into `V`. Take the polynomial `G b * X i`.
  obtain ⟨i, hi⟩ : ∃ i : ι, IsUnit (g i) := hξ.right
  obtain ⟨D, z, -, G, -, h_spec⟩ := hξ.exists_universal_chart .refl hi.ne_zero
  -- `z` specialises to `ξ` itself along `φ₀`, so this specialisation lies in `V`
  obtain ⟨φ₀, hφ₀, h_gen⟩ := h_spec .refl hi
  have h_eq : z.map φ₀ = ξ := h_gen.ext hξ
  have hz : z.map φ₀ ∈ V.obj _ := by rwa [h_eq]
  obtain ⟨b, hb, h_open⟩ := hV.exists_basicOpen φ₀ z (Field.toIsField _) hz
  refine ⟨G b * X i, ?_, fun hw h_unit ↦ ?_⟩
  · have h_Gb : aeval g (G b) ≠ 0 := (hφ₀ b).ne_zero_iff.mpr hb
    simpa using mul_ne_zero h_Gb hi.ne_zero
  · rw [map_mul, aeval_X, IsUnit.mul_iff] at h_unit
    obtain ⟨h_Gb_unit, h_wi_unit⟩ := h_unit
    obtain ⟨φ, hφ, h_coord⟩ := h_spec hw h_wi_unit
    exact ⟨z.map φ, h_open _ φ ((hφ b).isUnit h_Gb_unit), h_coord⟩

end New.Variety
