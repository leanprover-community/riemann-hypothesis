module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
import TauCeti.Algebra.Category.CommAlgCat.HodgePair.UnivPoint
public import Lib.Cohomology.Hodge.CupProduct
public import Lib.General.Geometry.EtaleCharts

/-!
# Hodge cohomology on algebras with free modules; universal points of charts

This file makes the pairs (A, M) of a k-algebra A and a free module M = A^ι
(`New.Variety.HodgeTest`) into a category and defines Hodge cohomology on it. A morphism is a
k-algebra map a together with an a-semilinear map of the modules. A functor of points N on
k-algebras is evaluated on the square-zero extension A ⊕ M, which sees tangent vectors.

* `New.Variety.HodgeTest.sqZeroExt`, `New.Variety.exteriorAlg`: the functors (A, M) ↦ A ⊕ M
  and (A, M) ↦ ⋀_A M.
* `New.Variety.HodgeH`: Hodge cohomology, Ext^q from N(A ⊕ M) to ⋀_A M in functors on pairs, with
  pull-back `New.Variety.HodgeH.map`, scaling `New.Variety.HodgeH.scale` and base change
  `New.Variety.HodgeH.baseChange`.
* `New.Variety.HodgeTest.existsUnique_lift_away`: maps out of (A[1/g], A[1/g]^ι) are the maps
  out of (A, A^ι) that invert g.
* `New.Variety.EtaleChart.exists_univPoint`: for a chart with ring R and d étale coordinates,
  existence of the universal point through which (R, R^d) represents (A, M) ↦ Hom(R, A ⊕ M).

Notions from other files:
* `New.Variety.HodgeTest`: a pair (A, M) as above, given by A and a finite ordered index set ι.
* `New.Variety.moduleCoeff`: a functor F from C to k-modules, regarded as a functor to abelian
  groups, so that it can serve as the coefficients of cohomology.
* `New.Variety.Comparison`: a functor φ : C' ⥤ C with a map φ ⋙ F ⟶ F' of coefficients; its `pull`
  along α : N' ⟶ φ ⋙ N maps Ext^n(N, F) to Ext^n(N', F').
* `New.Variety.EtaleChart`: a chart of X: a k-algebra R with finitely many étale coordinates and a
  point y in X(R) that embeds Spec R as an open subfunctor.
* `New.Variety.pointMap`: the map h_A → Y corresponding to a point y of Y(A) by the Yoneda lemma;
  here h_A = `New.Variety.reprBy A` is the functor of maps out of A.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` for sources.
-/

@[expose] public section

noncomputable section

open CategoryTheory Functor Function Module ExteriorAlgebra TrivSqZeroExt CommAlgCat Pi
open TauCeti.CommAlgCat (HodgePair)

namespace New.Variety

variable {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [AddCommGroup M']
  [Module T M] [Module T' M'] {a : T →+* T'} (m : M →ₛₗ[a] M')

/-! ### Semilinear maps on exterior algebras -/

/-- For a ring map a: T → T' and an a-semilinear map m: M → M', the ring homomorphism ⋀_T M →
⋀_{T'} M' extending a and m. -/
def exteriorMap : ExteriorAlgebra T M →+* ExteriorAlgebra T' M' :=
  ExteriorAlgebra.semilinearMap m

/-- The map `exteriorMap m` sends the degree-one generator `ι x` to `ι (m x)`. -/
@[simp]
lemma exteriorMap_iota (x : M) : exteriorMap m (ι T x) = ι T' (m x) :=
  ExteriorAlgebra.semilinearMap_ι m x

/-- The map `exteriorMap m` is semilinear over `a`: it sends `r • x` to `a r • exteriorMap m x`. -/
@[simp]
lemma exteriorMap_smul (r : T) (x : ExteriorAlgebra T M) :
    exteriorMap m (r • x) = a r • exteriorMap m x :=
  ExteriorAlgebra.semilinearMap_smul m r x

/-- The map `exteriorMap m` sends the wedge `ιMulti v` of `d` vectors `v i` in `M` to the wedge of
their images `m (v i)`. -/
lemma exteriorMap_iotaMulti {d : ℕ} (v : Fin d → M) :
    exteriorMap m (ιMulti T d v) = ιMulti T' d (m ∘ v) :=
  ExteriorAlgebra.semilinearMap_ιMulti m d v

variable {k : Type} [CommRing k] (ι : Type) [Fintype ι] [LinearOrder ι]

/-- Pairs form a category: a morphism (A, A^ι) → (B, B^κ) is a pair f = ⟨f.1, f.2⟩ of a
k-algebra map f.1 : A → B and an f.1-semilinear map f.2 : A^ι → B^κ. -/
instance : Category (HodgeTest k) where
  Hom X Y :=
    Σ a : X.baseAlg ⟶ Y.baseAlg,
      (X.Index → X.baseAlg) →ₛₗ[(a.hom : X.baseAlg →+* Y.baseAlg)] Y.Index → Y.baseAlg
  id _ := ⟨𝟙 _, .id⟩
  comp f g := ⟨f.1 ≫ g.1, g.2.toAddHom.comp f.2.toAddHom,
    fun m x ↦ (congrArg g.2 (f.2.map_smulₛₗ m x)).trans (g.2.map_smulₛₗ _ _)⟩

/-- The semilinear map of a composite of morphisms of pairs is the composite of the semilinear
maps. -/
private lemma HodgeTest.comp_snd_apply {P Q R : HodgeTest k} (f : P ⟶ Q) (g : Q ⟶ R)
    (x : P.Index → P.baseAlg) : (f ≫ g).2 x = g.2 (f.2 x) := rfl

/-- View a Hodge test `(A, A^ι)` as Tau Ceti's `HodgePair`. -/
private def HodgeTest.toHodgePair : HodgeTest k ⥤ HodgePair k where
  obj X := ⟨X.baseAlg, X.Index⟩
  map f := ⟨f.1, f.2⟩

/-- View Tau Ceti's `HodgePair` as a `HodgeTest`. -/
private def HodgeTest.ofHodgePair : HodgePair k ⥤ HodgeTest k where
  obj X := ⟨X.baseAlg, X.Index⟩
  map f := ⟨f.alg, f.mod⟩

/-- Evaluating `(f.1 x.fst, f.2 x.snd)` agrees with Tau Ceti's `trivSqZeroExtMapAlgHom`. -/
private lemma HodgeTest.sqZeroExt_toFun_eq {X Y : HodgeTest k} (f : X ⟶ Y)
    (x : TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) :
    ((f.1 x.fst, f.2 x.snd) : TrivSqZeroExt Y.baseAlg (Y.Index → Y.baseAlg)) =
      f.1.hom.trivSqZeroExtMapAlgHom f.2 x :=
  TrivSqZeroExt.ext (AlgHom.fst_trivSqZeroExtMapAlgHom f.1.hom f.2 x).symm
    (AlgHom.snd_trivSqZeroExtMapAlgHom f.1.hom f.2 x).symm

/-! ### Functors on pairs: square-zero extension and exterior algebra -/

/-- For a finite set ι, the functor A ↦ (A, A^ι) from k-algebras to pairs; an algebra map acts
coordinatewise on A^ι. -/
abbrev HodgeTest.withIndex : CommAlg k ⥤ HodgeTest k where
  obj A := ⟨A, ι⟩
  map a := ⟨a, { toFun x := a ∘ x, map_add' := by simp, map_smul' := by aesop }⟩

variable {ι} {A B : CommAlg k} (f : A ⟶ B)

section

variable {α R S N : Type*} [Fintype α] [Semiring R] [Semiring S] [AddCommMonoid N] [Module S N]
  (g : R →+* S) (w : α → N)

/-- For a ring map `g : R →+* S` and vectors `w_i` in an `S`-module `N`, the `g`-semilinear map
`R^α → N`, `(r_i) ↦ Σ g(r_i) w_i`. -/
def semilinearOfBasis : (α → R) →ₛₗ[g] N :=
  ∑ i : α, LinearMap.toSpanSingleton S N (w i) ∘ₛₗ g.toSemilinearMap ∘ₛₗ LinearMap.proj i

/-- The map `semilinearOfBasis g w` sends the `i`-th standard basis vector to `w i`. -/
@[simp]
lemma semilinearOfBasis_single [DecidableEq α] (i : α) :
    semilinearOfBasis g w (single i 1) = w i := by
  simp [semilinearOfBasis, single_apply]

end

/-- The functor sending a pair (A, M) to the square-zero extension A ⊕ M, as a k-algebra. -/
def HodgeTest.sqZeroExt : HodgeTest k ⥤ CommAlg k where
  obj X := CommAlgCat.of k (TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg))
  map {_ _} f :=
    ofHom
      { toFun x := (f.1 x.fst, f.2 x.snd)
        map_one' := by rw [sqZeroExt_toFun_eq]; exact map_one _
        map_mul' x y := by simp only [sqZeroExt_toFun_eq, map_mul]
        map_zero' := by rw [sqZeroExt_toFun_eq]; exact map_zero _
        map_add' x y := by simp only [sqZeroExt_toFun_eq, _root_.map_add]
        commutes' r := by rw [sqZeroExt_toFun_eq]; exact AlgHom.commutes .. }

/-- The functor sending a pair (A, M) to the exterior algebra ⋀_A M, as a k-algebra. -/
def exteriorAlg : HodgeTest k ⥤ AlgCat k where
  obj X := AlgCat.of k (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))
  map f :=
    AlgCat.ofHom <|
      AlgHom.mk' (exteriorMap f.2) fun r x ↦ by
        simpa only [algebraMap_smul, RingHom.coe_coe, AlgHom.commutes] using
          exteriorMap_smul f.2 (algebraMap k _ r) x
  map_id _ := by
    apply AlgCat.hom_ext
    exact AlgHom.toRingHom_injective ExteriorAlgebra.semilinearMap_id
  map_comp {X Y Z} f g := by
    have : RingHomCompTriple (f.1.hom : X.baseAlg →+* Y.baseAlg)
        (g.1.hom : Y.baseAlg →+* Z.baseAlg) ((f.1 ≫ g.1).hom : X.baseAlg →+* Z.baseAlg) := ⟨rfl⟩
    apply AlgCat.hom_ext
    exact AlgHom.ext fun x ↦ ExteriorAlgebra.semilinearMap_comp_apply g.2 f.2 x

/-- The functor (A, M) ↦ ⋀_A M with values in abelian groups: the coefficient of Hodge
cohomology. -/
abbrev hodgeCoeff : AbFunctor (HodgeTest k) :=
  moduleCoeff (exteriorAlg ⋙ forget₂ (AlgCat k) (ModuleCat k))

open HodgeTest Comparison H
variable {N N' : AbFunctor (CommAlg k)} {q : ℕ} (t : k) {C : Type _} [Category C]
  {P Q : HodgeTest k}

/-- For a functor Φ to k-algebras with underlying functor F to abelian groups, the pairing F ⊗ F
→ F given by multiplication. -/
def _root_.CategoryTheory.Functor.mulPairing (Φ : C ⥤ AlgCat k) :
    let F := moduleCoeff (Φ ⋙ forget₂ (AlgCat k) (ModuleCat k))
    abTensor F F ⟶ F :=
  { app c := AddCommGrpCat.ofHom (LinearMap.mul' ℤ (ULift (Φ c))).toAddMonoidHom
    naturality _ _ f :=
      addCommGrp_tensor_hom_ext fun _ _ ↦ congrArg ULift.up (map_mul (Φ.map f).hom' ..).symm }

/-- For a test (A, A^ι), the basis of the exterior algebra ⋀_A A^ι over A formed by the wedge
products of standard basis vectors. -/
abbrev HodgeTest.formBasis {c : HodgeTest k} :
    Basis (Finset c.Index) c.baseAlg (ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :=
  (basisFun c.baseAlg c.Index).ExteriorAlgebra

/-- Let f : P → Q be a morphism of pairs whose semilinear map f.2 sends the i-th standard basis
vector to the (j i)-th one, for an order embedding j. Then the induced map of exterior algebras
sends the basis form of a set s of indices (the wedge of its basis vectors in increasing order) to
the basis form of j(s). -/
lemma exteriorMap_formBasis (f : P ⟶ Q) (j : P.Index ↪o Q.Index)
    (h_basis : ∀ i : P.Index, f.2 (single i 1) = single (j i) 1) (s : Finset P.Index) :
    exteriorMap f.2 (P.formBasis s) = Q.formBasis (s.map j.toEmbedding) :=
  HodgePair.semilinearMap_mod_basis (toHodgePair.map f) j h_basis s

/-- Let f : A → B be a map of k-algebras and x a form in ⋀_A A^ι. Under the map ⋀_A A^ι → ⋀_B B^ι
induced by f, the coordinate at a set s of indices in the basis of wedge products of standard basis
vectors (`formBasis`) is f applied to the coordinate of x at s. -/
lemma HodgeTest.repr_withIndex_map (x :
    ExteriorAlgebra ((withIndex ι).obj A).baseAlg
      (((withIndex ι).obj A).Index → ((withIndex ι).obj A).baseAlg))
    (s : Finset ((withIndex ι).obj B).Index) :
    formBasis.repr (exteriorMap ((withIndex ι).map f).2 x) s = f (formBasis.repr x s) :=
  HodgePair.repr_withIndex_map f x s

/-- For a pair C = (A, M), the k-algebra projection A ⊕ M → A, (a, m) ↦ a, from the square-zero
extension. -/
abbrev HodgeTest.baseProj (C : HodgeTest k) : sqZeroExt C ⟶ C.baseAlg :=
  ofHom (fstHom k C.baseAlg (C.Index → C.baseAlg))

/-- Two morphisms of pairs P → Q are equal if their algebra maps f.1 and g.1 are equal and their
semilinear maps f.2 and g.2 agree on the standard basis vectors of P. -/
lemma HodgeTest.hom_ext {f g : P ⟶ Q} (h_ring : f.1 = g.1)
    (h_basis : ∀ i : P.Index, f.2 (single i 1) = g.2 (single i 1)) :
    f = g :=
  -- Once the algebra maps are identified, the two semilinear maps agree on a basis.
  congrArg ofHodgePair.map
    (HodgePair.hom_ext (f := toHodgePair.map f) (g := toHodgePair.map g) h_ring h_basis)

/-! ### Hodge cohomology, scaling, localisation and base change -/

/-- Hodge cohomology: for a functor N from k-algebras to abelian groups, Ext^q from (A, M) ↦ N(A
⊕ M) to (A, M) ↦ ⋀_A M, in functors on pairs. -/
abbrev HodgeH (N : CommAlg k ⥤ AddCommGrpCat) (q : ℕ) : Type 2 :=
  H (HodgeTest.sqZeroExt (k := k) ⋙ N) hodgeCoeff q

/-- For α: N' → N, the k-linear pull-back from the degree-q Hodge cohomology of N to that of N'. -/
abbrev HodgeH.map (α : N' ⟶ N) : HodgeH N q →ₗ[k] HodgeH N' q :=
  mapₗ k hodgeCoeff (whiskerLeft HodgeTest.sqZeroExt α) q

/-- For t in k and a functor F on pairs, the natural endomorphism of F induced on each pair (A, M)
by the identity of A and multiplication by t on M. -/
def HodgeTest.scaleModule (F : HodgeTest k ⥤ C) : F ⟶ F :=
  whiskerRight
    ({ app _ := ⟨𝟙 _, t • LinearMap.id⟩
       naturality X Y f := by
         refine hom_ext rfl fun i ↦ ?_
         -- `f.2` is semilinear over `f.1`, a map of `k`-algebras, which fixes `t • 1`.
         have h_smul : f.2 ((t • (1 : X.baseAlg)) • single i 1) = f.1 (t • 1) • f.2 (single i 1) :=
           f.2.map_smulₛₗ (t • 1) (single i 1)
         rw [comp_snd_apply, comp_snd_apply]
         change t • f.2 (single i 1) = f.2 (t • single i 1)
         simpa using h_smul.symm } :
      𝟭 (HodgeTest k) ⟶ 𝟭 (HodgeTest k))
    F

/-- For t ∈ k, the endomorphism of the degree-q Hodge cohomology of N induced by (a, m) ↦ (a, tm) on
A ⊕ M. -/
abbrev HodgeH.scale : HodgeH N q →+ HodgeH N q :=
  H.map hodgeCoeff (HodgeTest.scaleModule t (HodgeTest.sqZeroExt ⋙ N)) q

namespace HodgeTest

section Away

variable (g : A) (h_loc : (Submonoid.powers g).IsLocalizationMap f) (Z : HodgeTest k)

include h_loc

/-- Objects of `HodgeTest k` are pairs (A, A^ι): a commutative k-algebra A with the free module on a
finite index set ι, and `withIndex ι` sends A to (A, A^ι). Let f : A → B be a map of k-algebras that
is a localisation at the powers of g. Then any morphism of pairs φ : (A, A^ι) → Z whose algebra map
φ.1 sends g to a unit factors uniquely through the morphism (A, A^ι) → (B, B^ι) induced by f. -/
lemma existsUnique_lift_away (φ : (withIndex ι).obj A ⟶ Z) (hg : IsUnit (φ.1 g)) :
    ∃! y : (withIndex ι).obj B ⟶ Z, (withIndex ι).map f ≫ y = φ := by
  -- Transport the universal property of localisation along the equivalence with `HodgePair`.
  obtain ⟨y, hy, huniq⟩ := (HodgePair.existsUnique_lift_away_iff f g h_loc (toHodgePair.map φ)).2 hg
  exact ⟨ofHodgePair.map y, congrArg ofHodgePair.map hy, fun y' hy' ↦
    congrArg ofHodgePair.map (huniq (toHodgePair.map y') (congrArg toHodgePair.map hy'))⟩

end Away

end HodgeTest

variable {E : Type} [CommRing E] [Algebra E k] {N N' : AbFunctor (CommAlg E)}

/-- For an E-algebra k, the comparison from Hodge coefficients over E to those over k, given by
restriction of scalars on pairs and the identity of ⋀_A M. -/
def HodgeTest.baseComparison : Comparison (hodgeCoeff (k := E)) (hodgeCoeff (k := k)) where
  functor :=
          { obj X := ⟨(restrictAlg E k).obj X.baseAlg, X.Index⟩
            map f := ⟨(restrictAlg E k).map f.1, f.2⟩ }
  coeffHom :=
    { app X := by
        change (hodgeCoeff (k := k)).obj X ⟶ (hodgeCoeff (k := k)).obj X
        exact 𝟙 _
      naturality X Y f := by rfl }

/-- Base change: for an E-algebra k, the additive map from the Hodge cohomology over E of N to
that over k of N restricted to k-algebras. -/
def HodgeH.baseChange : HodgeH N q →+ HodgeH (restrictAlg E k ⋙ N) q :=
  baseComparison.pull (whiskerRight (𝟙 (HodgeTest.sqZeroExt ⋙ restrictAlg E k)) N) q

/-- Base change is compatible with pull-back: base change of the pull-back of `x` along α equals
the pull-back along α (restricted to k-algebras) of the base change of `x`. -/
@[simp]
lemma HodgeH.baseChange_map (α : N' ⟶ N) (x : HodgeH N q) :
    baseChange (k := k) (map α x) = map (whiskerLeft (restrictAlg E k) α) x.baseChange :=
  -- Both paths restrict `α` along `sqZeroExt` and the restriction of scalars; the square of
  -- whiskerings that `map_pull_eq_pull_map` needs commutes, its other sides being identities.
  (map_pull_eq_pull_map (by aesop) q x).symm

variable {k : Type} [Field k] {d : ℕ} {X : CommAlg k ⥤ Type 1} (a : EtaleChart (k := k) d X)

/-! ### The universal point of a chart -/

namespace EtaleChart

/-- A chart with ring R and d coordinates has a section u of `fst : R ⊕ R^d → R` through which
(R, R^d) represents (A, M) ↦ (k-algebra maps R → A ⊕ M). -/
lemma exists_univPoint :
    ∃ u : a.coordRing ⟶ HodgeTest.sqZeroExt ⟨a.coordRing, Fin d⟩,
      LeftInverse fst u ∧
        AllBijective fun c : HodgeTest k ↦
          pointMap (Y := HodgeTest.sqZeroExt ⋙ reprBy a.coordRing) ⟨u⟩ c := by
  have hx : (MvPolynomial.aeval (R := k) a.coordinate).toRingHom.FormallyEtale :=
    a.etale.toAlgebra.formallyEtale
  let u : a.coordRing ⟶ HodgeTest.sqZeroExt.obj ⟨a.coordRing, Fin d⟩ := HodgePair.univPoint hx
  refine ⟨u, HodgePair.fst_univPoint hx, fun c ↦ ?_⟩
  -- Identify `pointMap` with Tau Ceti's `univPoint_comp_sqZeroExt_map_bijective` via the
  -- bijection `toHodgePair` between `HodgeTest k` and `HodgePair k`.
  have h_bij : Bijective (toHodgePair.map (X := ⟨a.coordRing, Fin d⟩) (Y := c)) :=
    bijective_iff_has_inverse.2 ⟨ofHodgePair.map, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h_eq :
      ⇑(pointMap (Y := HodgeTest.sqZeroExt ⋙ reprBy a.coordRing) ⟨u⟩ c) =
      ULift.up ∘
        (fun g : (HodgePair.withIndex (Fin d)).obj a.coordRing ⟶ toHodgePair.obj c ↦
          HodgePair.univPoint hx ≫ HodgePair.sqZeroExt.map g) ∘
        toHodgePair.map (X := ⟨a.coordRing, Fin d⟩) (Y := c) ∘ ULift.down := by
    ext ⟨f⟩
    exact congrArg (ULift.up ∘ (u ≫ ·)) (CommAlgCat.hom_ext (AlgHom.ext (sqZeroExt_toFun_eq f)))
  exact h_eq ▸ ULift.up_bijective.comp <|
    (HodgePair.univPoint_comp_sqZeroExt_map_bijective hx (toHodgePair.obj c)).comp <|
      h_bij.comp ULift.down_bijective

end EtaleChart

/-- Over a field k of characteristic zero, the values of a functor F to k-vector spaces are flat
as abelian groups: k is flat over ℤ, and every k-vector space is flat over k. -/
instance [CharZero k] (F : C ⥤ ModuleCat k) : HasFlatValues (moduleCoeff (k := k) (C := C) F) :=
  ⟨fun c : C ↦ Module.Flat.trans ℤ k (ULift (F.obj c))⟩

end New.Variety

end
