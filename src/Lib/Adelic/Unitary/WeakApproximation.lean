module

import Mathlib.Algebra.Field.ULift
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.WeakApproximation
public import Lib.Adelic.Unitary.GramMatrix
public import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.General.Topology
import Lib.Adelic.Adeles.StrongApproximation

/-!
# Closed matrix embedding of adelic unitary groups, discrete rational points, weak approximation

This file concerns the adelic unitary group `New.G E s = G_∞ × G_f` over a CM field `E` (hypothesis
`IsCMField E`; the discreteness instance and the `New.Space` results assume `CMType E` instead,
which makes `E` a CM field), together with the rational points of a hermitian space `V` with signs
`s`. When all signs are `1`, the finite parts of the rational points form a discrete subgroup of
`G_f`.

## Main definitions and results

* `New.G.isClosedEmbedding_adeleMatrix`: sending `g` to its adelic matrix is a closed embedding.
  Hence a map into the group is continuous when its matrix is (`New.G.continuous_iff`), and elements
  with the same matrix are equal (`New.G.ext_adeleMatrix`).
* An instance: for a space `W` whose signs are all `1`, the group `New.Space.Γf` of finite parts of
  the rational points is discrete in `G_f`.
* `New.Space.weak_approximation`: weak approximation. The consequence that a rational translate of a
  finite adelic point is integral above a prime is `New.exists_mul_mem_integralAbove`, in
  `Lib.Adelic.AutomorphicForms.PAdicGauge`.

Notions from other files:
* `New.G E s`: the adelic unitary group for the signs `s`; `New.G.adeleMatrix g` is the `n × n`
  matrix over the adeles of its element `g`.
* `New.Space E n s`: a hermitian space with a point, given by a matrix `J` over `E` and `x` in
  `GL_n(𝔸)` with `xᴴ J x` equal to `diag s` at the infinite places and `1` at the finite places.
* `New.Space.ratEmbed`, `New.Space.embFin`: `γ ↦ x⁻¹ γ x` from the rational unitary group of `J` to
  `G`, and its finite part; their images are `New.Space.Γ` and `New.Space.Γf`.
* `New.Space.toRatCoords`: `g ↦ x g x⁻¹` from `G` to the adelic unitary group of `J`.

## Relation to the literature

Known result: weak approximation for unitary groups. Source: V. Platonov, A. Rapinchuk, Algebraic
Groups and Number Theory, 1994, ch. 7. Here a hermitian space comes with an adelic frame to a fixed
diagonal form, and this form is the identity at all finite places, so every space of one signature
shares one adelic group.
-/

@[expose] public section

/-! ## Closed embedding into matrices and discreteness of rational points -/

namespace New

open NumberField Topology U

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ}

/-- Sending an element of the adelic unitary group to its adelic matrix is a closed embedding. -/
lemma G.isClosedEmbedding_adeleMatrix : IsClosedEmbedding
  (adeleMatrix : G E s → Matrix n n (𝔸 E)) := by
  -- `adeleMatrix` is `toUnitary` followed by the closed embedding of the unitary group of
  -- `stdForm E s` into matrices, so it suffices that `toUnitary` and its inverse are continuous.
  have h_emb : IsClosedEmbedding fun u : U (stdForm E s) ↦ (u.val : Matrix n n (𝔸 E)) :=
    Matrix.unitaryGroupOf.isClosedEmbedding_val isUnit_stdForm
  have h_symm : Continuous (toUnitary.symm : U (stdForm E s) → G E s) :=
    .prodMk (continuous_pi fun w ↦ continuous_map (continuous_apply w).fst')
      (continuous_map continuous_snd)
  exact h_emb.comp
    (toUnitary.left_inv.isClosedEmbedding h_symm (h_emb.continuous_iff.2 continuous_adeleMatrix))

/-- Elements of the adelic unitary group with the same adelic matrix are equal. -/
lemma G.ext_adeleMatrix {g g' : G E s} (h : g.adeleMatrix = g'.adeleMatrix) : g = g' :=
  isClosedEmbedding_adeleMatrix.injective h

/-- A map into the adelic unitary group is continuous if and only if its adelic matrix is. -/
lemma G.continuous_iff {X : Type*} [TopologicalSpace X] {f : X → G E s} :
    Continuous f ↔ Continuous fun x : X ↦ (f x).adeleMatrix :=
  isClosedEmbedding_adeleMatrix.continuous_iff

/-- For a space `W` whose signs are all `1`, the finite parts of the rational points form a
discrete subgroup `W.Γf` of `G_f`. -/
instance {E : Type*} [Field E] [CMType E] (W : Space E n 1) : DiscreteTopology W.Γf := by
  -- The infinite factor is compact, so the finite projection is a closed map.
  change DiscreteTopology (Set.range (Prod.snd ∘ W.ratEmbed))
  rw [Set.range_comp]
  have hΓ : IsDiscrete (W.Γ : Set (G E (1 : n → ℤˣ))) :=
    isDiscrete_iff_discreteTopology.2 W.discreteTopology_Gamma
  exact (isDiscrete_image_of_isClosedMap hΓ (W.Γ.isClosed_of_isDiscrete hΓ)
    isClosedMap_snd_of_compactSpace).to_subtype

end New

/-!
## Weak approximation at infinity and finitely many finite places

Let `x` be the point of `V`. Then `V.toRatCoords g = x g x⁻¹` and `V.ratEmbed γ = x⁻¹ γ x`
translate between `New.G` and the unitary group of `V.J`.

The idea: project the adeles onto the finite product `R` of completions at infinity and at
`S.conjClosure`, the places in `S` and their conjugates. Strong approximation makes `E` dense in
`R`, and Tau Ceti's unitary weak approximation (`Matrix.unitaryGroupOf.le_topologicalClosure_map`)
gives density of `U(V.J)(E)` in `U(V.J)(R)`. Lifting back to `New.G` approximates `g` at infinity
and on `S.conjClosure`, and an element of `trivialOn n S` corrects the remaining finite components.
-/

namespace New.Space

open Matrix Topology Filter G Exchange Function Gf RingHom Algebra NumberField

variable {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s)

/-- A CM field has infinitely many elements `c` with `star c * c = 1`. -/
instance : Infinite (unitary E) :=
  TauCeti.infinite_unitary_of_exists_star_ne <|
    let ⟨z, hz⟩ := exists_isUnit_sub_star (E := E)
    ⟨z, (sub_ne_zero.1 hz.ne_zero).symm⟩

/-- For a finite set `T` of finite places, multiplying a finite adele `y` by the idempotent
`idem T` (component `1` on `T` and `0` elsewhere) gives the sum over `w ∈ T` of the adeles
`singleAdele w (evalAt w y)` with component `evalAt w y = y w` at `w` and `0` elsewhere. -/
lemma _root_.New.idem_mul_eq_sum_singleAdele {E : Type*} [Field E] [NumberField E]
    {T : Set (FinPlace E)} (hT : T.Finite) (y : 𝔸f E) :
    idem T * y = ∑ w ∈ hT.toFinset, singleAdele w (evalAt w y) := by
  classical
  refine DFunLike.ext _ _ fun u ↦ ?_
  change evalAt u (idem T * y) = evalAt u (∑ w ∈ hT.toFinset, singleAdele w (evalAt w y))
  have h_single (w : FinPlace E) : singleAdele w (y w) u = if u = w then y u else 0 := by
    obtain rfl | h := eq_or_ne u w <;> simp [*]
  simp [h_single, idem_apply]

/-- For a finite set `S` of finite places, the rational points `V.ratEmbed γ` approximate any
`g : G E s` at infinity and on `S.conjClosure`, i.e., after replacing all other finite components
by `1` via `componentOn n S`. -/
private lemma mem_closure_componentOn {S : Set (FinPlace E)} (hS : S.Finite) (g : G E s) :
    ((g.1, componentOn n S g.2) : G E s) ∈
      closure (Set.range fun γ : U V.J ↦
        ((V.ratEmbed γ).1, componentOn n S (V.ratEmbed γ).2)) := by
  classical
  set T : Set (FinPlace E) := S.conjClosure
  have hT : T.Finite := hS.conjClosure
  have : Finite T := hT.to_subtype
  let starT (w : T) : T := ⟨star w.1, by grind [star_star]⟩
  -- Project adeles onto the finite product `R` of completions at infinity and at `T = S ∪ S̄`.
  let RFin := ∀ w : T, LocField w.1
  let R := (InfinitePlace E → ℂ) × RFin
  let projFin : 𝔸f E →+* RFin := RingHom.pi fun w ↦ evalAt w.1
  let proj : 𝔸 E →+* R := RingHom.prodMap (RingHom.id _) projFin
  let liftFin (y : RFin) : 𝔸f E :=
    ∑ w ∈ hT.toFinset.attach, singleAdele w.1 (y ⟨w.1, hT.mem_toFinset.1 w.2⟩)
  have h_projFin_liftFin (y : RFin) : projFin (liftFin y) = y := funext fun w ↦ by
    change evalAt w.1 (liftFin y) = y w
    simp only [liftFin, map_sum, evalAt_apply]
    rw [Finset.sum_eq_single ⟨w.1, hT.mem_toFinset.2 w.2⟩
      (fun _ _ hu ↦ singleAdele_of_ne (fun h ↦ hu (Subtype.ext h.symm)) _)
      fun h ↦ (h (Finset.mem_attach _ _)).elim, singleAdele_same]
  have h_liftFin_proj (a : 𝔸f E) : liftFin (projFin a) = idem T * a :=
    (Finset.sum_attach hT.toFinset fun w ↦ singleAdele w (evalAt w a)).trans
      (idem_mul_eq_sum_singleAdele hT a).symm
  -- Equip `RFin` (hence `R`) with the continuous involution permuting conjugate places.
  let : StarRing RFin := starRingOfInvolution
    (RingHom.pi fun w : T ↦ (conjLoc (star_star w.1)).comp (Pi.evalRingHom _ (starT w)))
    fun y ↦ by
      obtain ⟨a, rfl⟩ : ∃ a : 𝔸f E, projFin a = y := ⟨liftFin y, h_projFin_liftFin y⟩
      exact funext fun w ↦ congrArg (evalAt w.1) (star_star a)
  have h_proj_star (a : 𝔸 E) : proj (star a) = star (proj a) := Prod.ext rfl rfl
  let : ContinuousStar RFin := ⟨continuous_pi fun w ↦
    (continuous_locMap (starRingEnd E) (star_eq_iff_star_eq.mp (star_star w.1))).comp
      (continuous_apply (starT w))⟩
  -- Strong approximation off `T` makes the diagonal image `f : E →+* R` dense.
  let f : E →+* R := proj.comp toAdele
  have hf_dense : DenseRange f := fun y ↦ by
    rw [← (Prod.ext rfl (h_projFin_liftFin y.2) : proj (y.1, liftFin y.2) = y)]
    refine map_mem_closure
      (continuous_fst.prodMk (continuous_pi fun w ↦ (continuous_evalAt w.1).snd'))
      (strong_approximation hT.infinite_compl.nonempty (y.1, liftFin y.2)) ?_
    rintro _ ⟨⟨r, u⟩, rfl⟩
    have h_idem : proj (idemAdele Tᶜ) = 0 := Prod.ext rfl <| funext fun w ↦ by
      change idem Tᶜ w.1 = 0; simp [w.2]
    exact ⟨r, by rw [map_add, map_mul, h_idem, zero_mul, add_zero]; rfl⟩
  have hf_star (x : E) : f (star x) = star (f x) := by
    rw [RingHom.comp_apply, ← star_toAdele]; rfl
  -- Identify `R` with a finite product of fields to apply Tau Ceti's unitary weak approximation.
  let L : InfinitePlace E ⊕ T → Type _ := fun | .inl _ => ULift ℂ | .inr w => LocField w.1
  let : ∀ i, Field (L i) := fun | .inl _ => ULift.field | .inr _ => inferInstance
  let e : R ≃+* ∀ i, L i :=
    { toFun x := fun | .inl w => ULift.up (x.1 w) | .inr w => x.2 w
      invFun y := (fun w ↦ (y (.inl w)).down, fun w ↦ y (.inr w))
      left_inv _ := rfl
      right_inv _ := funext fun | .inl _ => rfl | .inr _ => rfl
      map_mul' _ _ := funext fun | .inl _ => rfl | .inr _ => rfl
      map_add' _ _ := funext fun | .inl _ => rfl | .inr _ => rfl }
  have h_clos : GeneralLinearGroup.map proj (V.toRatCoords g : GL n (𝔸 E)) ∈
      ((unitaryGroupOf V.J).map (GeneralLinearGroup.map f)).topologicalClosure :=
    Matrix.unitaryGroupOf.le_topologicalClosure_map e hf_dense hf_star
      two_ne_zero V.isHermitian_J V.isUnit_J (by
        rw [RingHom.coe_comp, ← Matrix.map_map]
        exact Matrix.map_mem_unitaryGroupOf h_proj_star (V.toRatCoords g).2)
  -- Map `GL n R` back into adelic matrices to recover `adeleMatrix (h.1, componentOn n S h.2)`
  -- on elements of `G E s`, then pull closure back through the closed embedding `adeleMatrix`.
  let cutMat (M : Matrix n n R) : Matrix n n (𝔸 E) := Matrix.of fun i j ↦
    ((M i j).1, liftFin (M i j).2 + ((1 - idem T) • (1 : Matrix n n (𝔸f E))) i j)
  let Φ (M : GL n R) : Matrix n n (𝔸 E) :=
    cutMat ((V.x⁻¹.map proj).val * M.val * (V.x.map proj).val)
  have hΦ_cont : Continuous Φ := by dsimp only [Φ, cutMat, liftFin, R]; fun_prop
  have hΦ_toRatCoords (h : G E s) :
      Φ (GeneralLinearGroup.map proj (V.toRatCoords h : GL n (𝔸 E))) =
        adeleMatrix (h.1, componentOn n S h.2) := by
    have h_conj : (V.x⁻¹.map proj).val *
        (GeneralLinearGroup.map proj (V.toRatCoords h : GL n (𝔸 E))).val * (V.x.map proj).val =
        h.adeleMatrix.map proj :=
      congrArg Units.val (show V.x⁻¹.map proj *
          GeneralLinearGroup.map proj (V.toRatCoords h : GL n (𝔸 E)) * V.x.map proj =
          GeneralLinearGroup.map proj (h.toUnitary : GL n (𝔸 E)) by
        simp [map_mul, toRatCoords, mul_assoc])
    change cutMat _ = _
    rw [h_conj]
    exact Matrix.ext fun i j ↦ Prod.ext rfl <|
      congrArg (· + ((1 - idem T) • (1 : Matrix n n (𝔸f E))) i j)
        (h_liftFin_proj (h.adeleMatrix i j).2)
  rw [isClosedEmbedding_adeleMatrix.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage,
    ← hΦ_toRatCoords g]
  refine map_mem_closure hΦ_cont h_clos ?_
  rintro _ ⟨γ, hγ, rfl⟩
  refine ⟨((V.ratEmbed ⟨γ, hγ⟩).1, componentOn n S (V.ratEmbed ⟨γ, hγ⟩).2), ⟨⟨γ, hγ⟩, rfl⟩, ?_⟩
  rw [← hΦ_toRatCoords (V.ratEmbed ⟨γ, hγ⟩)]
  exact congrArg Φ (Units.ext (Matrix.ext fun _ _ ↦ by simp [ratEmbed, f, U.map]))

/-- Weak approximation. For a finite set `S` of finite places, the products `γ * (1, h)` are dense
in the adelic unitary group `G = G_∞ × G_f`, where `γ` runs over the rational points `V.Γ` and
`h` over the elements of `G_f` with component `1` at every place of `S`. So `V.Γ` is dense at
infinity and at the places of `S`. -/
lemma weak_approximation {S : Set (FinPlace E)} (hS : S.Finite) :
    DenseRange fun p : V.Γ × trivialOn n S ↦ (p.1 : G E s) * (1, (p.2 : Gf E n)) := by
  -- Rational points approximate `g` at infinity and on `S.conjClosure` (`mem_closure_componentOn`);
  -- multiplying by an element of `trivialOn n S` corrects the remaining finite places.
  intro g
  let π : G E s →* G E s := (MonoidHom.id _).prodMap (componentOn n S)
  have h_clos : π g ∈ closure (Set.range fun γ : U V.J ↦ π (V.ratEmbed γ)) :=
    V.mem_closure_componentOn hS g
  rw [← mul_inv_cancel_left (π g) g]
  refine map_mem_closure (f := (· * ((π g)⁻¹ * g))) (continuous_mul_const _) h_clos ?_
  rintro _ ⟨γ, rfl⟩
  set x : G E s := V.ratEmbed γ
  let h : Gf E n := (x⁻¹ * (π x * ((π g)⁻¹ * g))).2
  have h_triv : h ∈ trivialOn n S := by simp +contextual [h, π, atPlace_componentOn]
  have h_eq : x * (1, h) = π x * ((π g)⁻¹ * g) := Prod.ext (by simp [π]) (by simp [h])
  exact ⟨(⟨x, γ, rfl⟩, ⟨h, h_triv⟩), h_eq⟩

end New.Space
