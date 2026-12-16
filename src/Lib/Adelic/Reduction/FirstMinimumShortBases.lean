module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.OrthogonalSum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Signed
public import Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Lib.General.NumberTheory.EmbeddingsAndDifferent
import Lib.Adelic.Unitary.RationalPoints
import Lib.Base

/-!
# First minima and short bases of lattices of hermitian spaces

For a hermitian space `V` with a point, the lattice of `V` defines a first minimum, cut off at `1`,
and a height on the adelic unitary group, against which growth and decay are measured.

## Main definitions and results

* `New.Space.archCoords`, `New.Space.firstMinimum`, `New.Space.height`: the archimedean coordinates
  of a rational vector, the first minimum of the lattice cut off at `1`, and the inverse of the
  first minimum of the moved space `V.move g`, the height at `g`.
* `New.Space.IsModerate`, `New.Space.IsRapid`: moderate growth and rapid decay against the height.
* `New.Space.form_eq_zero_of_norm_mul_lt_one`, `New.Space.firstMinimum_move_eq_one`,
  `New.Space.firstMinimum_pos`: lattice vectors whose lengths have product below `1` are orthogonal;
  the minimum is `1` in a definite space, and positive in any space as the lattice is discrete. The
  comparison of heights on `Γ g Ξ` for compact `Ξ` is `New.Space.exists_height_le_mul` in
  `Lib.Adelic.AutomorphicForms.Basic`.
* `New.Space.exists_short_basis`: the lattice contains a basis of vectors of length at most a
  constant over the first minimum.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over a CM field E (class
  `CMType E`) and x in GL_n(𝔸) with xᴴJx equal to diag(s) at the infinite places and 1 at the finite
  places; `V.move g` is (J, xg).
* `New.G`: the adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.Space.vecAtPoint`: for a space (J, x), the adelic coordinates x⁻¹y of a vector y in E^n.
* `New.Space.baseLattice`: for a space (J, x), the lattice E^n ∩ x_f Ô^n, as an additive subgroup of
  E^n.
* `New.Space.sum`: for spaces V, W with signs s, t, the space with concatenated signs whose matrix
  and point are the block diagonal sums of those of V and W.

See also `Lib.Adelic.AutomorphicForms.Cuspidality` and `Lib.Adelic.Reduction.FiniteVolume`.
-/

@[expose] public section

noncomputable section

/-!
## Dilations, first minimum, height, moderate and rapid functions

* `New.dilationGroup`: pairs `(g, c)` of a unitary matrix `g` and a unit `c` such that `g` scales
  the columns of a matrix `A` by `c` and satisfies `wᴴ J (g v) = wᴴ J v` for `v`, `w` orthogonal to
  `A`, that is, acts trivially on the orthogonal complement modulo its radical.
-/

section Height

open NumberField Matrix

namespace New

variable {n : Type _} [Fintype n] [DecidableEq n]
  {R : Type _} [CommRing R] [StarRing R] {m : Type _} (A : Matrix n m R)
  {E : Type*} [Field E] [CMType E]

/-- The dilations along the columns of `A` for the form `J` (implicit, read from the type of the
unitary group `U J`): the pairs `(g, c)` in `U J × Rˣ` such that `g` is the scalar `c` on the
columns of `A` and `wᴴ J g v = wᴴ J v` whenever `Aᴴ J v = 0` and `Aᴴ J w = 0`. The test objects `v`,
`w` are square matrices, standing for families of vectors orthogonal to the columns of `A`. -/
def dilationGroup {J : Matrix n n R} : Subgroup (U J × Rˣ) :=
  Subgroup.ofDiv
    {g : U J × Rˣ |
      ((g.1 : GL n R) : Matrix n n R) * A = g.2 • A ∧
      ∀ v w : Matrix n n R, Aᴴ * (J * v) = 0 → Aᴴ * (J * w) = 0 →
        wᴴ * (J * (((g.1 : GL n R) : Matrix n n R) * v)) = wᴴ * (J * v)}
    ⟨1, by simp⟩ <| by
      rintro ⟨g, c⟩ ⟨hg_scale, hg_form⟩ ⟨k, d⟩ ⟨hk_scale, hk_form⟩
      let M (u : U J) : Matrix n n R := (u : GL n R)
      have M_mul (u u' : U J) : M (u * u') = M u * M u' := rfl
      change M g * A = c • A at hg_scale
      change M k * A = d • A at hk_scale
      refine ⟨?_, fun v w hv hw ↦ ?_⟩
      · -- Multiply by the scalar `d` and use `k * A = d • A`.
        change M (g * k⁻¹) * A = (c * d⁻¹) • A
        rw [← smul_left_cancel_iff d, ← Matrix.mul_smul, ← hk_scale, ← Matrix.mul_assoc, ← M_mul,
          inv_mul_cancel_right, hg_scale, smul_smul, mul_comm c, mul_inv_cancel_left]
      · -- `k⁻¹ * v` is again orthogonal to `A`, because `k` preserves `J` and scales `A`.
        have h_cancel : M k * (M k⁻¹ * v) = v := by simp [M, ← mul_assoc]
        have h_orth : Aᴴ * (J * (M k⁻¹ * v)) = 0 := by
          -- Replace `Aᴴ * J` by `(k * A)ᴴ * J * k` and cancel.
          rw [← Matrix.mul_assoc, ← U.gram_invariant k A]
          simp [M, hk_scale, Matrix.mul_assoc, Units.smul_def, hv]
        -- So neither `k⁻¹` nor `g` changes the pairing with `w`.
        change wᴴ * (J * (M (g * k⁻¹) * v)) = wᴴ * (J * v)
        rw [M_mul, mul_assoc, hg_form _ w h_orth hw, ← hk_form _ w h_orth hw, h_cancel]

namespace Space

variable {s : n → ℤˣ} (V : Space E n s)

/-- The additive map sending y ∈ E^n to the archimedean components of x⁻¹y (`V.vecAtPoint y`), with
x the point of V, as a vector in a Euclidean space indexed by the infinite places and `n`. Its norm
is the length of y. -/
def archCoords : (n → E) →+ EuclideanSpace ℂ (InfinitePlace E × n) :=
  AddMonoidHom.mk'
    (fun y : n → E ↦ WithLp.toLp 2 fun p : InfinitePlace E × n ↦ (V.vecAtPoint y p.2).1 p.1)
    (fun x y ↦ by ext p; simp)

/-- The set of vectors `y` of the lattice `V.baseLattice` whose length `‖V.archCoords y‖` is at most
`r`. -/
abbrev latticeBall (r : ℝ) : Set (n → E) := {y ∈ V.baseLattice | ‖V.archCoords y‖ ≤ r}

/-- The first minimum cut off at 1: `λ = min(1, inf ‖y‖)`, where `y` runs over the nonzero vectors
of the lattice `V.baseLattice` and `‖y‖` is the norm of `V.archCoords y`. -/
def firstMinimum : ℝ :=
  sInf (insert 1 ((fun y : n → E ↦ ‖V.archCoords y‖) '' {y ∈ V.baseLattice | y ≠ 0}))

/-- The height `ht(g) = 1 / λ`, with `λ` the first minimum cut off at 1 (`New.Space.firstMinimum`)
of the moved space `V.move g`. -/
def height (g : G E s) : ℝ := (V.move g).firstMinimum⁻¹

/-- A function `F` on the adelic unitary group has moderate growth: `|F g| ≤ C * ht(g) ^ B` for all
`g`, for some real `C` and natural number `B`, where `ht` is the height `V.height`. -/
def IsModerate (F : G E s → ℂ) : Prop :=
  ∃ (C : ℝ) (B : ℕ), ∀ g : G E s, ‖F g‖ ≤ C * V.height g ^ B

/-- A function `F` on the adelic unitary group has rapid decay: `|F g| * ht(g) ^ B` is bounded for
every natural number `B`, where `ht` is the height `V.height`. -/
def IsRapid (F : G E s → ℂ) : Prop := ∀ B : ℕ, ∃ C : ℝ, ∀ g : G E s, ‖F g‖ * V.height g ^ B ≤ C

end Space

end New

end Height

/-!
## The first minimum: bounds, positivity, orthogonality of short vectors

A space `V` (`New.Space`) with point `x` gives a lattice `New.Space.baseLattice` in `E ^ n` and a
length `‖V.archCoords y‖` (`New.Space.archCoords`), from the finite and the infinite part of the
coordinates `x⁻¹ y` (`New.Space.vecAtPoint`) respectively.

* `New.Space.form_eq_zero_of_norm_mul_lt_one`: lattice vectors with product of lengths below `1` are
  orthogonal, as the value of the form is an algebraic integer (`New.Space.isIntegral_form`) that
  is small at every infinite place (`New.Space.norm_form_le_norm_archCoords_mul`).
-/

section FirstMinimum

open EuclideanSpace Matrix Finset ComplexOrder Norms.L2Operator Prod NumberField
open InfinitePlace Completion

namespace New.Space

attribute [local instance 2000] New.instStarRing𝔸f

variable {E : Type*} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]
variable {s : n → ℤˣ} {V : Space E n s}
variable {m : Type*} [Fintype m]

/-! ### Bridge to `TauCeti.FramedHermitianSpace` -/

section FramedBridge

open scoped Classical

/-- Identification `InfiniteAdeleRing E ≃+* (InfinitePlace E → ℂ)` adjusting by conjugation where
the chosen embedding `Φ w` is the conjugate of `w.embedding`. -/
private def infAdeleEquiv (E : Type*) [Field E] [CMType E] :
    InfiniteAdeleRing E ≃+* (InfinitePlace E → ℂ) :=
  RingEquiv.piCongrRight fun w ↦
    (RingEquiv.ofBijective (extensionEmbedding w) ⟨(extensionEmbedding w).injective,
      surjective_extensionEmbedding_of_isComplex (IsTotallyComplex.isComplex w)⟩).trans
      (if Φ w = w.embedding then RingEquiv.refl ℂ else starRingAut)

private lemma infAdeleEquiv_apply (z : InfiniteAdeleRing E) (w : InfinitePlace E) :
    infAdeleEquiv E z w =
      if Φ w = w.embedding then extensionEmbedding w (z w)
      else star (extensionEmbedding w (z w)) := by
  change (if Φ w = w.embedding then RingEquiv.refl ℂ else starRingAut) _ = _
  split_ifs <;> rfl

private lemma infAdeleEquiv_algebraMap (a : E) :
    infAdeleEquiv E (algebraMap E (InfiniteAdeleRing E) a) = fun w ↦ Φ w a := by
  funext w
  rw [infAdeleEquiv_apply, InfiniteAdeleRing.extensionEmbedding_algebraMap_apply]
  split_ifs with h
  · rw [h]
  · have h' := (mk_eq_iff.mp ((mk_Φ w).trans w.mk_embedding.symm)).resolve_left h
    rw [← h']; simp [ComplexEmbedding.conjugate]

private lemma infAdeleEquiv_star (z : InfiniteAdeleRing E) :
    infAdeleEquiv E (star z) = star (infAdeleEquiv E z) := by
  funext w
  rw [infAdeleEquiv_apply, Pi.star_apply, infAdeleEquiv_apply,
    InfiniteAdeleRing.extensionEmbedding_star_apply]
  by_cases h : Φ w = w.embedding <;> simp [h]

/-- Both star structures on `𝔸f E` extend conjugation on `E` continuously, so they agree. -/
private lemma finiteAdeleConj_eq (E : Type*) [Field E] [CMType E] :
    ⇑(adeleMap (starRingEnd E)) = ⇑(IsCMField.finiteAdeleConj E) :=
  adeleMap_eq_of_continuous (starRingEnd E) _
    (by rw [IsCMField.finiteAdeleConj_def]; fun_prop) IsCMField.finiteAdeleConj_algebraMap

/-- The `TauCeti.FramedHermitianSpace` corresponding to `V : Space E n s`. -/
private def toFramed (V : Space E n s) : TauCeti.FramedHermitianSpace E s where
  gram := V.J
  frame :=
    (GeneralLinearGroup.map ((infAdeleEquiv E).symm.toRingHom.comp (RingHom.fst _ _)) V.x,
      GeneralLinearGroup.map (RingHom.snd _ _) V.x)
  star_mul_gram_mul_fst := by
    let f : 𝔸 E →+* InfiniteAdeleRing E := (infAdeleEquiv E).symm.toRingHom.comp (RingHom.fst _ _)
    have hf_star (a : 𝔸 E) : f (star a) = star (f a) :=
      (infAdeleEquiv E).injective (by simp [f, infAdeleEquiv_star])
    have h := congrArg (Matrix.map · f) V.gram_point
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.conjTranspose_map _ hf_star, Matrix.map_map] at h
    have hJ : V.J.map (f ∘ toAdele) = V.J.map (algebraMap E (InfiniteAdeleRing E)) :=
      Matrix.ext fun i j ↦ (infAdeleEquiv E).injective
        (by funext w; simp [f, infAdeleEquiv_algebraMap, toAdele])
    have hS : (stdForm E s).map f = diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E) :=
      (diagonal_map (map_zero f)).trans <|
        congrArg diagonal (funext fun i ↦ map_intCast (infAdeleEquiv E).symm (s i : ℤ))
    rw [hJ, hS] at h; exact h
  star_mul_gram_mul_snd := by
    have h := congrArg (Matrix.map · (RingHom.snd _ _)) V.gram_point
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map] at h
    have hS : (stdForm E s).map (RingHom.snd _ _) = 1 := by simp [stdForm, diagonal_one]
    have h_star : (V.x.valᴴ).map (RingHom.snd _ _) =
        (letI : StarRing (𝔸f E) := IsCMField.instStarRingFiniteAdeleRing
         star (V.x.val.map (RingHom.snd _ _))) :=
      Matrix.ext fun i j ↦ congrFun (finiteAdeleConj_eq E) (V.x.val j i).2
    rw [hS, h_star] at h; exact h

private lemma mem_baseLattice_iff_mem_toFramed_lattice {y : n → E} :
    y ∈ V.baseLattice ↔ y ∈ V.toFramed.lattice := by
  rw [TauCeti.FramedHermitianSpace.mem_lattice_iff]
  exact forall_congr' fun i ↦ by
    have h : (V.vecAtPoint y i).2 = ((↑V.toFramed.frame.2⁻¹ : Matrix n n (𝔸f E)) *ᵥ
        (algebraMap E (𝔸f E) ∘ y)) i := by
      simp [toFramed, vecAtPoint, mulVec, dotProduct, snd_sum, ← map_inv]
    rw [h]; rfl

/-- Real linear isometry swapping `(InfinitePlace E × n)` with `(n × InfinitePlace E)` and
conjugating coordinates where `Φ w ≠ w.embedding`. -/
private def archCoordsEquiv (E n : Type*) [Field E] [CMType E] [Fintype n] :
    EuclideanSpace ℂ (InfinitePlace E × n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (n × InfinitePlace E) :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun p ↦
    if Φ p.1 = p.1.embedding then .refl ℝ ℂ else Complex.conjLIE).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ (Equiv.prodComm _ _))

private lemma archCoordsEquiv_archCoords (V : Space E n s) (y : n → E) :
    archCoordsEquiv E n (V.archCoords y) = V.toFramed.archCoords y := by
  have h_entry (i : n) (w : InfinitePlace E) :
      infAdeleEquiv E (((↑V.toFramed.frame.1⁻¹ : Matrix n n (InfiniteAdeleRing E)) *ᵥ
        (algebraMap E (InfiniteAdeleRing E) ∘ y)) i) w = (V.vecAtPoint y i).1 w := by
    simp [toFramed, vecAtPoint, mulVec, dotProduct, fst_sum, ← map_inv, infAdeleEquiv_algebraMap]
  ext ⟨i, w⟩
  by_cases h : Φ w = w.embedding <;>
    simp [archCoordsEquiv, archCoords, ← h_entry i w, infAdeleEquiv_apply, h]

private lemma norm_archCoords_eq_vectorLength (V : Space E n s) (y : n → E) :
    ‖V.archCoords y‖ = V.toFramed.vectorLength y :=
  ((archCoordsEquiv E n).norm_map _).symm.trans <| by
    rw [V.archCoordsEquiv_archCoords, TauCeti.FramedHermitianSpace.vectorLength_def]

private lemma firstMinimum_eq_toFramed (V : Space E n s) :
    V.firstMinimum = V.toFramed.firstMinimum := by
  rw [firstMinimum, TauCeti.FramedHermitianSpace.firstMinimum_def]
  congr 2; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, V.mem_baseLattice_iff_mem_toFramed_lattice,
    V.norm_archCoords_eq_vectorLength]

end FramedBridge

/-- At an infinite place `w`, the standard adelic form `stdForm E s` is the complex hermitian form
with the diagonal matrix `signMatrix s` of the signs `s`. Here `z.1 w` is the complex component at
`w` of an adele `z : 𝔸 E`. -/
lemma stdForm_dotProduct_fst (a b : n → 𝔸 E) (w : NumberField.InfinitePlace E) :
    (star a ⬝ᵥ stdForm E s *ᵥ b).1 w =
      star (fun i : n ↦ (a i).1 w) ⬝ᵥ signMatrix s *ᵥ fun i : n ↦ (b i).1 w := by
  simp [dotProduct, stdForm, mulVec_diagonal, fst_sum, signMatrix]

/-- Multiplying the archimedean coordinates by the frame recovers the embedded rational vector. -/
private lemma sum_mul_archCoords (ξ : n → E) (w : NumberField.InfinitePlace E) (i : n) :
    ∑ j, (V.x.val i j).1 w * V.archCoords ξ (w, j) = Φ w (ξ i) := by
  simpa [mulVec, dotProduct, fst_sum, archCoords] using congrArg (fun v : n → 𝔸 E ↦ (v i).1 w)
    (show V.x.val *ᵥ V.vecAtPoint ξ = toAdele ∘ ξ by simp [vecAtPoint])

/-- A rational vector `a` is zero if its adelic coordinates `V.vecAtPoint a = x⁻¹ a` (`x` the point
of `V`) vanish at one infinite place `w`; `z.1 w` is the component at `w` of an adele `z`. -/
lemma eq_zero_of_vecAtPoint_fst_eq_zero {a : n → E} {w : NumberField.InfinitePlace E}
    (h : (fun i : n ↦ (V.vecAtPoint a i).1 w) = 0) :
    a = 0 := by
  ext i
  simpa [archCoords, fun j ↦ congrFun h j] using (sum_mul_archCoords (V := V) a w i).symm

/-- Moving the point `x` of `V` to `x g`, for `g` in the adelic unitary group, multiplies the adelic
coordinates `x⁻¹ ξ` of a rational vector `ξ` by the matrix of `g⁻¹`. -/
lemma vecAtPoint_move (g : G E s) (ξ : n → E) :
    (V.move g).vecAtPoint ξ = g⁻¹.adeleMatrix *ᵥ V.vecAtPoint ξ := by
  change (g⁻¹.adeleMatrix * V.x⁻¹.val) *ᵥ (toAdele ∘ ξ) = g⁻¹.adeleMatrix *ᵥ V.x⁻¹.val *ᵥ
    (toAdele ∘ ξ)
  rw [mulVec_mulVec]

/-- A rational isometry `γ` takes coordinates at `x'` to coordinates at `x` by the adelic
matrix of `x⁻¹ γ x'`, with `γ` embedded by `ratEmbed`. -/
lemma vecAtPoint_move_mulVec (V : Space E n s) (x' x : G E s) (γ : U V.J) (b : n → E) :
    (V.move x).vecAtPoint ((γ : Matrix n n E) *ᵥ b) =
      (x⁻¹ * V.ratEmbed γ * x').adeleMatrix *ᵥ (V.move x').vecAtPoint b := by
  rw [vecAtPoint_move, vecAtPoint_move, ← ratEmbed_mulVec_vecAtPoint, mulVec_mulVec, mulVec_mulVec,
    ← G.adeleMatrix_mul, ← G.adeleMatrix_mul, mul_inv_cancel_right]

/-- For a rational isometry `γ` of `V` and `g` in `G`, the coordinates of `γ y` at `γ g` are the
coordinates of `y` at `g`. Here `γ` enters `G` as x⁻¹γx, with x the point of `V`
(`New.Space.ratEmbed`), and the coordinates at `g` are those in the moved space `V.move g`. -/
lemma move_ratEmbed_mul_vecAtPoint_mulVec (γ : U V.J) (g : G E s) (y : n → E) :
    (V.move (V.ratEmbed γ * g)).vecAtPoint ((γ : Matrix n n E) *ᵥ y) =
      (V.move g).vecAtPoint y := by
  rw [V.vecAtPoint_move_mulVec g, mul_assoc, inv_mul_cancel]
  simp

/-- For a space `V` = (J, x), a rational isometry `γ` of J (an element of `U V.J`), and `g` in the
adelic unitary group `G E s` of the standard form (diag(s) at the infinite places, 1 at the finite
places), we have L_{γg} = γ L_g. Here L_g = E^n ∩ x_f g_f Ô^n is the base lattice of the moved space
`V.move g`, and `γ` enters `G E s` as x⁻¹γx (`New.Space.ratEmbed`). -/
lemma baseLattice_move_ratEmbed_mul (γ : U V.J) (g : G E s) :
    ((V.move (V.ratEmbed γ * g)).baseLattice : Set (n → E)) =
      (fun y : n → E ↦ (γ : Matrix n n E) *ᵥ y) '' (V.move g).baseLattice := by
  have h_surj : Function.Surjective (γ : Matrix n n E).mulVec :=
    mulVec_surjective_iff_isUnit.2 (γ : GL n E).isUnit
  -- Membership of `γ y` on the left and of `y` on the right read the same coordinates.
  have h_preimage : (γ : Matrix n n E).mulVec ⁻¹' (V.move (V.ratEmbed γ * g)).baseLattice =
      (V.move g).baseLattice := by
    ext y
    simp [baseLattice, move_ratEmbed_mul_vecAtPoint_mulVec]
  exact (h_surj.image_preimage _).symm.trans (congrArg _ h_preimage)

/-- For a space `V` = (J, x), a rational isometry `γ` of J (an element of `U V.J`), `g` in the
adelic unitary group `G E s` of the standard form (diag(s) at the infinite places, 1 at the finite
places), and `y` in E^n, we have ‖γy‖_{γg} = ‖y‖_g. Here ‖y‖_g is the norm of the archimedean
coordinates of `y` in the moved space `V.move g`, and `γ` enters `G E s` as x⁻¹γx
(`New.Space.ratEmbed`), since x carries the form J to the standard one. -/
lemma norm_archCoords_move_ratEmbed_mul_mulVec (γ : U V.J) (g : G E s) (y : n → E) :
    ‖(V.move (V.ratEmbed γ * g)).archCoords ((γ : Matrix n n E) *ᵥ y)‖ =
      ‖(V.move g).archCoords y‖ := by
  simp [archCoords, move_ratEmbed_mul_vecAtPoint_mulVec]

/-! ### The first minimum and comparison of lengths -/

/-- A number `l` is at most the first minimum of `V`, cut off at `1`, iff it is at most `1` and at
most the length `‖V.archCoords y‖` of every nonzero vector `y` of the lattice `V.baseLattice`. -/
lemma le_firstMinimum_iff {l : ℝ} :
    l ≤ V.firstMinimum ↔
      l ≤ 1 ∧ ∀ y : n → E, y ∈ V.baseLattice → y ≠ 0 → l ≤ ‖V.archCoords y‖ := by
  rw [V.firstMinimum_eq_toFramed, V.toFramed.le_firstMinimum_iff]
  simp only [V.mem_baseLattice_iff_mem_toFramed_lattice, V.norm_archCoords_eq_vectorLength]

/-- For nonzero `y` in `V.baseLattice`, `V.firstMinimum ≤ ‖V.archCoords y‖`. -/
lemma firstMinimum_le {y : n → E} (hy : y ∈ V.baseLattice) (hy_ne : y ≠ 0) :
    V.firstMinimum ≤ ‖V.archCoords y‖ :=
  (le_firstMinimum_iff.mp le_rfl).2 y hy hy_ne

/-- `V.firstMinimum` is at most `1`. -/
@[simp]
lemma firstMinimum_le_one : V.firstMinimum ≤ 1 := (le_firstMinimum_iff.mp le_rfl).1

/-- Let the adelic coordinates `V.vecAtPoint ξ` of `ξ` be `N • k` times those of `η` in a second
space `W`. If `N * k` is integral at the finite places (`z.2` is the finite part of an adele `z`,
`Ô E` the ring of integral finite adeles) and `η` lies in the lattice of `W`, then `ξ` lies in the
lattice of `V`. -/
lemma mem_baseLattice_of_vecAtPoint_eq [DecidableEq m] {ξ : n → E}
    {t : m → ℤˣ} {W : Space E m t} {η : m → E} {k : Matrix n m (𝔸 E)} {N : ℕ}
    (h_crd : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η)
    (hk_int : ∀ (i : n) (j : m), N * (k i j).2 ∈ Ô E) (hη : η ∈ W.baseLattice) :
    ξ ∈ V.baseLattice := by
  -- A finite coordinate of `ξ` is a sum of products `(N * k i j) * (coordinate of η)` in `Ô E`.
  intro i
  have h_coord : (V.vecAtPoint ξ i).2 = ∑ j : m, N * (k i j).2 * (W.vecAtPoint η j).2 := by
    simp [h_crd, mulVec, dotProduct, mul_sum, mul_assoc, snd_sum]
  rw [h_coord]
  exact sum_mem fun j _ ↦ mul_mem (hk_int i j) (hη j)

/-- Let the adelic coordinates `V.vecAtPoint ξ` of `ξ` be `N • k` times those of `η` in a second
space `W`, with `k` of operator norm at most `c` at each infinite place `w` (`z.1 w` is the
component at `w` of an adele `z`). Then the length `‖V.archCoords ξ‖` is at most `N * c` times the
length of `η` in `W`. -/
lemma norm_archCoords_le_of_vecAtPoint_eq [DecidableEq m] {ξ : n → E}
    {t : m → ℤˣ} {W : Space E m t} {η : m → E} {k : Matrix n m (𝔸 E)} {N : ℕ} {c : ℝ}
    (hk_norm : ∀ w : NumberField.InfinitePlace E, ‖k.map fun a : 𝔸 E ↦ a.1 w‖ ≤ c)
    (h_crd : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η) :
    ‖V.archCoords ξ‖ ≤ N * c * ‖W.archCoords η‖ := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hk_norm Classical.ofNonempty)
  -- At each infinite place, `‖k v‖ ≤ ‖k‖ * ‖v‖` for the operator norm.
  have h_place (w : NumberField.InfinitePlace E) :
      ∑ i, ‖(V.vecAtPoint ξ i).1 w‖ ^ 2 ≤ N ^ 2 * c ^ 2 * ∑ j, ‖(W.vecAtPoint η j).1 w‖ ^ 2 := by
    have h : ∑ i, ‖((k.map fun a : 𝔸 E ↦ a.1 w) *ᵥ fun j ↦ (W.vecAtPoint η j).1 w) i‖ ^ 2 ≤
        c ^ 2 * ∑ j, ‖(W.vecAtPoint η j).1 w‖ ^ 2 := by
      grw [← hk_norm w]
      exact Matrix.sum_norm_sq_mulVec_le _ _
    simpa [h_crd, mulVec, ← mul_sum, mul_pow, dotProduct, fst_sum, mul_assoc] using
      mul_le_mul_of_nonneg_left h (sq_nonneg (N : ℝ))
  -- Square both sides and sum over the places.
  refine le_of_sq_le_sq ?_ (by positivity)
  simpa [mul_pow, norm_sq_eq, Fintype.sum_prod_type, ← mul_sum, archCoords] using
    sum_le_sum fun w (_ : w ∈ univ) ↦ h_place w

/-- If the coordinates of `ξ` in `V` are `N • k` times those of `η` in `W`, with `k` of operator
norm at most `c` at each infinite place, then `ξ` is a lattice vector if `η` is one and `N * k` is
integral at the finite places, and the length of `ξ` is at most `N * c` times that of `η`. -/
lemma mem_and_norm_le_of_vecAtPoint [DecidableEq m] (ξ : n → E)
    {t : m → ℤˣ} (W : Space E m t) (η : m → E) (k : Matrix n m (𝔸 E)) (N : ℕ) {c : ℝ}
    (hk_norm : ∀ w : NumberField.InfinitePlace E, ‖k.map fun a : 𝔸 E ↦ a.1 w‖ ≤ c)
    (h_crd : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η) :
    ((∀ (i : n) (j : m), N * (k i j).2 ∈ Ô E) → η ∈ W.baseLattice → ξ ∈ V.baseLattice) ∧
    ‖V.archCoords ξ‖ ≤ N * c * ‖W.archCoords η‖ :=
  ⟨mem_baseLattice_of_vecAtPoint_eq h_crd, norm_archCoords_le_of_vecAtPoint_eq hk_norm h_crd⟩

/-- Let Ω be a compact subset of G_f, the finite part of the adelic unitary group. There is a
natural number c ≠ 0 with the following property. For γ in the rational unitary group, g and g' in G
and a real R, suppose that g⁻¹γg' (γ embedded by `V.ratEmbed`) has finite part in Ω and operator
norm at most R at every infinite place. If y lies in the lattice of `V.move g'`, then cγy lies in
the lattice of `V.move g` and its length there is at most cR times the length of y in
`V.move g'`. -/
lemma exists_smul_mulVec_mem_latticeBall {Ω : Set (Gf E n)} (hΩ : IsCompact Ω) :
    ∃ c ≠ (0 : ℕ), ∀ {γ : U V.J} {g g' : G E s} {R : ℝ},
      (g⁻¹ * V.ratEmbed γ * g').2 ∈ Ω →
      (∀ w : NumberField.InfinitePlace E,
        ‖(((g⁻¹ * V.ratEmbed γ * g').1 w).val.val : Matrix n n ℂ)‖ ≤ R) →
      ∀ y : n → E, y ∈ (V.move g').baseLattice →
        (c : E) • γ *ᵥ y ∈ (V.move g).latticeBall (c * R * ‖(V.move g').archCoords y‖) := by
  -- One integer `c` clears the denominators of all matrices in `Ω`.
  obtain ⟨c, hc, h_integral⟩ := exists_natCast_smul_mem_of_isCompact E
    (hΩ.image_of_continuous fun k : Gf E n ↦ (k.val.val : Matrix n n (𝔸f E)))
    (isOpen_Ô.matrix.mem_nhds (Ô E).matrix.zero_mem)
  refine ⟨c, hc, fun {γ g g' R} h_mem h_norm y hy ↦ ?_⟩
  -- The matrix of `g⁻¹ γ g'` takes the coordinates of `y` at `g'` to those of `γ y` at `g`.
  let k := (g⁻¹ * V.ratEmbed γ * g').adeleMatrix
  have h_crd : (V.move g).vecAtPoint ((c : E) • γ *ᵥ y) =
      c • k *ᵥ (V.move g').vecAtPoint y := by
    simp [k, V.vecAtPoint_move_mulVec g', funext_iff]
  have h_entries : ∀ i j : n, (c : 𝔸f E) * (k i j).2 ∈ Ô E :=
    h_integral _ ⟨_, h_mem, rfl⟩
  obtain ⟨h_lattice, h_length⟩ := mem_and_norm_le_of_vecAtPoint _ _ _ k c h_norm h_crd
  exact ⟨h_lattice h_entries hy, h_length⟩

section FormBounds

variable (V)

/-- In point coordinates, the finite component of the hermitian pairing is the standard pairing. -/
lemma form_apply_snd (a b : n → E) :
    (toAdele (star a ⬝ᵥ V.J *ᵥ b)).2 = (star (snd ∘ V.vecAtPoint a)) ⬝ᵥ (snd ∘ V.vecAtPoint b) := by
  rw [← stdForm_vecAtPoint]
  simp [dotProduct, stdForm, mulVec_diagonal, snd_sum]

/-- The hermitian form `V.J` takes algebraic integer values on pairs of vectors of the lattice
`V.baseLattice`. -/
lemma isIntegral_form {a b : n → E} (ha : a ∈ V.baseLattice) (hb : b ∈ V.baseLattice) :
    IsIntegral ℤ (star a ⬝ᵥ V.J *ᵥ b) := by
  -- The finite adelic image of the value is a sum of products of integral coordinates.
  rw [← algebraMap_mem_Ô, ← toAdele_apply_snd, V.form_apply_snd]
  exact sum_mem fun i _ ↦ mul_mem (star_mem_Ô (ha i)) (hb i)

variable (w : NumberField.InfinitePlace E)

/-- The coordinates of the rational vector `a` in the basis `V.x` at the infinite place `w`, as a
vector in the Euclidean space `ℂ^n`. -/
def coordsAt (a : n → E) : EuclideanSpace ℂ n :=
  .toLp 2 fun i : n ↦ (V.vecAtPoint a i).1 w

/-- At `w` the hermitian form is the signed sum of coordinate products. -/
lemma form_coordsAt (a b : n → E) :
    Φ w (star a ⬝ᵥ V.J *ᵥ b) = star ⇑(V.coordsAt w a) ⬝ᵥ signMatrix s *ᵥ ⇑(V.coordsAt w b) := by
  rw [← toAdele_apply_fst, ← stdForm_vecAtPoint, stdForm_dotProduct_fst, coordsAt, coordsAt]

/-- The length of `a` at one infinite place, in the coordinates of `V`, is at most its length
`‖V.archCoords a‖` over all infinite places. -/
lemma norm_coordsAt_le (a : n → E) : ‖V.coordsAt w a‖ ≤ ‖V.archCoords a‖ := by
  rw [norm_eq, norm_eq, Fintype.sum_prod_type]
  -- The summand at `w` is at most the sum over all infinite places.
  exact Real.sqrt_le_sqrt <| single_le_sum (f := fun v ↦ ∑ i : n, ‖V.archCoords a (v, i)‖ ^ 2)
    (fun v _ ↦ by positivity) (mem_univ w)

/-- The Cauchy–Schwarz inequality for the form at one infinite place `w`: in the embedding `Φ w`,
the value of the hermitian form `V.J` on `a` and `b` has absolute value at most the product of the
lengths of `a` and `b` at `w`. -/
lemma norm_form_le (a b : n → E) :
    ‖Φ w (star a ⬝ᵥ V.J *ᵥ b)‖ ≤ ‖V.coordsAt w a‖ * ‖V.coordsAt w b‖ := by
  -- At `w` the value is `∑ ± star (a i) * b i` in coordinates.
  have h_place : Φ w (star a ⬝ᵥ V.J *ᵥ b) =
      ∑ i : n, star (V.coordsAt w a i) * (((s i : ℤ) : ℂ) * V.coordsAt w b i) := by
    simpa [dotProduct, signMatrix, mulVec_diagonal] using V.form_coordsAt w a b
  rw [h_place, norm_eq, norm_eq]
  calc
    _ ≤ ∑ i : n, ‖V.coordsAt w a i‖ * ‖V.coordsAt w b i‖ :=
      norm_sum_le_of_le _ fun i _ ↦ by simp [abs_unit_intCast]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

end FormBounds

/-- Two vectors of the lattice of `V` whose lengths have product less than `1` are orthogonal for
the hermitian form `V.J`. -/
lemma form_eq_zero_of_norm_mul_lt_one {a b : n → E} (ha : a ∈ V.baseLattice)
    (hb : b ∈ V.baseLattice) (h_short : ‖V.archCoords a‖ * ‖V.archCoords b‖ < 1) :
    star a ⬝ᵥ V.J *ᵥ b = 0 := by
  refine (V.toFramed.gramForm_apply a b).symm.trans <|
    V.toFramed.gramForm_eq_zero_of_vectorLength_mul_lt_one
      (V.mem_baseLattice_iff_mem_toFramed_lattice.1 hb)
      (V.mem_baseLattice_iff_mem_toFramed_lattice.1 ha) ?_
  rwa [← V.norm_archCoords_eq_vectorLength, ← V.norm_archCoords_eq_vectorLength]

/-- A definite space has no nonzero isotropic vector. Let `V` be a hermitian space with a point over
the CM field `E`: a matrix `J = V.J` over `E` and an invertible adelic matrix `x` with `xᴴJx` equal
to `diag(s)` at the infinite places and `1` at the finite places, for signs `s i = ±1` indexed by
the finite type `n`. If all signs are equal and `ξ ∈ E^n` has `ξᴴJξ = 0`, then `ξ = 0`. -/
lemma eq_zero_of_isotropic_of_definite {s : n → ℤˣ} {V : Space E n s}
    (h_definite : ∀ i j : n, s i = s j) (ξ : n → E) (h_iso : star ξ ⬝ᵥ V.J *ᵥ ξ = 0) :
    ξ = 0 := by
  -- Let `v` be the coordinates `x⁻¹ξ` at an infinite place `w`. There the value of the form is
  -- `vᴴ diag(s) v`, which is `± vᴴ v` as all signs are equal.
  ext i
  let w : NumberField.InfinitePlace E := Classical.ofNonempty
  let v : n → ℂ := fun j : n ↦ (V.vecAtPoint ξ j).1 w
  have h_form : star v ⬝ᵥ signMatrix s *ᵥ v = 0 := by
    exact (V.form_coordsAt w ξ ξ).symm.trans (by rw [h_iso, map_zero])
  have h_sign : signMatrix s *ᵥ v = ((s i : ℤ) : ℂ) • v := by
    ext j
    simp [signMatrix, mulVec_diagonal, h_definite j i]
  have h_norm : star v ⬝ᵥ v = 0 := by
    rw [h_sign, dotProduct_smul] at h_form
    simpa using h_form
  have h_vec : v = 0 := dotProduct_star_self_eq_zero.1 h_norm
  exact congrFun (eq_zero_of_vecAtPoint_fst_eq_zero h_vec) i

/-! ### Lower bounds for the first minimum -/

/-- If all signs are equal, so that `V` is definite, then its first minimum is at least `1`: every
nonzero lattice vector has length at least `1`. -/
lemma one_le_firstMinimum (h_definite : ∀ i j : n, s i = s j) : 1 ≤ V.firstMinimum := by
  -- A lattice vector of length less than `1` is isotropic, hence zero.
  refine le_firstMinimum_iff.2 ⟨le_rfl, fun y hy hy_ne ↦ le_of_not_gt fun h_short ↦ ?_⟩
  have h_iso : star y ⬝ᵥ V.J *ᵥ y = 0 := form_eq_zero_of_norm_mul_lt_one hy hy
    ((mul_le_of_le_one_right (norm_nonneg _) h_short.le).trans_lt h_short)
  exact hy_ne (eq_zero_of_isotropic_of_definite h_definite y h_iso)

/-- Let `V` be a hermitian space with a point over the CM field `E`: a matrix `J` and an adelic `x`
with `xᴴJx = diag(s)` at the infinite places and `1` at the finite places. If all signs `s i` are
equal, so that `V` is definite, then for every `g` in the adelic unitary group `G E s` the moved
space `V.move g`, with point `xg`, has `firstMinimum` equal to `1`. Here `firstMinimum` is
`min(1, inf ‖y‖)`, with `y` running over the nonzero vectors of `baseLattice` and `‖y‖` the norm of
`archCoords y`. -/
lemma firstMinimum_move_eq_one (h_definite : ∀ i j : n, s i = s j) (g : G E s) :
    (V.move g).firstMinimum = 1 :=
  le_antisymm firstMinimum_le_one (one_le_firstMinimum h_definite)

variable (V) in
/-- The height of every adelic point of a definite hermitian space is one. -/
lemma height_eq_one_of_definite (h_definite : ∀ i j : n, s i = s j) (g : G E s) :
    V.height g = 1 := by
  rw [height, firstMinimum_move_eq_one h_definite, inv_one]

/-- A nonzero rational vector has positive length. -/
lemma norm_archCoords_pos {y : n → E} (hy_ne : y ≠ 0) : 0 < ‖V.archCoords y‖ := by
  rw [V.norm_archCoords_eq_vectorLength]; exact V.toFramed.vectorLength_pos hy_ne

/-- The first minimum of `V`, cut off at `1`, is positive. -/
lemma firstMinimum_pos : 0 < V.firstMinimum := by
  rw [V.firstMinimum_eq_toFramed]; exact V.toFramed.firstMinimum_pos

end New.Space

end FirstMinimum

/-!
## Short bases of lattices by transference

The lattice `L` of a hermitian space `V` contains a basis of `E ^ n` whose lengths are bounded by a
constant over the first minimum, and scaled lattice vectors cover the archimedean coordinate space.
Both are transported from `TauCeti.FramedHermitianSpace`.
-/

section ShortBasis

open NumberField Matrix Fintype Prod
open scoped nonZeroDivisors

namespace New.Space

variable {E n : Type*} [Field E] [CMType E]
variable [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)
variable {N : ℕ} [NeZero N]

/-- Approximation by lattice vectors. Let `d` be a nonzero element of the different of `E`. Every
point `u` of the archimedean coordinate space lies within `(2 f n)² / λ` of the archimedean
coordinates of `(2 / d) a` for some `a` in the lattice `V.baseLattice`. Here `n` in the bound means
`Fintype.card n`, and `f` is the number of infinite places. `λ` is the first minimum
`V.firstMinimum` of `V`, cut off at `1`. -/
lemma exists_norm_sub_archCoords_le {d : 𝓞 E} (hd : d ≠ 0) (h_diff : d ∈ differentIdeal ℤ (𝓞 E))
    (u : EuclideanSpace ℂ (InfinitePlace E × n)) :
    ∃ a ∈ V.baseLattice, ‖u - V.archCoords ((2 / d.val) • a)‖ ≤
      (2 * (Core.numInfPlaces E * Fintype.card n)) ^ 2 / V.firstMinimum := by
  -- Transport `u / 2` to `V.toFramed` and apply Tau Ceti's covering bound for `d⁻¹ L`.
  obtain ⟨a, ha, h_near⟩ := V.toFramed.exists_mem_lattice_norm_sub_archCoords_inv_smul_le
    (d := (d : E)) (by exact_mod_cast hd)
    (FractionalIdeal.mem_coeIdeal_of_mem (P := E) (𝓞 E)⁰ h_diff)
    ((2 : ℝ)⁻¹ • archCoordsEquiv E n u)
  refine ⟨a, V.mem_baseLattice_iff_mem_toFramed_lattice.2 ha, ?_⟩
  have h_eq : archCoordsEquiv E n (u - V.archCoords ((2 / d.val) • a)) =
      (2 : ℝ) • ((2 : ℝ)⁻¹ • archCoordsEquiv E n u - V.toFramed.archCoords (d.val⁻¹ • a)) := by
    rw [div_eq_mul_inv, mul_smul, ← Nat.cast_ofNat (n := 2) (R := E), Nat.cast_smul_eq_nsmul,
      map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, map_sub, map_smul,
      V.archCoordsEquiv_archCoords, smul_sub, smul_inv_smul₀ two_ne_zero]
  rw [← (archCoordsEquiv E n).norm_map, h_eq, norm_smul, Real.norm_of_nonneg zero_le_two]
  refine (mul_le_mul_of_nonneg_left h_near zero_le_two).trans_eq ?_
  rw [finrank_eq_two_mul_card_infinitePlace, ← V.firstMinimum_eq_toFramed]; push_cast; ring

section

variable {E n : Type*} [Field E] [NumberField E] [Fintype n]

instance : NeZero (differentIdeal ℤ (𝓞 E)).absNorm :=
  ⟨mt Ideal.absNorm_eq_zero_iff.mp differentIdeal_ne_bot⟩

variable (E n) in
/-- The constant `6 N (f n)²` in the bound for short bases, where `f` is the number of infinite
places of `E` and `n` is the rank. -/
noncomputable abbrev shortBasisConst (N : ℕ) : ℕ :=
  6 * N * (Core.numInfPlaces E * Fintype.card n) ^ 2

end

/-- Short bases. `V` is a hermitian space with a point: a matrix `J` over `E` and `x ∈ GL_n(𝔸)` with
`xᴴJx` equal to `diag(s)` at the infinite places and `1` at the finite places. Let `N ≠ 0` be a
natural number in the different of `E`. The lattice `V.baseLattice` contains a basis of `E ^ n`, the
columns of `Y`, whose vectors `y` have length `‖V.archCoords y‖` at most `6 N (f n)² / λ`. Here `n`
in the bound means `Fintype.card n`, `f` is the number of infinite places and `λ` the first minimum
of `V`, cut off at `1`. The constant `shortBasisConst E n N` is `N / 2` times the transference bound
`3 (2 f n)²` in real dimension `2 f n`. -/
lemma exists_short_basis (h_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    ∃ Y : GL n E, ∀ j : n,
      Y.val.col j ∈ V.latticeBall (shortBasisConst E n N / V.firstMinimum) := by
  -- Transport Tau Ceti's short `E`-basis of `V.toFramed.lattice` to an invertible matrix `Y`.
  obtain ⟨b, hb⟩ := V.toFramed.exists_basis_mem_lattice_vectorLength_le NeZero.out h_diff
  let Y : GL n E := ⟨(Pi.basisFun E n).toMatrix b, b.toMatrix (Pi.basisFun E n),
    Module.Basis.toMatrix_mul_toMatrix_flip .., Module.Basis.toMatrix_mul_toMatrix_flip ..⟩
  have hcol (j : n) : Y.val.col j = b j :=
    funext fun i ↦ by simp [Y, Matrix.col_apply, Module.Basis.toMatrix_apply]
  refine ⟨Y, fun j ↦ ⟨hcol j ▸ V.mem_baseLattice_iff_mem_toFramed_lattice.2 (hb j).1, ?_⟩⟩
  rw [hcol j, V.norm_archCoords_eq_vectorLength]
  refine (hb j).2.trans ?_
  rw [finrank_eq_two_mul_card_infinitePlace, ← V.firstMinimum_eq_toFramed,
    show (↑(2 * Core.numInfPlaces E) : ℝ) * card n * N / (2 * V.firstMinimum) =
      (Core.numInfPlaces E * card n * N : ℕ) / V.firstMinimum by push_cast; ring]
  have hle : Core.numInfPlaces E * card n * N ≤ shortBasisConst E n N := by
    nlinarith [Nat.le_self_pow two_ne_zero (Core.numInfPlaces E * card n)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) V.firstMinimum_pos.le

/-- Short bases in the standard space `New.stdSpace`, which has all signs `1` and so is definite.
Let `N ≠ 0` be a natural number in the different of `E` and `g` a finite adelic unitary matrix. Some
`Y` in `GL n E` has `g⁻¹ Y` integral (all entries in `Ô E`, `New.IsIntMatrix`) and entries of
absolute value at most `6 N (f n)²` at every complex embedding, where `f` is the number of infinite
places. -/
lemma exists_short_basis_stdSpace (h_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (g : Gf E n) :
    ∃ Y : GL n E,
      IsIntMatrix (Ô E)
        ((g⁻¹.val.val : Matrix n n (𝔸f E)) * Y.val.map (algebraMap E (𝔸f E))) ∧
      ∀ (φ : E →+* ℂ) (i j : n), ‖φ (Y i j)‖ ≤ shortBasisConst E n N := by
  -- Take a short basis at the point `(1, g)` of the standard space, which is definite.
  let P : Space E n (fun _ : n ↦ 1) := (stdSpace E n).move (1, g)
  obtain ⟨Y, hY⟩ : ∃ Y : GL n E, ∀ j : n,
      Y.val.col j ∈ P.latticeBall (shortBasisConst E n N / P.firstMinimum) :=
    P.exists_short_basis h_diff
  choose h_mem h_norm using hY
  refine ⟨Y, fun i j ↦ ?_, fun φ i j ↦ ?_⟩
  · -- An entry of `g⁻¹ Y` is a finite coordinate of a column of `Y` at the point `(1, g)`.
    have h_entry : (g⁻¹.val.val * Y.val.map (algebraMap E (𝔸f E))) i j =
        (P.vecAtPoint (Y.val.col j) i).2 := by
      simp [P, ↓vecAtPoint_move, Matrix.mul_apply, Matrix.mulVec, dotProduct, vecAtPoint, snd_sum]
    rw [h_entry]
    exact h_mem j i
  -- Here `1 ≤ firstMinimum`, and the norm of a column bounds its coordinate at the place of `φ`.
  have h_min : 1 ≤ P.firstMinimum := one_le_firstMinimum fun _ _ ↦ rfl
  have h_abs : ‖φ (Y i j)‖ = ‖P.archCoords (Y.val.col j) (.mk φ, i)‖ := by
    simp [P, archCoords, ↓vecAtPoint_move, Matrix.mulVec, dotProduct, ← InfinitePlace.apply,
      vecAtPoint, fst_sum, Matrix.one_apply]
  calc ‖φ (Y i j)‖
    _ ≤ ‖P.archCoords (Y.val.col j)‖ := h_abs.trans_le (PiLp.norm_apply_le _ _)
    _ ≤ shortBasisConst E n N / P.firstMinimum := h_norm j
    _ ≤ shortBasisConst E n N := div_le_self (Nat.cast_nonneg _) h_min

end New.Space

end ShortBasis

/-! ## The first minimum of the lattice of an orthogonal sum of spaces -/

section FirstMinimumSum

open Function New Space EuclideanSpace

/-- The first minimum, cut off at 1, of an orthogonal sum is the smaller first minimum of its
two summands. A nonzero lattice vector in either summand can be padded with zeros without
changing its length. -/
lemma New.Rows.firstMinimum_sum {E n n' : Type*} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {g : G E s}
    {h : G E s'} {V : Space E n s} {W : Space E n' s'} :
    ((V.sum W).move (G.sum (g, h))).firstMinimum =
      (V.move g).firstMinimum ⊓ (W.move h).firstMinimum := by
  -- Moving the orthogonal sum by `diag(g, h)` corresponds to the orthogonal sum of the moved
  -- framed spaces.
  have h_framed :
      ((V.sum W).move (G.sum (g, h))).toFramed = (V.move g).toFramed.sum (W.move h).toFramed := by
    have hx : ((V.sum W).move (G.sum (g, h))).x.val =
        Matrix.fromBlocks (V.move g).x.val 0 0 (W.move h).x.val := by
      change Matrix.fromBlocks V.x.val 0 0 W.x.val * (G.sum (g, h)).adeleMatrix = _
      rw [G.adeleMatrix_sum, Matrix.fromBlocks_multiply]; simp [Space.move, G.adeleMatrix]
    refine TauCeti.FramedHermitianSpace.ext (by rw [TauCeti.FramedHermitianSpace.gram_sum]; rfl) ?_
    rw [TauCeti.FramedHermitianSpace.frame_sum]
    exact Prod.ext (Units.ext (by simp [Space.toFramed, hx, Matrix.fromBlocks_map]))
      (Units.ext (by simp [Space.toFramed, hx, Matrix.fromBlocks_map]))
  rw [firstMinimum_eq_toFramed, h_framed, TauCeti.FramedHermitianSpace.firstMinimum_sum,
    ← firstMinimum_eq_toFramed, ← firstMinimum_eq_toFramed]

end FirstMinimumSum

end
