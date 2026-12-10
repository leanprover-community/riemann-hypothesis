module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Algebra.Order.Star.Int
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import Lib.Weil.Periods.BesselIntegral
public import Lib.Weil.Periods.Equivariant
public import Lib.Weil.MixedModel.ZeroTerm
import Lib.Adelic.Witt.IwasawaDecomposition
import Lib.General.LinearAlgebra.BlockEmbeddings
import Lib.General.Measure.IntegralOperators
import Lib.Weil.DualPair.MixedModel
import Lib.Weil.MixedModel.ThetaInvariance
public import TauCeti.GroupTheory.Index.Basic

/-!
# Constant terms of Weil functions along maps of positive degree

This file studies the theta kernel on `Hom(V, V')` for gradings `Y` of `V` and `Y'` of `V'`
(`New.Grading`), with strings of lengths `s` and `s'`. It computes how the Weil action moves
Heisenberg operators and zero terms. It defines the constant term `New.Grading.constTerm` of
`f ∈ 𝒮 (Hom (V, V'))` along the maps of positive degree. It proves the transformation laws of this
constant term and the Fourier expansion of `f 0` in constant terms. It defines the unfolded
function `New.Grading.unfoldStep` and, for `s' = s - 1`, proves its continuity and invariance
properties.

## Main definitions and results

* `New.Seesaw.pairWeil_homHeisenbergOp`: the Weil action of a pair `(g, g₀)` moves the Heisenberg
  operator of `w` to that of `g₀ w g⁻¹`, in rational coordinates.
* `New.Grading.IsOddWeight`: the weights `d` on `V'` are odd under the string reversal of `Y'`.
* `New.Grading.constTerm`: the constant term of `f ∈ 𝒮 (Hom (V, V'))` along the maps of positive
  degree; `New.Grading.constTerm_eq_theta_zeroTerm` and `New.Grading.exists_splitting_constTerm`
  write it as a theta value in a mixed model.
* `New.Grading.constTerm_mul_of_mem_ratBessel`, `New.Grading.constTerm_mul_of_mem_unipotent` (both
  cases together: `New.Grading.constTerm_mul`), `New.Grading.constTerm_congr_rat`,
  `New.Grading.constTerm_eq_homBicharacter_mul`: its transformation laws.
* `New.Grading.hasSum_constTerm_out`, `New.Grading.exists_tsum_enorm_constTerm_le`: Fourier
  expansion of `f 0` in constant terms, with a bound.
* `New.Grading.unfoldStep`: the unfolded function `𝒲'`. The laws of the constant term and the
  following properties are proved for `s' = s - 1`. `New.Grading.continuous_unfoldStep`: it is
  continuous if `W` is equivariant. `New.Grading.unfoldStep_rat_mul`: it is left invariant under the
  rational points of the Bessel subgroup of `Y'`. `New.Grading.isEquivariant_unfoldStep`: if `W` is
  equivariant and `Y'.genericConst = Y.genericConst`, each `γ ↦ 𝒲'(γ h)` is again equivariant
  (`New.Grading.IsEquivariant`).

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Grading.stringMap`, written `T`: the rational map `V → V'` that kills `X` and sends each
  string vector of `Y` to a multiple of the string vector of `Y'` with the same number (to `0` if
  there is none).
* `New.Grading.AgreesWithStringMap`: `w` agrees with `T` at the entries `(b, a)` where `a` has
  positive grade and `b` has grade below that of `a`.
* `New.Grading.ratBessel`: The rational points of U(V) that lie in the Bessel (Fourier–Jacobi)
  subgroup of the grading Y.

## Relation to the literature

See also `Lib.Weil.MixedModel.ZeroTerm`.
-/

@[expose] public section

noncomputable section

/-!
## The frame of Hom(V, V′) in rational coordinates

A space (`New.Space`) is a rational hermitian matrix with an adelic frame `x`. The space
`Hom(V, V')` (`New.Space.hom`) carries the frame built from the frames of `V` and `V'`.

* `New.Seesaw.x_inv_mulVec_matrixToVec`: the inverse frame of `Hom(V, V')`, applied to an adelic
  matrix `w` read as a vector, gives `New.Space.homAtPoint V V' w`, that is `x'⁻¹ w x`.
-/

/-- The inverse frame of `Hom(V, V')` applied to an adelic matrix `w`, read as a vector, is
`New.Space.homAtPoint V V' w`, that is x'⁻¹wx. -/
lemma New.Seesaw.x_inv_mulVec_matrixToVec {E ι ι' : Type} [Field E] [CMType E] [Fintype ι]
    [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε}
    {V' : Space E ι' ε'} (w : Matrix ι' ι (𝔸 E)) :
    (V.hom V').x⁻¹.val.mulVec (matrixToVec w) = V.homAtPoint V' w :=
  kronecker_mulVec_eq_matrixToVec ..

/-!
## Weil action on Heisenberg operators and the zero term

The basis of a hermitian space `U` carries integer weights `wt`. `D` is a splitting of `U`
(`New.Space.Splitting`: two dual isotropic frames `k`, `l` and a complement `V₀`) whose frame `k`
consists of the basis vectors of positive weight. `D.zeroTerm` is the zero term along `k`, the mean
over translations by the span of `k`.

`U.ratCoordMatrix g = x g x⁻¹` is `g` in rational coordinates, `x` the adelic frame of `U`.
-/

namespace New.Seesaw

open Matrix Kronecker Space Splitting Subtype WeilData

variable {E n n₀ : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n₀]
  [DecidableEq n₀] {t : n → ℤˣ} {t₀ : n₀ → ℤˣ} {m : Type*} {g : G E t} {g₀ : G E t₀}
  {u : unitary (𝔸 E)} {U : Space E n t} {V₀ : Space E n₀ t₀} {wt : n → ℤ}

/-- In rational coordinates the element of the unitary group of Hom(U, V₀) given by a pair (g, g₀)
is the Kronecker product of g₀ and the transpose of g⁻¹. -/
@[simp]
lemma ratCoordMatrix_onHom :
    (U.hom V₀).ratCoordMatrix (G.onHom (g, g₀)) =
      V₀.ratCoordMatrix g₀ ⊗ₖ (U.ratCoordMatrix g⁻¹)ᵀ := by
  simp [hom, ratCoordMatrix_eq, ← mul_kronecker_mul, Matrix.mul_assoc]

/-- The Weil action normalises the Heisenberg operators: `ω(g, g₀) ϱ(w) = ϱ(g₀ w g⁻¹) ω(g, g₀)`,
with `g` and `g₀` in rational coordinates. -/
lemma pairWeil_homHeisenbergOp [WeilData E]
    (a b : AutChar E) (w : Matrix n₀ n (𝔸 E)) (f : 𝒮 (U.hom V₀)) :
    pairWeil U V₀ a b (g, g₀) (homHeisenbergOp w f) =
      homHeisenbergOp (V₀.ratCoordMatrix g₀ * w * U.ratCoordMatrix g⁻¹)
        (pairWeil U V₀ a b (g, g₀) f) := by
  -- `↓` is needed: `G.onHom_mulVec` has to apply before its left side is simplified.
  simp [pairWeil, homHeisenbergOp, omega_rho, homAtPoint, ↓G.onHom_mulVec, Matrix.mul_assoc,
    ratCoordMatrix_eq]

/-- The determinant of the rational-coordinate matrix of `g` is `g.det`. -/
lemma det_ratCoordMatrix (g : G E t) : (U.ratCoordMatrix g).det = g.det := by
  simpa [ratCoordMatrix_eq] using det_units_conj ..

/-- If, in rational coordinates, `g - 1` raises the weights `wt` by at least one, then `g` has
determinant one. -/
lemma det_eq_one_of_hasDegreeGe_one (h_deg : HasDegreeGe wt wt 1 (U.ratCoordMatrix g - 1)) :
    g.det = 1 := by
  -- The matrix of `g` is unitriangular for the order of the weights.
  rw [Subtype.ext_iff, ← det_ratCoordMatrix (U := U) g]
  exact det_eq_one_of_unitriangular (lev := -wt) (by simpa [HasDegreeGe, sub_eq_zero] using h_deg)

/-- For a grading `Y` of `U`, the element `Y.inclX g` that is `g` on the summand indexed by `n₀`
and the identity on the strings has the determinant of `g`. -/
lemma det_inclX {g : G E (1 : n₀ → ℤˣ)} {N : E} {s : ℕ} {U : Space E n t}
    (Y : Grading U N n₀ s) : (Y.inclX g).det = g.det := by
  rw [Subtype.ext_iff, ← det_ratCoordMatrix (U := U), Y.ratCoordMatrix_inclX]
  simp

section PositiveWeightFrame

variable (D : U.Splitting V₀ {i // 0 < wt i}) (hD : D.k = inclMatrix E val)
include hD

/-- Let the frame `k` of the splitting `D` be the basis vectors of positive weight. A matrix `B`
whose rows of non-positive weight vanish is a combination of this frame: in standard coordinates,
`x⁻¹ B` is `D.kAdelic = x⁻¹ k` times the rows of `B` of positive weight. -/
lemma kAdelic_mul_submatrix (B : Matrix n m (𝔸 E)) (h : HasDegreeGe wt 0 1 B) :
    D.kAdelic * B.submatrix val id = U.x⁻¹.val * B := by
  -- `B` is the inclusion of the indices of positive weight times its rows there.
  have hB : B = inclMatrix _ (val : {i // 0 < wt i} → n) * B.submatrix val id :=
    (eq_inclMatrix_mul_iff (.subtype _)).2 fun i hi j ↦
      h i j (Int.lt_add_one_of_le (by simpa using hi))
  rw [kAdelic, hD, map_inclMatrix]
  exact (Matrix.mul_assoc _ _ _).trans (congrArg _ hB.symm)

/-- Let the frame `k` of `D` be the basis vectors of positive weight. A vector `y` supported in
positive weights is a combination of this frame: `x⁻¹ y` is `D.kAdelic` times the entries of `y` of
positive weight. -/
lemma kAdelic_mulVec {y : n → 𝔸 E} (h : ∀ i : n, ¬0 < wt i → y i = 0) :
    D.kAdelic *ᵥ y ∘ val = ↑U.x⁻¹ *ᵥ y := by
  -- The case of `kAdelic_mul_submatrix` for the matrix with the single column `y`.
  funext i
  exact congrFun₂ (kAdelic_mul_submatrix D hD (replicateCol Unit y)
    fun i _ hi ↦ h i (Int.le_of_lt_add_one hi).not_gt) i ()

/-- Let the frame `k` of `D` be the basis vectors of positive weight. If `g`, in rational
coordinates, maps their span to itself, then it acts on `k` by its block of positive weights. -/
lemma actsOnFrame_submatrix_ratCoordMatrix
    (h : ∀ i l : n, wt i < 1 → 0 < wt l → U.ratCoordMatrix g i l = 0) :
    D.ActsOnFrame g (submatrix (U.ratCoordMatrix g) val val) := by
  -- The columns of positive weight of `U.ratCoordMatrix g` vanish in the rows of weight `≤ 0`.
  let cols : Matrix n {i // 0 < wt i} (𝔸 E) := (U.ratCoordMatrix g).submatrix id val
  have h_cols : HasDegreeGe wt 0 1 cols := fun i l hi ↦ h i l (by simpa using hi) l.property
  change g.adeleMatrix * D.kAdelic = D.kAdelic * cols.submatrix val id
  refine Eq.trans ?_ (kAdelic_mul_submatrix D hD cols h_cols).symm
  simp [cols, ← mul_inclMatrix, ratCoordMatrix_eq, Matrix.mul_assoc, kAdelic, hD, map_inclMatrix]

end PositiveWeightFrame

/-- For weights `wt : n → ℤ`, let `A` agree with `C` in the columns `l` of positive weight
`wt l > 0`, and let `C` agree with the identity at the entries `(i, l)` with
`wt i ≤ min 0 (wt l)`. Then the entries `(i, l)` of `A` with `wt i ≤ 0 < wt l` vanish, and the
block of `A` in positive weights has determinant `det C`. -/
private lemma det_submatrix_of_hasDegreeGe {R : Type*} [CommRing R] {A C : Matrix n n R}
    (hC : HasDegreeGe 0 wt 0 (A - C)) (h_uni : HasDegreeGe wt (0 ⊓ wt) 1 (C - 1)) :
    (∀ i l : n, wt i < 1 → 0 < wt l → A i l = 0) ∧
      (A.submatrix (val : {i // 0 < wt i} → n) val).det = C.det := by
  have h_col (i l : n) (hl : 0 < wt l) : A i l = C i l :=
    sub_eq_zero.1 (hC i l (by simpa))
  have h_one (i l : n) (hi : wt i ≤ 0) (hil : wt i ≤ wt l) : C i l = (1 : Matrix n n R) i l :=
    sub_eq_zero.1 (h_uni i l (Int.lt_add_one_of_le (le_inf hi hil)))
  have h_zero (i l : n) (hi : wt i < 1) (hl : 0 < wt l) : C i l = 0 := by
    rw [h_one i l (by omega) (by omega), one_apply_ne (ne_of_apply_ne wt (by omega))]
  -- `C` is block triangular, with a unitriangular block in weights `≤ 0`.
  have h_low : (C.toSquareBlockProp fun i ↦ ¬0 < wt i).det = 1 :=
    det_eq_one_of_unitriangular (lev := fun i ↦ -wt i.val) fun a b hab ↦ by
      simp [toSquareBlockProp_def, h_one a b (not_lt.1 a.property) (neg_le_neg_iff.1 hab),
        Matrix.one_apply, Subtype.ext_iff]
  refine ⟨fun i l hi hl ↦ (h_col i l hl).trans (h_zero i l hi hl), ?_⟩
  calc (A.submatrix (val : {i // 0 < wt i} → n) val).det
      = (C.toSquareBlockProp fun i ↦ 0 < wt i).det :=
        congrArg det (Matrix.ext fun i l ↦ h_col i l l.property)
    _ = C.det := by
        rw [twoBlockTriangular_det C (0 < wt ·) fun i _ l ↦ h_zero i l (by omega), h_low,
          mul_one]

/-- Let `D` be a Witt splitting of `U` over `V₀` whose frame `k` is the basis vectors of positive
weight. Its zero term `D.zeroTerm : 𝒮(U) → 𝒮(V₀)` sends `f` to `y ↦` the mean of the theta function
of `f` at `ιy + kb` over `b` in `𝔸^p` modulo `E^p`. Let `C` agree with `g` (in rational coordinates)
in the columns of positive weight and with the identity at the entries `(i, l)` with
`wt i ≤ min 0 (wt l)`, and let `det C = u` with `u` of norm one; so `g` preserves the span of `k`
and has determinant `u` there. If `g` induces `g₀` on `V₀` modulo that span, then
`D.zeroTerm (ω(g) f) = υ(u)⁻¹ ω(g₀) (D.zeroTerm f)`, with `υ` the splitting character on `U(1)`. -/
lemma zeroTerm_omega_of_inclMatrix [WeilData E] (D : U.Splitting V₀ {i // 0 < wt i})
    (hD : D.k = inclMatrix E val) {C : Matrix n n (𝔸 E)}
    (hC : HasDegreeGe 0 wt 0 (U.ratCoordMatrix g - C)) (h_uni : HasDegreeGe wt (0 ⊓ wt) 1 (C - 1))
    (hu : C.det = u.val)
    (h_rows : HasDegreeGe wt 0 1
      (U.ratCoordMatrix g * D.i.map toAdele - D.i.map toAdele * V₀.ratCoordMatrix g₀))
    (f : 𝒮 U) :
    D.zeroTerm (U.ω g f) = (upsilonU1.val u).val⁻¹ • V₀.ω g₀ (D.zeroTerm f) := by
  -- Apply `D.zeroTerm_omega`: `g` acts on the isotropic frame by the block `M` of positive weights
  -- of `U.ratCoordMatrix g`, of determinant `u`, and on `V₀` by `g₀` modulo the frame.
  let M : Matrix {i // 0 < wt i} {i // 0 < wt i} (𝔸 E) := (U.ratCoordMatrix g).submatrix val val
  obtain ⟨h_tri, h_det⟩ := det_submatrix_of_hasDegreeGe hC h_uni
  -- The defect `Δ` has nonzero rows only in positive weight, so `U.x⁻¹ * Δ` is `D.kAdelic` times a
  -- matrix and has no `V₀`-coordinate.
  have h_mid : D.iCoord * (g.adeleMatrix * D.iAdelic) = g₀.adeleMatrix := by
    let Δ : Matrix n n₀ (𝔸 E) :=
      U.ratCoordMatrix g * D.i.map toAdele - D.i.map toAdele * V₀.ratCoordMatrix g₀
    have hΔ : D.iCoord * (U.x⁻¹.val * Δ) = 0 := by
      obtain ⟨-, _, -⟩ := D.coord_mul_frame_mul.1 (Δ.submatrix val id)
      rwa [← kAdelic_mul_submatrix D hD Δ h_rows]
    obtain ⟨-, h_iCoord, -⟩ := D.coord_mul_frame_mul.2.1 g₀.adeleMatrix
    -- Back in standard coordinates the defect is `g.adeleMatrix * D.iAdelic - D.iAdelic *
    -- g₀.adeleMatrix`.
    rw [← h_iCoord, ← sub_eq_zero]
    simpa [Δ, Space.ratMap, Matrix.mul_sub, Matrix.sub_mul, iAdelic, Matrix.mul_assoc,
      ratCoordMatrix_eq] using congrArg (· * V₀.x.val) hΔ
  have h_acts : D.ActsOnFrame g M := actsOnFrame_submatrix_ratCoordMatrix D hD h_tri
  simpa using D.zeroTerm_omega g₀ h_mid h_acts (Unitary.toUnits u) (h_det.trans hu) f

end New.Seesaw

/-!
## Constant terms along maps of positive degree and the unfolded function

The graded spaces are `V = X ⊕ J_s`, `V' = X' ⊕ J_s'` (`New.Grading`). From the splitting of the
constant term on, `s' = s - 1`. An entry `(b, a)` of a map `V → V'` has degree `d b - gradeOf a`,
for weights `d` on `V'`; the transformation laws ask that the weights `d` be odd under
`Y'.stringReversal` (`New.Grading.IsOddWeight`).
-/

namespace New

open Matrix Seesaw QuotientAddGroup Subtype WeilData Function Space Splitting Circle Set Heisenberg
  MeasureTheory

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] {s s' : ℕ} {N : E}
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'} (Y : Grading V N X s)
  (Y' : Grading V' N X' s') (d : ι' → ℤ)

/-- The weights `d` on the basis of `V'` are odd under the string reversal of `Y'`: an index and its
dual index for the Gram matrix have opposite weights, as for the grades `Y'.gradeOf`. -/
def Grading.IsOddWeight : Prop := ∀ b : ι', d (Y'.stringReversal b) = -d b

omit [Fintype X'] in
/-- The zero weights are odd. -/
@[simp]
lemma Grading.isOddWeight_zero : Y'.IsOddWeight 0 := by simp [IsOddWeight]

omit [Fintype X'] in
/-- The grades `Y'.gradeOf` are odd weights. -/
lemma Grading.isOddWeight_gradeOf : Y'.IsOddWeight Y'.gradeOf := Y'.gradeOf_stringReversal

/-- If `γ` and `δ` are rational points of U(V) and U(V′) and `w` is a rational map `V → V'`, then
`δ w γ`, in rational coordinates, is again a rational map. -/
lemma Space.mul_mem_ratMatrices {γ : G E ε} {δ : G E ε'} {w : Matrix ι' ι (𝔸 E)}
    (hγ : γ ∈ V.Γ) (hδ : δ ∈ V'.Γ) (hw : w ∈ ratMatrices E ι' ι) :
    V'.ratCoordMatrix δ * (w * V.ratCoordMatrix γ) ∈ ratMatrices E ι' ι := by
  obtain ⟨γ₀, hγ₀⟩ := ratCoordMatrix_mem_ratMatrices hγ
  obtain ⟨δ₀, hδ₀⟩ := ratCoordMatrix_mem_ratMatrices hδ
  obtain ⟨w₀, rfl⟩ := hw
  exact ⟨δ₀ * (w₀ * γ₀), by simp [← hγ₀, ← hδ₀]⟩

variable [WeilData E] (α : (n : Type) → [Fintype n] → AutChar E) (f : 𝒮 (V.hom V'))

/-- The rational points of the parabolic subgroup of U(V) of elements that, in rational
coordinates, do not lower the grading d of the basis. -/
def Space.ratParabolic (V : Space E ι' ε') : Subgroup (G E ε') :=
  V.Γ ⊓ (parabolic fun b ↦ -d b).comap V.ratCoordMatrix.toHomUnits

namespace Grading

/-- The constant term of `f` at `w` along the maps of positive degree for the grades of `Y` and the
weights `d` on `V'`. It is the mean, over adelic vectors `v` modulo rational ones, of the value of
the Heisenberg translate of `f` by `w` at the map that keeps the entries of `v` of positive degree
and is zero elsewhere. -/
def constTerm (w : Matrix ι' ι (𝔸 E)) : ℂ :=
  quotMean (ratVectors E (ι' × ι)) fun v : ι' × ι → 𝔸 E ↦
    homHeisenbergOp w f
      (V.homAtPoint V' (vecToMatrix fun r : ι' × ι ↦ if 0 < Y.mapDegree d r then v r else 0))

/-- The kernel of one unfolding step: the constant term at `T = Y.stringMap Y'`, for the weights
`Y'.gradeOf`, of the Weil translate of `f` by `(g, h)` twisted by the characters `α`. -/
abbrev constTermAtStringMap (g : G E ε) (h : G E ε') : ℂ :=
  Y.constTerm Y'.gradeOf (twistedPairWeil α (g, h) f) (Y.stringMap Y')

/-- The function `h ↦ ∫ W(r) * Y.constTermAtStringMap Y' α f r h dr` on U(V′)(𝔸) that one unfolding
step leaves; the integral is for `Y.besselMeasure`, the measure of the Bessel group of `Y` modulo
its rational points. -/
def unfoldStep (W : Y.besselGroup → ℂ) (h : G E ε') : ℂ :=
  ∫ r : Y.besselGroup, W r * Y.constTermAtStringMap Y' α f r h ∂Y.besselMeasure

variable {d α f Y} {W : Y.besselGroup → ℂ} {Y' : Grading V' N X' (s - 1)}

omit [WeilData E] in
/-- For weights `d` odd under the string reversal of `Y'`, the Gram matrix of `Hom (V, V')` pairs
only coordinates of opposite degrees. -/
lemma hom_J_eq_zero_of_mapDegree_ne_neg (hd : Y'.IsOddWeight d) (a b : ι' × ι)
    (hab : Y.mapDegree d a ≠ -Y.mapDegree d b) : (V.hom V').J a b = 0 := by
  -- The entry is a product of entries of two graded Gram matrices. Both are nonzero only at dual
  -- indices, and dual indices have opposite weights.
  have h_entry : (V.hom V').J a b =
      gradedGram Y'.indexEquiv N a.1 b.1 * gradedGram Y.indexEquiv N⁻¹ b.2 a.2 := by
    rw [← Y'.gram_eq, ← Y.J_inv_eq_gradedGram]
    rfl
  by_cases h_target : Y'.stringReversal a.1 = b.1
  · have h_weight : d b.1 = -d a.1 := by grind
    have h_source : Y.stringReversal b.2 ≠ a.2 := fun h_dual ↦ by
      have h_grade : Y.gradeOf a.2 = -Y.gradeOf b.2 := by rw [← h_dual, gradeOf_stringReversal]
      grind
    rw [h_entry, Y.gradedGram_apply_eq_zero N⁻¹ h_source, mul_zero]
  · rw [h_entry, Y'.gradedGram_apply_eq_zero N h_target, zero_mul]

/-- For weights `d` odd under the string reversal of `Y'`, the space `Hom (V, V')` has a splitting
whose isotropic frame `D.k` consists of the coordinate vectors of positive degree. -/
lemma exists_splitting_k_eq_inclMatrix (hd : Y'.IsOddWeight d) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (U : Space E (Fin m) s₀)
      (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r}), D.k = inclMatrix E val := by
  -- The coordinates of positive degree span an isotropic subspace.
  let pos : {r // 0 < Y.mapDegree d r} ↪ ι' × ι := .subtype _
  have h_isotropic : (inclMatrix E pos)ᴴ * (V.hom V').J * inclMatrix E pos = 0 := by
    rw [conjTranspose_inclMatrix_mul_mul_inclMatrix]
    ext a b
    exact Y.hom_J_eq_zero_of_mapDegree_ne_neg hd a.1 b.1 (a.2.trans' (neg_lt_zero.2 b.2)).ne'
  exact (V.hom V').exists_splitting ⟨_, inclMatrix_transpose_mul_self pos⟩ h_isotropic

section Splitting

variable {n₀ : Type} [Fintype n₀] [DecidableEq n₀] {t₀ : n₀ → ℤˣ} {U : Space E n₀ t₀}

omit [WeilData E] in
/-- Let the weights `d` be odd under the string reversal of `Y'`, and let the frame `k` of the
splitting `D` of `Hom (V, V')` consist of the coordinate vectors of positive degree. Then
`J⁻¹ k k† J` is the projection to the coordinates of negative degree. -/
lemma J_inv_mul_k_mul_eq_diagonal (hd : Y'.IsOddWeight d)
    (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r}) (hD : D.k = inclMatrix E val) :
    (V.hom V').J⁻¹ * (D.k * (D.kᴴ * (V.hom V').J)) =
      diagonal fun r : ι' × ι ↦ if Y.mapDegree d r < 0 then 1 else 0 := by
  -- Multiply by the Gram matrix `J`. The matrix `J * Q` keeps the columns of negative degree;
  -- its rows of positive degree are those of `J` and its other rows vanish.
  let pos : {r // 0 < Y.mapDegree d r} ↪ ι' × ι := .subtype _
  let Q : Matrix (ι' × ι) (ι' × ι) E := diagonal (if Y.mapDegree d · < 0 then 1 else 0)
  have h_proj (i l : ι' × ι) : ((V.hom V').J * Q) i l =
      if 0 < Y.mapDegree d i then (V.hom V').J i l else 0 := by
    rw [Matrix.mul_diagonal]
    by_cases h : Y.mapDegree d i = -Y.mapDegree d l
    · simp [h, mul_ite]
    · simp [Y.hom_J_eq_zero_of_mapDegree_ne_neg hd i l h]
  have h_rows : (inclMatrix E pos)ᴴ * (V.hom V').J = ((V.hom V').J * Q).submatrix pos id := by
    rw [conjTranspose_inclMatrix_mul]
    exact Matrix.ext fun a l ↦ ((h_proj (pos a) l).trans (ite_eq_left a.property)).symm
  have h_zero : ∀ i ∉ range pos, ∀ l : ι' × ι, ((V.hom V').J * Q) i l = 0 := fun i hi l ↦
    (h_proj i l).trans (ite_eq_right fun h ↦ hi ⟨⟨i, h⟩, rfl⟩)
  rw [inv_mul_eq_iff_eq_mul_of_invertible, show D.k = inclMatrix E pos from hD, h_rows,
    ← (eq_inclMatrix_mul_iff pos).2 h_zero]

omit [Fintype X] in
/-- Let the frame `k` of the splitting `D` of `Hom (V, V')`, with complement `U`, consist of the
coordinate vectors `(b, a)` of positive degree `Y.mapDegree d`. The constant term of `f` at `w` is
the theta value on `U` of the zero term of `homHeisenbergOp w f`, the Heisenberg translate of `f` by
`w` on `Hom (V, V')`. Here the zero term takes the mean of the theta function along `k b`, for `b`
adelic modulo rational, and gives a function on `U`. -/
lemma constTerm_eq_theta_zeroTerm (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r})
    (hD : D.k = inclMatrix E val) (f : 𝒮 (V.hom V')) (w : Matrix ι' ι (𝔸 E)) :
    Y.constTerm d f w = U.θ (D.zeroTerm (homHeisenbergOp w f)) := by
  -- Both sides are means of the same function: pull the mean defining `D.zeroTerm` back along the
  -- surjection `res` that restricts a vector to its coordinates of positive degree.
  let res : (ι' × ι → 𝔸 E) →+ ({r // 0 < Y.mapDegree d r} → 𝔸 E) :=
    .mk' (· ∘ val) fun _ _ ↦ rfl
  -- `D.kAdelic *ᵥ res y` is the point of the truncation of `y` to positive degrees.
  have h_point (y : ι' × ι → 𝔸 E) : D.kAdelic *ᵥ res y =
      V.homAtPoint V' (vecToMatrix fun r ↦ if 0 < Y.mapDegree d r then y r else 0) := by
    rw [← x_inv_mulVec_matrixToVec, ← kAdelic_mulVec D hD]
    · exact congrArg _ (funext fun r ↦ (ite_eq_left r.property).symm)
    · exact fun r hr ↦ ite_eq_right hr
  -- `U.θ` is evaluation at `0`, by definition.
  change _ = D.zeroTerm (homHeisenbergOp w f) 0
  rw [D.zeroTerm_apply, ← quotMean_comp (ratVectors E _) res (isContPeriodic_along_k ..)
    (fun _ hy ↦ mem_ratVectors.2 fun r ↦ mem_ratVectors.1 hy r)
    val_injective.surjective_comp_right (Pi.continuous_precomp _)]
  simp only [constTerm, h_point, mulVec_zero, zero_add]

end Splitting

/-- Let the weights `d` on the basis of `V'` be odd under the string reversal of `Y'`. Then
`Hom (V, V')` has a splitting `D` with complement space `U` and isotropic frame indexed by the
coordinates `(b, a)` with `0 < Y.mapDegree d (b, a)`, such that: (a) `D.k` consists of the
coordinate vectors of those coordinates of positive degree; (b) `J⁻¹ k kᴴ J` is the diagonal
projection onto the coordinates of negative degree, where `J` is the Gram matrix of `Hom (V, V')`;
(c) for every `f` and adelic `w`, the constant term `Y.constTerm d f w` equals the theta value on
`U` of the zero term along `D` of the Heisenberg translate `homHeisenbergOp w f`. -/
lemma exists_splitting_constTerm (hd : Y'.IsOddWeight d) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (U : Space E (Fin m) s₀)
        (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r}),
      -- (a)
      D.k = inclMatrix E val ∧
      -- (b)
      (V.hom V').J⁻¹ * (D.k * (D.kᴴ * (V.hom V').J)) =
        diagonal (fun r : ι' × ι ↦ if Y.mapDegree d r < 0 then 1 else 0) ∧
      -- (c)
      ∀ (f : 𝒮 (V.hom V')) (w : Matrix ι' ι (𝔸 E)),
        Y.constTerm d f w = U.θ (D.zeroTerm (homHeisenbergOp w f)) := by
  obtain ⟨m, s₀, U, D, hD⟩ := Y.exists_splitting_k_eq_inclMatrix hd
  exact ⟨m, s₀, U, D, hD, J_inv_mul_k_mul_eq_diagonal hd D hD, constTerm_eq_theta_zeroTerm D hD⟩

/-- For weights `d` odd under the string reversal of `Y'`, the constant term at a rational map
depends only on its class modulo maps of degree `≥ 0`. -/
lemma constTerm_congr_rat (hd : Y'.IsOddWeight d) (w w' : ratMatrices E ι' ι)
    (hw : (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) = w') :
    Y.constTerm d f w = Y.constTerm d f w' := by
  refine congrArg (quotMean _) (funext fun v ↦ ?_)
  set u : Matrix ι' ι (𝔸 E) := vecToMatrix fun r ↦ if 0 < Y.mapDegree d r then v r else 0 with hu
  -- At a rational point `z` the integrand is a phase times a term free of `z`.
  have integrand (z : ratMatrices E ι' ι) :
      homHeisenbergOp z f (V.homAtPoint V' u) = V.homBicharacter V' u z ^ 2 * f
        (V.homAtPoint V' u) := by
    obtain ⟨_, z, rfl⟩ := z
    exact (V.hom V').rho_apply_of_mem_ratVectors f ⟨matrixToVec z, vecAtPoint_hom ..⟩ _
  -- As `u` has positive degree, the phase sees only the entries of `w`, `w'` of negative degree.
  have phase : V.homBicharacter V' u w = V.homBicharacter V' u w' := by
    have neg_eq : ∀ (b : ι') (a : ι), d b < Y.gradeOf a → w.val b a = w'.val b a := by
      simpa [eq_iff_sub_mem, nonnegMaps, HasDegreeGe, sub_eq_zero] using hw
    -- The string reversals negate the degree of each entry.
    have rev_eq (b : ι') (a : ι) (h : Y.gradeOf a < d b) :
        w.val (Y'.stringReversal b) (Y.stringReversal a) =
          w'.val (Y'.stringReversal b) (Y.stringReversal a) :=
      neg_eq _ _ (by simpa [hd b, gradeOf_stringReversal] using h)
