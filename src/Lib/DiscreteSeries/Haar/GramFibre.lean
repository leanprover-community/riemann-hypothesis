module

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Gram.Fiber
import TauCeti.MeasureTheory.Measure.Haar.Matrix.Complex
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import Lib.General.Measure.FibreMeasure
public import Lib.DiscreteSeries.Haar.CayleyChart
public import Lib.DiscreteSeries.Haar.GramCoordinates
import Lib.DiscreteSeries.Haar.Reindex
import Lib.Adelic.Adeles.AdditiveCharacter

/-!
# The fibre measure of the Gram map

Let `J` be a hermitian involution of size `r` and `G = U(J)`. The Gram map sends a tuple of vectors,
the columns of a matrix `Y`, to the real coordinates (`New.gramCoords`) of the hermitian matrix
`T = Yᴴ J Y`.

* `New.LeGramFiber J E m`: the law of `g E` under the measure `m` on `G` is at most the fibre
  measure `dY / dT` on the tuples with the Gram matrix of `E`.
* `New.LeGramFiber.le_haar`, `New.leGramFiber_haar`: on the bases with Gram matrix `J`, which form
  the group `G`, the largest measure below the fibre measure is `vol U(r) / 2 ^ r` times the compact
  dual Haar measure `New.haarU J`, which is the `volume` of `U(J)`. Here `vol U(r)` is `New.volU r`.
* `New.LeGramFiber.append`, `New.LeGramFiber.append_vector`, `New.LeGramFiber.insert`: lower bounds
  for the fibre measure by choosing some vectors, moving them to a fixed position by an isometry,
  and choosing the others.

Notions from other files:
* `IsLeFiberMeasure μ ν π b l`: the measure `l` is at most the fibre measure of `μ / ν` for the
  map `π` over the point `b`.
* `New.gramCoords J Y`: the real coordinates of the hermitian matrix `Yᴴ J Y`; `New.hermOfReal t` is
  the hermitian matrix with coordinates `t`.
* `joinCols e (E₁, E₂)`, `joinCol e (E, v)`: the matrix with the columns of `E₁` and `E₂`, or of `E`
  and `v`, in the places given by `e`; `inclMatrix ℂ u` has the columns `e_{u k}`.

## Relation to the literature

Known result: the invariant measure `dY / dT` on tuples of vectors with a given Gram matrix. Source:
C. L. Siegel, Über die analytische Theorie der quadratischen Formen, Ann. of Math. 36 (1935).
-/

@[expose] public section

noncomputable section

namespace New

open Matrix MeasureTheory Measure Complex Fintype ENNReal Norms.L2Operator Filter Topology
open TauCeti (IsLeFiberMeasure)

variable {ι n n₁ n₂ : Type} [Fintype ι] [Fintype n] [Fintype n₁] [Fintype n₂]
  [DecidableEq ι] [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂]
  {J : Matrix ι ι ℂ} [IsHermitianInvolution J]

/-! ### The fibre measure over `J` -/

variable (J) in
/-- The image of the measure `m` under `g ↦ g E` is at most the fibre measure `dY / dT` of the Gram
map on the tuples with the Gram matrix of `E`. -/
def LeGramFiber (E : Matrix ι n ℂ) (m : Measure (U J)) : Prop :=
  IsLeFiberMeasure volume volume (gramCoords J) (gramCoords J E)
    (m.map fun g : U J ↦ g.val.val * E)

/-- `New.LeGramFiber` in Tau Ceti's coordinates: number the columns by `e` and the basis by `f`, and
read hermitian matrices as such instead of by their real coordinates. -/
private theorem leGramFiber_iff {ι' : Type} [Fintype ι'] {k : ℕ} (f : ι ≃ ι') (e : n ≃ Fin k)
    (hJ : (Matrix.reindex f f J).IsHermitian) (E : Matrix ι n ℂ) (m : Measure (U J)) :
    LeGramFiber J E m ↔ IsLeFiberMeasure volume (TauCeti.hermitianLebesgue k) hJ.gram
      (hJ.gram (Matrix.reindex f e E)) (m.map fun g ↦ Matrix.reindex f e (g.val.val * E)) := by
  classical
  obtain ⟨φ, hφ, hφ_apply⟩ := exists_measurePreserving_hermitianEquiv e
  have h := isLeFiberMeasure_iff_of_homeomorph (l := m.map fun g : U J ↦ g.val.val * E) (x := E)
    (measurePreserving_matrixReindex f e) hφ (continuous_gramCoords J).measurable
    hJ.measurable_gram fun Y ↦ Subtype.ext <| (hφ_apply _).trans <| by
      rw [hermOfReal_gramCoords IsHermitianInvolution.isHermitian, IsHermitian.coe_gram]
      simp [submatrix_mul_equiv]
  rwa [Measure.map_map (by fun_prop) (by fun_prop)] at h

/-- `New.LeGramFiber` for the bases with Gram matrix `J`, in terms of Tau Ceti's unitary group. -/
private theorem leGramFiber_one_iff
    (hJ : (Matrix.reindex (equivFin ι) (equivFin ι) J).IsHermitian) (m : Measure (U J)) :
    LeGramFiber J (1 : Matrix ι ι ℂ) m ↔
      IsLeFiberMeasure volume (TauCeti.hermitianLebesgue (card ι)) hJ.gram (hJ.gram 1)
        ((m.map (reindexU J (equivFin ι))).map fun g ↦ g.val.val) := by
  rw [leGramFiber_iff (equivFin ι) (equivFin ι) hJ,
    Measure.map_map unitaryGroupOf.continuous_val.measurable (reindexU J _).continuous.measurable]
  simp only [Matrix.mul_one, reindex_apply, submatrix_one_equiv]
  rfl

/-- The normalisations agree: `vol U(r) / 2 ^ r` times the measure of `U J` is `2 ^ (-r)` times
Tau Ceti's Cayley measure. -/
private theorem map_reindexU_smul_volume :
    (ENNReal.ofReal (volU (card ι) / 2 ^ card ι) • (volume : Measure (U J))).map
        (reindexU J (equivFin ι)) =
      ((2 : ℝ≥0∞) ^ card ι)⁻¹ • unitaryGroupOf.cayleyMeasure
        (Matrix.reindex (equivFin ι) (equivFin ι) J) (TauCeti.skewHermitianLebesgue (card ι)) := by
  refine (Measure.map_smul _ (reindexU J _).continuous.measurable.aemeasurable).trans ?_
  have h_vol : ENNReal.ofReal (volU (card ι)) ≠ 0 := (ofReal_pos.2 (volU_pos _)).ne'
  rw [(measurePreserving_reindexU J).map_eq, smul_smul, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.mul_inv_cancel h_vol ofReal_ne_top]
  simp [ENNReal.ofReal_pow]

/-- A measure `m` on `U(J)` that is at most the fibre measure `dY / dT` of the Gram map on the bases
with Gram matrix `J` is at most `vol U(r) / 2 ^ r` times the compact dual Haar measure, which is
the `volume` of `U(J)`. Here `r` is the size of `J` and `vol U(r) = volU r`. -/
theorem LeGramFiber.le_haar {m : Measure (U J)} (h_fibre : LeGramFiber J (1 : Matrix ι ι ℂ) m) :
    m ≤ ENNReal.ofReal (volU (card ι) / 2 ^ card ι) • volume := by
  have hJ : (Matrix.reindex (equivFin ι) (equivFin ι) J).IsHermitian :=
    (IsHermitianInvolution.isHermitian (J := J)).submatrix _
  have h := unitaryGroupOf.le_inv_two_pow_smul_cayleyMeasure_of_isLeFiberMeasure hJ
    IsHermitianInvolution.mul_self ((leGramFiber_one_iff hJ m).1 h_fibre)
  rw [← map_reindexU_smul_volume] at h
  -- Pull the inequality back along `reindexU`.
  let φ := (reindexU J (equivFin ι)).toMeasurableEquiv
  have h' := Measure.map_mono h φ.symm.measurable
  change (m.map φ).map φ.symm ≤ (Measure.map φ _).map φ.symm at h'
  rwa [φ.map_symm_map, φ.map_symm_map] at h'

/-- The measure `vol U(r) / 2 ^ r` times the compact dual Haar measure, which is the `volume` of
`U(J)`, is at most the fibre measure `dY / dT` of the Gram map on the bases with Gram matrix `J`
(`New.LeGramFiber`). Here `r` is the size of `J` and `vol U(r) = volU r`. -/
theorem leGramFiber_haar :
    LeGramFiber J (1 : Matrix ι ι ℂ) (ENNReal.ofReal (volU (card ι) / 2 ^ card ι) • volume) := by
  have hJ : (Matrix.reindex (equivFin ι) (equivFin ι) J).IsHermitian :=
    (IsHermitianInvolution.isHermitian (J := J)).submatrix _
  rw [leGramFiber_one_iff hJ, map_reindexU_smul_volume]
  exact unitaryGroupOf.isLeFiberMeasure_map_inv_two_pow_smul_cayleyMeasure hJ
    IsHermitianInvolution.mul_self

/-! ### Choosing vectors in turn -/

omit [DecidableEq ι] [DecidableEq n] in
/-- The sum of squared norms of the entries of a complex matrix `Y` equals the real part of
`trace (Yᴴ * Y)`. -/
theorem sum_norm_sq_eq_re_trace (Y : Matrix ι n ℂ) :
    ∑ a : ι, ∑ b : n, ‖Y a b‖ ^ 2 = (Yᴴ * Y).trace.re := by
  simp [trace, Matrix.mul_apply, Finset.sum_comm (s := (Finset.univ : Finset ι)), conj_mul',
    ← Complex.ofReal_pow]

omit [DecidableEq ι] [DecidableEq n] in
/-- If the columns of `D` and `R` together form an orthonormal basis of `ℂ ^ ι`, then
`(M, x) ↦ D M + R x` preserves the volume. -/
theorem measurePreserving_mul_add_mul {D : Matrix ι n₁ ℂ} {R : Matrix ι n₂ ℂ} (hD : Dᴴ * D = 1)
    (hR : Rᴴ * R = 1) (hDR : Dᴴ * R = 0) (h_card : card n₁ + card n₂ = card ι) :
    MeasurePreserving fun p : Matrix n₁ n ℂ × Matrix n₂ n ℂ ↦ D * p.1 + R * p.2 := by
  classical
  have hRD : Rᴴ * D = 0 := by simpa using congrArg conjTranspose hDR
  let f : (Matrix n₁ n ℂ × Matrix n₂ n ℂ) →ₗ[ℝ] Matrix ι n ℂ :=
    (mulLeftLinearMap n ℝ D).coprod (mulLeftLinearMap n ℝ R)
  have f_inj : Function.Injective f :=
    Function.LeftInverse.injective (g := fun y ↦ (Dᴴ * y, Rᴴ * y)) fun p ↦ by
      simp [f, Matrix.mul_add, ← Matrix.mul_assoc, hD, hR, hDR, hRD]
  have h_gram (p : Matrix n₁ n ℂ × Matrix n₂ n ℂ) : (f p)ᴴ * f p = p.1ᴴ * p.1 + p.2ᴴ * p.2 := by
    simp [f, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ,
      ← Matrix.mul_assoc Rᴴ, hD, hR, hDR, hRD]
  have : IsAddHaarMeasure (volume : Measure (Matrix n₁ n ℂ × Matrix n₂ n ℂ)) :=
    prod.instIsAddHaarMeasure _ _
  refine HasGaussianIntegral.measurePreserving (f.linearEquivOfInjective f_inj ?_) fun p ↦ ?_
  · simp [Module.finrank_matrix, ← h_card, add_mul]
  · simp [sum_norm_sq_eq_re_trace, h_gram]

omit [Fintype n] in
/-- The real Gram coordinates `gramCoords J Y` equal `t` if and only if the Hermitian Gram matrix
`Yᴴ * J * Y` equals `hermOfReal t`. -/
theorem gramCoords_eq_iff {Y : Matrix ι n ℂ} {t : Matrix n n ℝ} :
    gramCoords J Y = t ↔ Yᴴ * J * Y = hermOfReal t := by
  refine ⟨fun h ↦ by rw [← h, hermOfReal_gramCoords IsHermitianInvolution.isHermitian], fun h ↦ ?_⟩
  rw [gramCoords, h, skewCoords_I_smul_hermOfReal]

omit [DecidableEq n] in
/-- Coordinates adapted to the Gram products with `E`. If the columns of `J E` and `R` form an
orthonormal basis, then `(M, x) ↦ J E M + R x` preserves the volume. -/
theorem measurePreserving_mul_mul_add_mul {E : Matrix ι n₁ ℂ} {R : Matrix ι n₂ ℂ} (hE : Eᴴ * E = 1)
    (hR : Rᴴ * R = 1) (h_orth : Eᴴ * J * R = 0) (h_card : card n₁ + card n₂ = card ι) :
    MeasurePreserving fun p : Matrix n₁ n ℂ × Matrix n₂ n ℂ ↦ J * E * p.1 + R * p.2 := by
  have h_adj : (J * E)ᴴ = Eᴴ * J := by rw [conjTranspose_mul, IsHermitianInvolution.isHermitian.eq]
  refine measurePreserving_mul_add_mul ?_ hR (by rwa [h_adj]) h_card
  simp [h_adj, Matrix.mul_assoc, ← Matrix.mul_assoc J, IsHermitianInvolution.mul_self, hE]

omit [DecidableEq n] in
/-- The fibre measure of the products with `E`. Let `J` be a hermitian involution, and suppose the
columns of `J E` and `R` form an orthonormal basis. Then the image `l` of Lebesgue measure under
`x ↦ J E M + R x` is at most the fibre measure of `y ↦ Eᴴ J y` over `M` (`IsLeFiberMeasure`). That
is, take a lower semicontinuous `K ≥ 0` with `∫_{Eᴴ J y ∈ S} K dy ≤ C·vol(S)` for all open `S` near
`M`; then `∫ K dl ≤ C`. -/
theorem leFiberMeasure_conjTranspose_mul_mul {E : Matrix ι n₁ ℂ} {R : Matrix ι n₂ ℂ}
    (hE : Eᴴ * E = 1)
    (hR : Rᴴ * R = 1) (h_orth : Eᴴ * J * R = 0) (h_card : card n₁ + card n₂ = card ι)
    (M : Matrix n₁ n ℂ) :
    IsLeFiberMeasure volume volume (fun y : Matrix ι n ℂ ↦ Eᴴ * J * y) M
      (volume.map fun x : Matrix n₂ n ℂ ↦ J * E * M + R * x) := by
  have h_proj (t : Matrix n₁ n ℂ) (x : Matrix n₂ n ℂ) : Eᴴ * J * (J * E * t + R * x) = t := by
    simp [Matrix.mul_add, ← Matrix.mul_assoc, h_orth, Matrix.mul_assoc _ J J,
      IsHermitianInvolution.mul_self, hE]
  exact isLeFiberMeasure_of_measurePreserving
    (measurePreserving_mul_mul_add_mul hE hR h_orth h_card) (by fun_prop) h_proj
    fun _ ↦ Continuous.continuousAt (by fun_prop)

omit [DecidableEq n] in
/-- Left multiplication by an element of the unitary group `U J` preserves Lebesgue measure on
tuples of vectors. -/
theorem measurePreserving_U_mul (g : U J) :
    MeasurePreserving fun y : Matrix ι n ℂ ↦ (g : Matrix ι ι ℂ) * y :=
  measurePreserving_mul_left_of_norm_det_eq_one (U.norm_det g)

omit [Fintype n] [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂] in
/-- Choosing `g` with law `m` and completing `g E₁` by further columns with the Lebesgue measure, in
the places given by `e` (`joinCols`), is the same as completing `E₁` first and then moving all
columns by `g`. -/
theorem map_joinCols_prod_volume (e : n₁ ⊕ n₂ ≃ n) (E₁ : Matrix ι n₁ ℂ) (m : Measure (U J))
    [SFinite m] :
    (volume.prod (m.map fun g : U J ↦ g.val.val * E₁)).map
        (fun p : Matrix ι n₂ ℂ × Matrix ι n₁ ℂ ↦ joinCols e p.swap) =
      (m.prod volume).map fun p : U J × Matrix ι n₂ ℂ ↦ p.1.val.val * joinCols e (E₁, p.2) := by
  classical
  let : Fintype n := Fintype.ofEquiv (n₁ ⊕ n₂) e
  have h_first : MeasurePreserving (fun g : U J ↦ g.val.val * E₁) m
      (m.map fun g : U J ↦ g.val.val * E₁) := ⟨by fun_prop, rfl⟩
  -- For each fixed `g`, multiplication by `g` preserves the volume of the further columns.
  have h_move : MeasurePreserving (fun p : U J × Matrix ι n₂ ℂ ↦
      (p.1.val.val * E₁, p.1.val.val * p.2)) (m.prod volume)
      ((m.map fun g : U J ↦ g.val.val * E₁).prod volume) :=
    h_first.skew_product (by fun_prop) (.of_forall fun g ↦ (measurePreserving_U_mul g).map_eq)
  have h_swap := measurePreserving_swap.comp h_move
  rw [← h_swap.map_eq, Measure.map_map (by fun_prop) h_swap.measurable]
  simp [Function.comp_def, mul_joinCols]

omit [Fintype n] [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂] [IsHermitianInvolution J] in
/-- Let `E = joinCols e (E₁, E₂)` have the columns of `E₁` and `E₂`. If `m'` is carried by the
elements that fix `E₁`, then the law of `g (E₁, g' E₂)` under `m × m'` is the law of `g E` under
the convolution `m ∗ₘ m'`. -/
theorem map_mul_joinCols_prod_eq_map_mconv {E : Matrix ι n ℂ} {E₁ : Matrix ι n₁ ℂ}
    {E₂ : Matrix ι n₂ ℂ} (e : n₁ ⊕ n₂ ≃ n) (hE : joinCols e (E₁, E₂) = E) {m m' : Measure (U J)}
    [SFinite m'] (h_fix : ∀ᵐ g : U J ∂m', g.val.val * E₁ = E₁) :
    (m.prod (m'.map fun g : U J ↦ g.val.val * E₂)).map
        (fun p : U J × Matrix ι n₂ ℂ ↦ p.1.val.val * joinCols e (E₁, p.2)) =
      (m ∗ₘ m').map fun g : U J ↦ g.val.val * E := by
  let : Fintype n := Fintype.ofEquiv (n₁ ⊕ n₂) e
  have h_prod : m.prod (m'.map fun g : U J ↦ g.val.val * E₂) =
      (m.prod m').map (Prod.map id fun g : U J ↦ g.val.val * E₂) := by
    rw [← map_prod_map _ _ measurable_id (by fun_prop), m.map_id]
  have h_ae : ∀ᵐ p : U J × U J ∂m.prod m',
      p.1.val.val * joinCols e (E₁, p.2.val.val * E₂) = (p.1 * p.2).val.val * E :=
    (quasiMeasurePreserving_snd.ae h_fix).mono fun p hp ↦ by
      simp [← hE, mul_joinCols, Matrix.mul_assoc, hp]
  rw [h_prod, Measure.map_map (by fun_prop) (by fun_prop), mconv,
    Measure.map_map (by fun_prop) measurable_mul]
  exact map_congr h_ae

/-- Choosing vectors in turn. Let the tuple `E = joinCols e (E₁, E₂)` consist of `E₁` and `E₂`, in
the places given by `e`. Suppose that the law of `g E₁` under `m` is at most the fibre measure of
the Gram map (`New.LeGramFiber`), that `m'` is carried by the elements that fix `E₁`, and that the
law of `g' E₂` under `m'` is at most the fibre measure (`IsLeFiberMeasure`) of the map that sends
`y` to the products `E₁ᴴ J y` and to the coordinates `gramCoords J y` of its Gram matrix. Then the
law of `g g' E` is at most the fibre measure of the Gram map over the Gram matrix of `E`. -/
theorem LeGramFiber.append {E : Matrix ι n ℂ} {E₁ : Matrix ι n₁ ℂ} {E₂ : Matrix ι n₂ ℂ}
    (e : n₁ ⊕ n₂ ≃ n) (hE : joinCols e (E₁, E₂) = E) {m m' : Measure (U J)} [SFinite m]
    [SFinite m'] (h_first : LeGramFiber J E₁ m)
    (h_rest : IsLeFiberMeasure volume volume
      (fun y : Matrix ι n₂ ℂ ↦ (E₁ᴴ * J * y, gramCoords J y)) (E₁ᴴ * J * E₂, gramCoords J E₂)
      (m'.map fun g : U J ↦ g.val.val * E₂))
    (h_fix : ∀ᵐ g : U J ∂m', g.val.val * E₁ = E₁) :
    LeGramFiber J E (m ∗ₘ m') := by
  -- The Gram matrix consists of `π₁`, the Gram matrix of the first columns, and of `π₂`, the
  -- other two blocks. Take the fibre of `π₁`, and on it the fibre of `π₂`.
  let split (Y : Matrix ι n ℂ) : Matrix ι n₁ ℂ × Matrix ι n₂ ℂ := (joinCols e).symm Y
  let π₁ (Y : Matrix ι n ℂ) : Matrix n₁ n₁ ℝ := gramCoords J (split Y).1
  let π₂ (Y : Matrix ι n ℂ) : Matrix n₁ n₂ ℂ × Matrix n₂ n₂ ℝ :=
    ((split Y).1ᴴ * J * (split Y).2, gramCoords J (split Y).2)
  let move (p : U J × Matrix ι n₂ ℂ) : Matrix ι n ℂ := p.1.val.val * joinCols e (E₁, p.2)
  have split_cont : Continuous split := (joinCols e).symm.continuous_of_finiteDimensional
  have π₂_cont : Continuous π₂ := by fun_prop
  have h₁ : IsLeFiberMeasure volume volume π₁ (gramCoords J E₁) ((m.prod volume).map move) := by
    have join_vol : MeasurePreserving (fun p : Matrix ι n₂ ℂ × Matrix ι n₁ ℂ ↦ joinCols e p.swap)
        (volume.prod volume) := (measurePreserving_joinCols e).comp measurePreserving_swap
    rw [← map_joinCols_prod_volume, ← join_vol.map_eq]
    exact h_first.map_prod join_vol.measurable (.of_forall fun y ↦ by fun_prop) (by fun_prop)
      (by simp [π₁, split])
  have h_law : (m.prod (m'.map fun g : U J ↦ g.val.val * E₂)).map move =
      (m ∗ₘ m').map fun g : U J ↦ g.val.val * E := map_mul_joinCols_prod_eq_map_mconv e hE h_fix
  -- The products in `π₂` do not change when all columns are moved by `g`.
  have h₂ : IsLeFiberMeasure ((m.prod volume).map move) volume π₂ (E₁ᴴ * J * E₂, gramCoords J E₂)
      ((m ∗ₘ m').map fun g : U J ↦ g.val.val * E) := by
    rw [← h_law]
    refine h_rest.map_prod (by fun_prop) (.of_forall fun g ↦ by fun_prop) π₂_cont.measurable
      fun g y ↦ ?_
    simp only [π₂, split, move, mul_joinCols, LinearEquiv.symm_apply_apply, gramCoords_U_mul,
      U.gram_invariant]
  obtain ⟨φ, φ_vol, φ_apply⟩ :
      ∃ φ : Matrix n n ℝ ≃ₜ Matrix n₁ n₁ ℝ × Matrix n₁ n₂ ℂ × Matrix n₂ n₂ ℝ,
      MeasurePreserving φ ∧ ∀ t : Matrix n n ℝ, φ t = (t.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl),
        (hermOfReal t).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr),
        t.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) :=
    exists_measurePreserving_hermBlocks e
  have φ_gram (Y : Matrix ι n ℂ) : (π₁ Y, π₂ Y) = φ (gramCoords J Y) := by
    rw [φ_apply, hermOfReal_gramCoords IsHermitianInvolution.isHermitian]
    simp [π₁, π₂, split, joinCols, gramCoords, skewCoords, Matrix.mul_apply, ← ext_iff]
  have h_base : (gramCoords J E₁, E₁ᴴ * J * E₂, gramCoords J E₂) = φ (gramCoords J E) := by
    simp only [← φ_gram, ← hE, π₁, π₂, split, LinearEquiv.symm_apply_apply]
  have h_both : IsLeFiberMeasure volume (volume.prod volume) (fun Y ↦ φ (gramCoords J Y))
      (φ (gramCoords J E)) ((m ∗ₘ m').map fun g : U J ↦ g.val.val * E) := by
    simpa only [h_base, φ_gram] using h₁.trans h₂ π₂_cont
  have : BorelSpace (Matrix n₁ n₁ ℝ × Matrix n₁ n₂ ℂ × Matrix n₂ n₂ ℝ) := Prod.borelSpace
  simpa only [LeGramFiber, Function.comp_def, φ.symm_apply_apply] using
    h_both.comp_homeomorph φ.symm (φ_vol.symm φ.toMeasurableEquiv)

/-- Choosing one more vector `v`: the case of `New.LeGramFiber.append` in which the second tuple
has one member. Suppose that the law of `g E` under `m` is at most the fibre measure of the Gram
map, that `m'` is carried by the elements that fix `E`, and that the law of `g v` under `m'` is at
most the fibre measure of the map that sends `y` to the vector `Eᴴ J y` and the number `y* J y`.
Then the law of `g (E, v)` under `m ∗ m'` is at most the fibre measure of the Gram map, `(E, v)`
having its columns in the places given by `e`. -/
theorem LeGramFiber.append_vector {E : Matrix ι n₁ ℂ} {v : ι → ℂ} (e : n₁ ⊕ Unit ≃ n)
    {m m' : Measure (U J)} [SFinite m] [SFinite m'] (h_first : LeGramFiber J E m)
    (h_next : IsLeFiberMeasure volume volume
      (fun y : ι → ℂ ↦ (Eᴴ *ᵥ J *ᵥ y, (star y ⬝ᵥ J *ᵥ y).re)) (Eᴴ *ᵥ J *ᵥ v, (star v ⬝ᵥ J *ᵥ v).re)
      (m'.map fun g : U J ↦ g.val.val *ᵥ v))
    (h_fix : ∀ᵐ g : U J ∂m', g.val.val * E = E) :
    LeGramFiber J (joinCol e (E, v)) (m ∗ₘ m') := by
  -- Carry `h_next` from vectors to matrices with one column (`toCol`), and from pairs of a vector
  -- and a number to the two blocks of the Gram matrix (`toCorner`).
  have h_col (A : Matrix ι ι ℂ) (y : ι → ℂ) : A * toCol ι ℂ y = toCol ι ℂ (A *ᵥ y) := rfl
  have h_comm (y : ι → ℂ) : toCorner n₁ (Eᴴ *ᵥ J *ᵥ y, (star y ⬝ᵥ J *ᵥ y).re) =
      (Eᴴ * J * toCol ι ℂ y, gramCoords J (toCol ι ℂ y)) := by
    have h_real : (star y ⬝ᵥ J *ᵥ y).im = 0 :=
      IsHermitianInvolution.isHermitian.im_star_dotProduct_mulVec_self y
    have h_norm : ((toCol ι ℂ y)ᴴ * J * toCol ι ℂ y) () () = star y ⬝ᵥ J *ᵥ y := by
      exact congrArg (fun A : Matrix Unit Unit ℂ ↦ A () ()) (gram_replicateCol J y y)
    rw [toCorner_apply, mulVec_mulVec]
    refine Prod.ext rfl (Matrix.ext fun _ _ ↦ ?_)
    simp [gramCoords, skewCoords, h_norm, h_real]
  have h_moved : IsLeFiberMeasure volume volume
      ((fun y ↦ (Eᴴ * J * y, gramCoords J y)) ∘ toCol ι ℂ)
      (Eᴴ * J * toCol ι ℂ v, gramCoords J (toCol ι ℂ v)) (m'.map fun g ↦ g.val.val *ᵥ v) := by
    rw [← h_comm]
    exact (h_next.comp_homeomorph _ measurePreserving_toCorner).congr (.of_forall h_comm)
  refine h_first.append (E₂ := toCol ι ℂ v) e rfl ?_ h_fix
  simpa (disch := fun_prop) only [(measurePreserving_toCol ι ℂ).map_eq, Measure.map_map, h_col,
    Function.comp_def] using h_moved.map (by fun_prop) (by fun_prop) (by fun_prop)

omit [IsHermitianInvolution J] in
/-- For the empty tuple `E`, the law of `g E` under the unit mass at the identity of `U(J)` is at
most the fibre measure of the Gram map. -/
theorem leGramFiber_dirac [IsEmpty n] (E : Matrix ι n ℂ) : LeGramFiber J E (dirac 1) := by
  have h_vol : MeasurePreserving (fun _ : Matrix n n ℝ × Unit ↦ E) (volume.prod (dirac ())) :=
    ⟨measurable_const,
      by simp [volume_eq_dirac_of_isEmpty E, volume_eq_dirac_of_isEmpty (gramCoords J E)]⟩
  have h_fibre : IsLeFiberMeasure volume volume (gramCoords J) (gramCoords J E)
      ((dirac () : Measure Unit).map fun _ ↦ E) :=
    isLeFiberMeasure_of_measurePreserving h_vol (by fun_prop) (fun _ _ ↦ Subsingleton.elim _ _)
      fun _ ↦ continuousAt_const
  simpa [LeGramFiber] using h_fibre

/-- The bijection from `p` and one more point onto `q = p ∪ {j}`, for `j` outside `p`: the point
goes to `j`. -/
def subtypeInsertEquiv {α : Type} {p q : α → Prop} {j : α} (hj : ¬p j)
    (hq : ∀ i : α, q i ↔ p i ∨ i = j) : Subtype p ⊕ Unit ≃ Subtype q :=
  .ofBijective (Sum.elim (fun i ↦ ⟨i, (hq i).2 (.inl i.2)⟩) fun _ ↦ ⟨j, (hq j).2 (.inr rfl)⟩) <| by
    simp only [Function.Bijective, Function.Injective, Function.Surjective, Sum.forall,
      Sum.exists, Subtype.forall, Subtype.exists, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq]
    grind

/-- Choosing one more basis vector, `inclMatrix ℂ Subtype.val` being the matrix with the columns
`e_i` for the `i` in a set of indices. Let `p` be a set of indices, `j` an index outside it and
`q = p ∪ {j}`. Let the law of `g (e_i)_{i ∈ p}` under `m` be at most the fibre measure of the Gram
map. Let `m'` be carried by the elements that fix these `e_i`, and let the law of `g e_j` under
`m'` be at most the fibre measure of the `J`-products of a vector `y` with them and with itself.
Then the law of `g (e_i)_{i ∈ q}` under `m ∗ m'` is at most the fibre measure of the Gram map. -/
theorem LeGramFiber.insert {p q : ι → Prop} [DecidablePred p] [DecidablePred q] {j : ι}
    (hj : ¬p j) (hq : ∀ i : ι, q i ↔ p i ∨ i = j) {m m' : Measure (U J)} [SFinite m] [SFinite m']
    (h_first : LeGramFiber J (inclMatrix ℂ (Subtype.val : Subtype p → ι)) m)
    (h_next : IsLeFiberMeasure volume volume
      (fun y : ι → ℂ ↦ (fun i : Subtype p ↦ (J *ᵥ y) i, (star y ⬝ᵥ J *ᵥ y).re))
      (fun i : Subtype p ↦ J i j, (J j j).re) (m'.map fun g : U J ↦ g.val.val *ᵥ Pi.single j 1))
    (h_fix : ∀ᵐ g : U J ∂m', ∀ i k : ι, p k → g.val.val i k = (1 : Matrix ι ι ℂ) i k) :
    LeGramFiber J (inclMatrix ℂ (Subtype.val : Subtype q → ι)) (m ∗ₘ m') := by
  set E : Matrix ι (Subtype p) ℂ := inclMatrix ℂ Subtype.val
  have h_join :
      joinCol (subtypeInsertEquiv hj hq) (E, Pi.single j 1) = inclMatrix ℂ Subtype.val := by
    ext i k
    obtain ⟨k | ⟨⟩, rfl⟩ := (subtypeInsertEquiv hj hq).surjective k
    · exact joinCol_inl ..
    · exact (joinCol_inr ..).trans (Pi.single_apply j 1 i)
  have h_products (y : ι → ℂ) : Eᴴ *ᵥ y = fun i : Subtype p ↦ y i :=
    funext fun i ↦ by simp [E, inclMatrix, mulVec, dotProduct, Matrix.one_apply]
  rw [← h_join]
  refine h_first.append_vector _ ?_ (h_fix.mono fun g hg ↦
    (mul_inclMatrix g.val.val _).trans (Matrix.ext fun i k ↦ hg i k k.property))
  -- `mulVec_mulVec` would merge `Eᴴ` and `J` before `h_products` applies.
  simpa [h_products, -mulVec_mulVec] using h_next

end New

end
