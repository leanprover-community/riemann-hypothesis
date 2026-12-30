module

import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.SkewHermitian
public import Lib.DiscreteSeries.Haar.CayleyChart
public import Lib.DiscreteSeries.Haar.GramCoordinates
import Lib.General.Analysis.GaussianIntegral

/-!
# Numbering the basis

Tau Ceti's theorems on the unitary group `U(J)` are for matrices indexed by `Fin r`, and they
measure hermitian matrices by `TauCeti.hermitianLebesgue`. In this project the basis is indexed by
any finite type, and hermitian matrices have the real coordinates `New.hermOfReal`. This file
translates.

* `New.exists_measurePreserving_hermitianEquiv`: the real coordinates of hermitian matrices, with
  the basis numbered, carry Lebesgue measure to `TauCeti.hermitianLebesgue`.
* `New.reindexU`: numbering the basis identifies `U(J)` with the unitary group of the reindexed
  form.
* `New.measurePreserving_reindexU`: it carries the measure of `U(J)` to Tau Ceti's Cayley measure
  divided by `volU r`, the volume of the compact unitary group.
-/

@[expose] public section

noncomputable section

namespace New

open Matrix MeasureTheory Measure Complex Fintype ENNReal Norms.L2Operator

variable {n m l k : Type}

/-- Reindexing rows and columns, as a homeomorphism. -/
def matrixReindexHomeomorph (R : Type) [TopologicalSpace R] (e₁ : n ≃ m) (e₂ : l ≃ k) :
    Matrix n l R ≃ₜ Matrix m k R where
  toEquiv := Matrix.reindex e₁ e₂
  continuous_toFun := continuous_id.matrix_reindex e₁ e₂
  continuous_invFun := continuous_id.matrix_reindex e₁.symm e₂.symm

@[simp]
theorem matrixReindexHomeomorph_apply {R : Type} [TopologicalSpace R] (e₁ : n ≃ m) (e₂ : l ≃ k)
    (A : Matrix n l R) : matrixReindexHomeomorph R e₁ e₂ A = A.submatrix e₁.symm e₂.symm := rfl

/-- Reindexing the rows and columns of a matrix preserves Lebesgue measure. -/
theorem measurePreserving_matrixReindex {R : Type} [Fintype n] [Fintype m] [Fintype l] [Fintype k]
    [TopologicalSpace R] [MeasureSpace R] [SigmaFinite (volume : Measure R)] (e₁ : n ≃ m)
    (e₂ : l ≃ k) : MeasurePreserving (matrixReindexHomeomorph R e₁ e₂) :=
  volume_preserving_submatrix e₁.symm e₂.symm

variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The case of `exists_measurePreserving_hermitianEquiv` in which the basis is already numbered.
The orthogonal change on each off-diagonal pair preserves the Gaussian integral. -/
private theorem exists_measurePreserving_hermitianEquiv_fin (k : ℕ) :
    ∃ e : Matrix (Fin k) (Fin k) ℝ ≃ₜ selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ),
      MeasurePreserving e volume (TauCeti.hermitianLebesgue k) ∧
        ∀ t, (e t : Matrix (Fin k) (Fin k) ℂ) = hermOfReal t := by
  let H : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) :=
    (-I • skewOfReal).codRestrict _ fun t ↦ conjTranspose_hermOfReal t
  let C := TauCeti.hermitianCoordinates k
  let L := C.toLinearMap.comp H
  have hpair (t : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
      L t (i, j) ^ 2 + L t (j, i) ^ 2 = t i j ^ 2 + t j i ^ 2 := by
    wlog hij : i ≤ j generalizing i j
    · simpa only [add_comm] using this j i (le_of_not_ge hij)
    rcases hij.eq_or_lt with rfl | hij
    · simp [L, C, H, skewOfReal, Complex.mul_re, Complex.mul_im]
    · simp [L, C, H, hij, hij.le, hij.ne, skewOfReal, Complex.mul_re, Complex.mul_im, div_pow]
      ring
  have hnorm (t : Matrix (Fin k) (Fin k) ℝ) :
      ∑ p, L t p ^ 2 = ∑ i, ∑ j, t i j ^ 2 := by
    have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hpair t i j
    simp only [Finset.sum_add_distrib] at h
    rw [Finset.sum_comm (f := fun i j ↦ L t (j, i) ^ 2),
      Finset.sum_comm (f := fun i j ↦ t j i ^ 2)] at h
    rw [Fintype.sum_prod_type]
    linarith only [h]
  have hrank : Module.finrank ℝ (Matrix (Fin k) (Fin k) ℝ) =
      Module.finrank ℝ (Fin k × Fin k → ℝ) := by simp [Module.finrank_matrix]
  obtain ⟨E, hE, hE_apply⟩ := HasGaussianIntegral.exists_measurePreserving_equiv L hnorm hrank
  refine ⟨E.symm.toContinuousLinearEquiv.toHomeomorph.trans C.symm.toHomeomorph,
    (TauCeti.measurePreserving_hermitianCoordinates_symm k).comp
      (hE.symm E.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv), fun t ↦ ?_⟩
  change ((C.symm (E.symm t)) : Matrix (Fin k) (Fin k) ℂ) = hermOfReal t
  rw [show E.symm t = C (H t) from congrFun hE_apply t, C.symm_apply_apply]
  rfl

/-- `hermOfReal`, with the basis numbered by `e`, as a homeomorphism onto the hermitian matrices of
size `k` that carries Lebesgue measure to Tau Ceti's `hermitianLebesgue`. -/
theorem exists_measurePreserving_hermitianEquiv {k : ℕ} (e : n ≃ Fin k) :
    ∃ φ : Matrix n n ℝ ≃ₜ selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ),
      MeasurePreserving φ volume (TauCeti.hermitianLebesgue k) ∧
        ∀ t, (φ t : Matrix (Fin k) (Fin k) ℂ) = Matrix.reindex e e (hermOfReal t) := by
  obtain ⟨F, hF, hF_apply⟩ := exists_measurePreserving_hermitianEquiv_fin k
  refine ⟨(matrixReindexHomeomorph ℝ e e).trans F, hF.comp (measurePreserving_matrixReindex e e),
    fun t ↦ (hF_apply _).trans ?_⟩
  ext i j
  simp [hermOfReal, skewOfReal]

/-- Lebesgue measure on the skew-hermitian matrices is Lebesgue measure in the coordinates of
`skewOfReal`. -/
private theorem skewHermitianLebesgue_eq_map (k : ℕ) :
    TauCeti.skewHermitianLebesgue k = volume.map (skewCoordEquiv (ι := Fin k)).symm := by
  obtain ⟨F, hF, hF_apply⟩ := exists_measurePreserving_hermitianEquiv_fin k
  rw [TauCeti.skewHermitianLebesgue_def, ← hF.map_eq]
  refine (map_map (LinearMap.continuous_of_finiteDimensional
    (LinearEquiv.toLinearMap _)).measurable hF.measurable).trans
    (congrArg (Measure.map · volume) ?_)
  funext t
  apply Subtype.ext
  change _ = skewOfReal t
  simp [hF_apply, hermOfReal, smul_smul]

/-- Reindexing the basis takes a hermitian involution to a hermitian involution. -/
instance IsHermitianInvolution.reindex (J : Matrix n n ℂ) [IsHermitianInvolution J] (e : n ≃ m) :
    IsHermitianInvolution (Matrix.reindex e e J) where
  isHermitian := (IsHermitianInvolution.isHermitian (J := J)).submatrix _
  mul_self := by
    change J.submatrix e.symm e.symm * J.submatrix e.symm e.symm = 1
    rw [submatrix_mul_equiv, IsHermitianInvolution.mul_self (J := J), submatrix_one_equiv]

/-- Reindexing the basis identifies `U J` with the unitary group of the reindexed form. -/
def reindexU (J : Matrix n n ℂ) [IsHermitianInvolution J] (e : n ≃ m) :
    U J ≃ₜ U (Matrix.reindex e e J) where
  toEquiv := (Units.mapEquiv (reindexAlgEquiv ℂ ℂ e).toMulEquiv).toEquiv.subtypeEquiv fun g ↦ by
    change g ∈ unitaryGroupOf J ↔ _ ∈ unitaryGroupOf (Matrix.reindex e e J)
    rw [mem_unitaryGroupOf_iff, mem_unitaryGroupOf_iff, ← (Matrix.reindex e e).injective.eq_iff]
    simp [star_eq_conjTranspose, submatrix_mul_equiv]
  continuous_toFun := continuous_U_iff_matrix.2 (isClosedEmbedding_U.continuous.matrix_reindex e e)
  continuous_invFun := continuous_U_iff_matrix.2
    (isClosedEmbedding_U.continuous.matrix_reindex e.symm e.symm)

private theorem cayleyDenom_reindex (J : Matrix n n ℂ) (e : n ≃ m) (y : Matrix n n ℝ) :
    cayleyDenom (Matrix.reindex e e J) (Matrix.reindex e e y) =
      Matrix.reindex e e (cayleyDenom J y) := by
  have h : skewOfReal (Matrix.reindex e e y) = Matrix.reindex e e (skewOfReal y) := by
    ext i j
    simp [skewOfReal]
  rw [cayleyDenom, cayleyDenom, h]
  simp [inv_submatrix_equiv, submatrix_mul_equiv, submatrix_sub, submatrix_smul]

variable (J : Matrix n n ℂ) [IsHermitianInvolution J]

private theorem reindexU_cayleyChart (e : n ≃ m) (y : Matrix n n ℝ) :
    reindexU J e (cayleyChart J y) = cayleyChart (Matrix.reindex e e J) (Matrix.reindex e e y) := by
  apply unitaryGroupOf.ext
  change Matrix.reindex e e ((2 : ℂ) • (cayleyDenom J y)⁻¹ - 1) = (2 : ℂ) • (cayleyDenom _ _)⁻¹ - 1
  rw [cayleyDenom_reindex]
  simp [inv_submatrix_equiv, submatrix_sub, submatrix_smul]

/-- Reindexing the basis preserves the measure of the unitary group: the Cayley charts and their
densities correspond. -/
private theorem measurePreserving_reindexU_volume (e : n ≃ m) :
    MeasurePreserving (reindexU J e) := by
  refine ⟨(reindexU J e).continuous.measurable, ext_of_lintegral _ fun f hf ↦ ?_⟩
  let r := matrixReindexHomeomorph ℝ e e
  have hr : MeasurePreserving r volume volume := measurePreserving_matrixReindex e e
  have h_det (y : Matrix n n ℝ) :
      (cayleyDenom (Matrix.reindex e e J) (r y)).det = (cayleyDenom J y).det :=
    (congrArg det (cayleyDenom_reindex J e y)).trans (det_reindex_self e _)
  have h_dom : r ⁻¹' {y | (cayleyDenom (Matrix.reindex e e J) y).det ≠ 0} =
      {y | (cayleyDenom J y).det ≠ 0} := by
    ext y
    exact not_congr (h_det y ▸ Iff.rfl)
  rw [lintegral_map hf (reindexU J e).continuous.measurable, lintegral_eq_cayleyChart,
    lintegral_eq_cayleyChart, ← hr.setLIntegral_comp_preimage_emb r.measurableEmbedding, h_dom]
  refine lintegral_congr fun y ↦ ?_
  rw [reindexU_cayleyChart]
  simp only [cayleyDensity, h_det, det_reindex_self, card_congr e]
  rfl

/-- Numbering the basis carries the measure of `U J` to Tau Ceti's Cayley measure divided by the
volume of the compact unitary group. -/
theorem measurePreserving_reindexU :
    MeasurePreserving (reindexU J (equivFin n)) volume
      ((ENNReal.ofReal (volU (card n)))⁻¹ • unitaryGroupOf.cayleyMeasure
        (Matrix.reindex (equivFin n) (equivFin n) J) (TauCeti.skewHermitianLebesgue (card n))) := by
  have h := haarU_eq_smul_cayleyMeasure (Matrix.reindex (equivFin n) (equivFin n) J)
  rw [← skewHermitianLebesgue_eq_map, card_fin] at h
  rw [← h]
  exact measurePreserving_reindexU_volume J _

end New

end
