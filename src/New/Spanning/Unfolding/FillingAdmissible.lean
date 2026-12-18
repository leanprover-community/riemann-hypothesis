module

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.GroupTheory.Index.Pi
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Filling.Degree
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Filling.MomentRatio
import TauCeti.RepresentationTheory.Automorphic.Bessel.FrameMoment
public import New.Spanning.Unfolding.FrameMass
public import New.Spanning.Unfolding.PoincareSeries
public import New.UpperBound.Seesaw.EdgePairEvaluation
public import New.UpperBound.Size.ShortColumns
import Lib.SiegelWeil.Mass
import New.Spanning.Unfolding.Climbing
import New.Spanning.Unfolding.ReducedGroups

/-!
# Filling data for admissible data: fit to Y₀, Bessel bounds, standing hypotheses

For admissible data `D`, the file shows that the filling data `New.Data.filling` fit the space `Y₀`.
It also shows that they satisfy the standing hypotheses `New.Filling.IsAdmissible`, so that the
general filling theorem applies.

## Main definitions and results

* `New.Data.filling_fits`: the filling data `New.Data.filling` fit the space `Y₀`
  (`New.Filling.Fits`).
* `New.Data.sourceFormCoords`: source forms in coordinates, indexed by pairs (class, Bessel
  coordinate).
* `New.Data.card_besselSystem_le_pow`, `New.Data.card_besselCoord_le_pow`: the Bessel system at one
  place has at most `b ^ (2 k)` coordinates, and their tensor product at most `b ^ (2 k f)`.
* `New.Data.log_filling_besselDegree_mem_Icc`: two-sided bounds for the logarithm of the degree of
  the Bessel systems.
* `New.Data.card_mul_card_classes_mul_prod_le`: the product built from the reduced group order,
  class number, frame masses, dimensions and degrees is at most `(1 + b⁻⁹)` times
  `New.Filling.mainSecondMoment`.

Notions from other files:
* `New.Data.spaceY`: for an index `j`, the hermitian space `Y_j` with its adelic frame, hence its
  lattice `𝖬_j`, chosen as in `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`. Only `j = 0`
  occurs in this file.
* `New.Data.targetParameter`: The entry i (from 0) of the target parameter at v: k/2 − 1 − i for
  i < k − 1, and Δ/2 − w_{i+2−k}(v) otherwise, where Δ/2 = `D.halfGap` and
  w_j(v) = `D.liftWeight j v`.
* `New.Filling.besselDegree`: The product over infinite places of the degrees of the Bessel systems.
* `New.Data.logLevelTarget`: a number `λ`, built from the mean of the `log (D.weight v)`, from
  `log (M rootDisc / 2π)` and from `log b`, with `λ ≤ log N ≤ λ + √(log b)`.
-/

@[expose] public section

noncomputable section

/-! ## Fit to Y₀ and source forms in coordinates -/

namespace New.Data

open Matrix Shape Unitary Units

variable {P : Parameters} (D : Data P)

/-- The graded basis for `Y₀` is the filling lattice basis scaled by `D.latticeScale 0` on the
string. The Bessel factor cancels this scaling on `X₀`. -/
private lemma gradedLatticeBasis_eq_scaled_filling :
    gradedLatticeBasis D.shape.besselIndexEquiv D.ideleA D.piNIdele (D.latticeScale 0) =
      (Unitary.toUnits (D.latticeScale 0) •
          (toBesselH D.shape (D.N : 𝔸f D.E) (scalarFin D.shape.κ (D.latticeScale 0))⁻¹).val *
        D.filling.latticeBasis).val := by
  have h_embed (a : Gf D.E D.shape.κ) : (toBesselH D.shape (D.N : 𝔸f D.E) a).val.val =
      fromBlocks 1 0 0 (fromBlocks (fromBlocks a.val.val 0 0 1) 0 0 1) := rfl
  have h_unit (c : 𝔸f D.E) : (D.latticeScale 0).val * (star (D.latticeScale 0).val * c) = c := by
    simp [← mul_assoc]
  rw [Units.val_mul, Units.val_smul, smul_mul_assoc, h_embed, ← map_inv]
  -- Compare the entries: equal indices give the scalars, by `h_unit`. Otherwise both are 0, as
  -- the string indices `a`, `ϱ`, `2 ϱ - b` for `a, b < ϱ` are different.
  simp [h_unit, ← ext_iff, filling, besselLatticeBasis, fromBlocks_multiply, scalarFin,
    ← Unitary.star_eq_inv, besselIndexEquiv, gradedLatticeBasis, diagonal_apply, smul_def,
    fromBlocks_smul, Matrix.one_apply, Fin.ext_iff, Fin.val_rev]
  and_intros <;> grind

/-- The filling data of D fit the hermitian space Y₀ = `D.spaceY 0` in the sense of
`New.Filling.Fits`. -/
lemma filling_fits :
    D.filling.Fits (D.spaceY 0) D.paramW D.columnCount (D.gradingY 0)
      (scalarFin D.shape.κ (D.latticeScale 0))⁻¹ := by
  -- The finite frame of `Y₀` is `gradedLatticeBasis` times an integral `γ` that is `≡ 1` at the
  -- chosen places, by the choice of `D.spaceY`.
  obtain ⟨γ, hγ_red, (hγ : (D.spaceY 0).xFin.val =
      gradedLatticeBasis D.shape.besselIndexEquiv D.ideleA D.piNIdele (D.latticeScale 0) *
        γ.val.val)⟩ :=
    D.exists_spaceY_xFin_eq 0 D.nat_le_of_hasLogBound
  rw [D.gradedLatticeBasis_eq_scaled_filling] at hγ
  exact
    { isDiscreteSeriesBessel := D.isDiscreteSeriesBessel_filling_besselSystem
      index_eq := rfl
      isIdempotentKernel := D.isCuspKernel_typeKernel_paramW.toIsIdempotentKernel
      exists_point_eq := ⟨γ, fun i w ↦ hγ_red ⟨i, w⟩, toUnits (D.latticeScale 0), ext hγ⟩
      central a := (Seesaw.commute_scalarFin a).inv_left }

/-- The isomorphism that applies the central translation by `D.latticeScale 0` to a source form on
X₀ and takes its values at the class representatives, in the coordinates of the Bessel systems. -/
def sourceFormCoords :
    ↥D.SourceForm ≃ₗ[ℂ] EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) :=
  LinearEquiv.ofBijective (D.centralRep (D.latticeScale 0))
    (D.centralRep.apply_bijective (D.latticeScale 0)) ≪≫ₗ D.filling_fits.sourceFormCoords

end New.Data

/-!
## Bessel systems: number of coordinates, target parameter and degree

`New.Data.targetParameter v i` is numbered from 0, and `f` is the number of infinite places.
-/

section DegreeBounds

open Nat Finset Real TauCeti TauCeti.OneSidedBound

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- At each infinite place `v`, the Bessel system of `D` has at most `(k + a) ^ k` coordinates, `k`
the rank of `X₀`. Their number is the dimension of the representation of `U(X₀)` at `v`, which is
that of a symmetric power of degree at most `a = D.a` of a space of dimension `k`. -/
lemma card_besselSystem_le_add_pow (v : D.Φ) :
    Fintype.card (D.filling.besselSystem v).Index ≤ (D.k + D.a) ^ D.k := by
  -- The coordinates correspond to a basis of the Schur module of weight `D.columnCount v` (`A`,
  -- `A'` are inverse matrices); this weight has no columns of height `2, …, k - 1`, so the basis is
  -- in bijection `e` with the monomials of degree `D.columnCount v 1` in the variables `D.X 0`.
  obtain ⟨A, A', hAA', hA'A, -⟩ := (D.filling_fits.isDiscreteSeriesBessel
    v).exists_conj_rep_eq_schur
  have h_degree : D.columnCount v 1 ≤ D.a := by by_cases hv : v ∈ D.aPlaces <;>
                                                  simp [columnCount, hv]
  have one_lt_k : 1 < D.k := (D.nat_le_of_hasLogBound : 2 ≤ D.k)
  have h_row (i : ℕ) (_ : 0 < i) (hi_lt : i < Fintype.card (D.X 0)) :
      D.columnCount v i = if i = 1 then D.columnCount v 1 else 0 := by
    rw [D.card_X₀] at hi_lt
    by_cases hi_one : i = 1 <;> simp [columnCount, hi_one, hi_lt.ne, hi_lt.not_gt]
  obtain ⟨(e : WeylIndexFamily (fun _ ↦ D.X 0) (fun _ ↦ D.columnCount v) ≃ Monomials (D.X 0)
    (D.columnCount v 1)), -⟩ :=
    exists_equiv_schur_one_row_eq_symPowMatrix (.refl (D.X 0)) (one_lt_k.trans_eq D.card_X₀.symm)
      h_row
  -- There are `choose (k + a' - 1) a'` monomials of degree `a' ≤ a` in `k` variables.
  calc Fintype.card (D.filling.besselSystem v).Index
    _ = #((univ : Finset (D.X 0)).finsuppAntidiag (D.columnCount v 1)) := by
      rw [A'.square_of_invertible A hA'A hAA', ← card_eq_of_equiv_fintype e.symm]
    _ = (D.k + D.columnCount v 1 - 1).choose (D.columnCount v 1) := by
      rw [card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, D.card_X₀]
    _ ≤ (D.k + D.columnCount v 1).choose D.k := by grw [sub_le, choose_symm_add]
    _ ≤ (D.k + D.a) ^ D.k := by grw [choose_le_pow, h_degree]

/-- At each infinite place `v`, the number of coordinates of the Bessel system of `D`, that is the
dimension of the representation of `U(X₀)` at `v`, is at most `b ^ (2 k)`, `k` the rank of `X₀`. -/
lemma card_besselSystem_le_pow (v : D.Φ) :
    (Fintype.card (D.filling.besselSystem v).Index : ℝ) ≤ D.b ^ (2 * D.k) := by
  calc (Fintype.card (D.filling.besselSystem v).Index : ℝ)
    _ ≤ (D.k + D.a : ℝ) ^ D.k := mod_cast D.card_besselSystem_le_add_pow v
    _ ≤ (D.b ^ 2) ^ D.k := pow_le_pow_left₀ (by positivity) D.le_of_hasLogBound _
    _ = D.b ^ (2 * D.k) := (pow_mul _ _ _).symm

/-- The tensor product of the Bessel systems of `D` over the `f` infinite places has at most
`b ^ (2 k f)` coordinates, `k` the rank of `X₀`. -/
lemma card_besselCoord_le_pow :
    (Fintype.card D.filling.BesselCoord : ℝ) ≤ D.b ^ (2 * D.k * D.f) := by
  rw [Fintype.card_pi, Nat.cast_prod]
  calc
    _ ≤ ∏ _v : D.Φ, D.b ^ (2 * D.k) := by
      gcongr with v
      exact D.card_besselSystem_le_pow v
    _ = D.b ^ (2 * D.k * D.f) := by rw [prod_const, Finset.card_univ, ← pow_mul]

/-- For admissible data `D`, let `d` be the number of coordinates of the tensor product of the
Bessel systems, `k` the rank of `X₀`, `f` the number of infinite places and `b = D.b` the weight at
the `b`-places. Then `d ((k - 1)!)^f ≤ (b^{5/4})^{k f}`, where `b^{5/4}` is written `(√√b)^5`. -/
lemma card_besselCoord_mul_factorial_le :
    (Fintype.card D.filling.BesselCoord * (D.k - 1)! ^ D.f : ℝ) ≤ ((√√D.b ^ 5) ^ D.k) ^ D.f := by
  -- Multiply `card_besselSystem_le_add_pow` over the `f` places, with `(k - 1)! ≤ k ^ k` and
  -- `(k + a) * k ≤ √√b ^ 5`.
  have h_coords : Fintype.card D.filling.BesselCoord ≤ ((D.k + D.a) ^ D.k) ^ D.f := by
    simpa [Fintype.card_pi] using prod_le_pow_card univ _ _ fun v _ ↦
      D.card_besselSystem_le_add_pow v
  have h_factorial : (D.k - 1)! ≤ D.k ^ D.k := by grw [sub_le, factorial_le_pow]
  have h_size : (D.k + D.a : ℝ) * D.k ≤ √√D.b ^ 5 := D.le_of_hasLogBound
  calc
    _ ≤ ((D.k + D.a : ℝ) ^ D.k) ^ D.f * ((D.k : ℝ) ^ D.k) ^ D.f := by
      exact_mod_cast Nat.mul_le_mul h_coords (Nat.pow_le_pow_left h_factorial D.f)
    _ = (((D.k + D.a : ℝ) * D.k) ^ D.k) ^ D.f := by simp [mul_pow]
    _ ≤ ((√√D.b ^ 5) ^ D.k) ^ D.f := by gcongr

/-- The logarithm of the degree of the Bessel systems of `D`, plus `f` times the sum of `log l!`
over `k − 1 ≤ l < r`, lies between `∑_v m (k − 1) log W_v` and `∑_v m r (log W_v + 1/x)`. Here `v`
runs over the `f` infinite places, `k` is the rank of `X₀`, `r` is the number of entries of the
target parameter, `m = r - k + 1`, `x` is the parameter `D.x` of the data and `W_v` is
`D.weight v`. -/
lemma log_filling_besselDegree_mem_Icc :
    Real.log D.filling.besselDegree + D.f * ∑ l ∈ Ico (D.k - 1) D.r, Real.log l ! ∈ Set.Icc
      (∑ v : D.Φ, D.m * ((D.k - 1) * Real.log (D.weight v)))
      (∑ v : D.Φ, D.m * (D.r * (Real.log (D.weight v) + D.x⁻¹))) := by
  -- Package each local target row as a `DominantWeight` of rank `(k - 1) + m = r` whose Weyl
  -- dimension is `(D.filling.besselSystem v).deg`, then apply the Tau Ceti degree bound.
  have h_k_pos : 0 < D.k := D.k_pos
  have h_am : D.k - 1 + D.m = D.r := by have := D.r_add_one; omega
  let l (v : D.Φ) : DominantWeight (D.k - 1 + D.m) :=
    DominantWeight.ofRhoShift (fun i ↦ D.targetParameter v i)
      fun _ _ h ↦ D.targetParameter_strictAnti v h
  have h_val (v : D.Φ) (x) : (l v).val x = D.targetParameter v x + x :=
    DominantWeight.ofRhoShift_val _ _ x
  have h_rho (v : D.Φ) (i : Fin (D.k - 1 + D.m)) : (l v).rhoShift i =
      OneSidedBound.targetParameter (D.k - 1 + 1) (D.weight v) ((D.k - 1 + D.m) ^ 8) i := by
    rw [DominantWeight.rhoShift_apply, h_val, add_sub_cancel_right, Data.targetParameter,
      Nat.sub_add_cancel h_k_pos]
    split_ifs with hi
    · rw [targetParameter_of_succ_lt _ _ hi]; omega
    · rw [targetParameter_of_le_succ _ _ (by omega), shiftedWeight, halfGap, ← h_am,
        show (i : ℤ) + 2 - D.k = (i + 1 - D.k : ℕ) + 1 by omega]
      push_cast; ring
  have h_deg (v : D.Φ) : (D.filling.besselSystem v).deg = (weylDimension (l v) : ℝ) := by
    -- Reindex `weylDimensionPoly` via `D.basisNumber` to match `weylDimension_mul_superFactorial`.
    let e : D.RowIndex ≃ Fin (D.k - 1 + D.m) := D.basisNumber.trans (finCongr h_am.symm)
    have h_num := congrArg ((↑) : ℤ → ℝ) (weylDimension_mul_superFactorial (l v))
    simp only [weylDimensionNumerator_eq_prod_prod, h_val] at h_num; push_cast at h_num
    rw [(D.filling_fits.isDiscreteSeriesBessel v).deg_eq, weylDimensionPoly, D.card_rowIndex,
      ← h_am, ← Nat.cast_prod,
      show ∏ i ∈ range (D.k - 1 + D.m), i ! = (D.k - 1 + D.m - 1).superFactorial by
        rw [← Nat.prod_range_succ_factorial, Nat.sub_add_cancel (by have := D.k_le_r; omega)],
      div_eq_iff (mod_cast (Nat.superFactorial_pos _).ne'), h_num]
    refine Fintype.prod_equiv e _ _ fun i ↦ ?_
    rw [← filter_lt_eq_Ioi, prod_filter, prod_filter]
    refine Fintype.prod_equiv e _ _ fun j ↦ ?_
    simp only [paramW_lt_iff, e, Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast]
    exact if_congr Iff.rfl (by push_cast [paramW]; ring) rfl
  have h_bound := log_prod_weylDimension_targetParameter_mem_Icc
    (univ : Finset D.Φ) D.weight l (fun v _ i ↦ h_rho v i)
    (mod_cast (D.le_of_hasLogBound : (3 : ℝ) ^ 8 ≤ D.x).trans_eq D.exp_logX)
    (by exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) D.m_mem.2 2).trans_eq (by
      rw [mul_pow, ← exp_natCast_mul, show (2 : ℕ) * (D.logX / 2) = D.logX by ring, D.exp_logX]
      norm_num : (2 * exp (D.logX / 2)) ^ 2 = (4 * D.natX : ℝ)))
    (h_am.symm ▸ by exact_mod_cast D.r_mem.2.trans_eq (by
      rw [show (5 : ℝ) * D.logX = (5 : ℕ) * D.logX by norm_num, exp_natCast_mul,
        D.exp_logX] : 3 * exp (5 * D.logX) = (3 * D.natX ^ 5 : ℝ)))
    fun v _ ↦ by exact_mod_cast (show (D.natX : ℝ) ^ 43 ≤ D.weight v by
      rw [← D.exp_logX]; exact D.le_of_hasLogBound)
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Real.log (D.k - 1 + j)!), Finset.card_univ,
    Nat.cast_sub h_k_pos, Nat.cast_one, congrArg Nat.cast h_am, one_div, ← D.exp_logX] at h_bound
  rwa [Filling.besselDegree, prod_congr rfl fun v _ ↦ h_deg v, sum_Ico_eq_sum_range,
    show D.r - (D.k - 1) = D.m by omega]

end New.Data

end DegreeBounds

/-!
## Number of classes, mean values and the standing hypotheses

The ratio of the main second moment to the second moment of the Bessel group is computed exactly
(`New.Data.mainSecondMoment_div_identitySecondMoment_eq`). The sizes of the degree, of the ratio of
the masses and of `N` then give the range of this ratio
(`New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc`).
-/

namespace New.Data

open Finset Real Filling Subgroup MulAction Fintype Shape NeZero NumberField

variable {P : Parameters} (D : Data P)

/-- At a place `w` of `D.piNPlaces`, the subgroup of `GL (D.X 0) (ResField w.val)` fixing the
unit vector `e_{k₀}` under inverse transpose, i.e. the matrices whose row `k₀` is `e_{k₀}`. -/
private def reducedRowStabilizer (w : D.piNPlaces) : Subgroup (GL (D.X 0) (ResField w.val)) :=
  (stabilizer _ (Pi.single D.shape.k₀ 1 : D.X 0 → ResField w.1)).comap invTransposeGL.toMonoidHom

/-- The preimage under `New.Filling.inclHFin` of `New.Filling.latticeStabilizer` is the congruence
level subgroup of `U(X₀)` cut out modulo `D.piNPlaces` by `reducedRowStabilizer`: an integral
element lies in it iff its row `k₀` is the unit vector modulo every place of `D.piNPlaces`. -/
private lemma comap_inclHFin_latticeStabilizer_eq_levelOf :
    D.filling.latticeStabilizer.comap D.filling.inclHFin =
      levelOf Subtype.val (pi ⊤ D.reducedRowStabilizer) := by
  ext x
  rw [Subgroup.mem_comap, mem_levelOf, D.filling.inclHFin_mem_latticeStabilizer_iff]
  -- Both sides say that `x` is integral, with a condition on its row `k₀`.
  change (x.val ∈ intGL D.shape.κ (Ô D.E) ∧ ∀ (_ : Unit) (j : D.shape.κ),
    (x.val.val - 1) D.shape.k₀ j ∈ Ô D.E ∙ D.piNIdele.val) ↔ _
  refine exists_prop.symm.trans (exists_congr fun hx : x.val ∈ intGL D.shape.κ (Ô D.E) ↦ ?_)
  -- π divides an integral adele iff it reduces to zero at every place of `D.piNPlaces`, and
  -- `reducedRowStabilizer w` says that the entries `r j` of row `k₀` of `x - 1` reduce to zero at
  -- `w`.
  let r (j : D.shape.κ) : Ô D.E :=
    ⟨x.val.val D.shape.k₀ j, hx.isIntMatrix D.shape.k₀ j⟩ - if j = D.shape.k₀ then 1 else 0
  have h_mem (j : D.shape.κ) : (x.val.val - 1) D.shape.k₀ j ∈ Ô D.E ∙ D.piNIdele.val ↔
      algebraMap (RingOfIntegers D.E) (Ô D.E) D.piN ∣ r j := by
    by_cases hj : j = D.shape.k₀ <;>
      simp [hj, Ne.symm, r, Submodule.mem_span_singleton, dvd_def, Subtype.ext_iff,
        Subring.smul_def, piNIdele] <;>
      exact exists_congr fun _ ↦ and_congr_right' (by rw [mul_comm, eq_comm])
  have h_fix (w : D.piNPlaces) :
      stdLevel.reduceFamily Subtype.val ⟨x, hx⟩ w ∈ D.reducedRowStabilizer w ↔
        ∀ j : D.shape.κ, reduceAt w.val (r j) = 0 := by
    -- The inverse transpose fixes the unit vector iff row `k₀` of the reduction is that vector.
    have h_mem_H (M : GL (D.X 0) (ResField w.val)) : M ∈ D.reducedRowStabilizer w ↔
        (transposeGL M)⁻¹ ∈ stabilizer _ (Pi.single D.shape.k₀ 1 : D.X 0 → ResField w.val) := .rfl
    rw [h_mem_H]
    have h_entry (j : D.shape.κ) : (stdLevel.reduceFamily Subtype.val ⟨x, hx⟩ w).1 D.shape.k₀ j =
        reduceAt w.val ⟨x.val.val D.shape.k₀ j, hx.isIntMatrix D.shape.k₀ j⟩ := rfl
    simp [r, h_entry, funext_iff, Units.smul_def, -reduceAt_eq_zero, sub_eq_zero]
  simp only [Subgroup.mem_pi, h_mem, dvd_iff_reduceAt_eq_zero D.intValuation_piN, h_fix,
    forall_const, ← mem_piNPlaces]
  exact ⟨fun h w _ j ↦ h j w.val w.property, fun h j w hw ↦ h ⟨w, hw⟩ trivial j⟩

/-- The finite points of `U(X₀)` that `New.Filling.inclHFin` sends into the integral group
`New.Filling.latticeStabilizer` have index `(N^k - 1)^f` in the group `New.stdLevel` of integral
points, `N` being the prime level, `k` the rank of `X₀` and `f` the number of infinite places. -/
lemma relIndex_latticeStabilizer :
    (D.filling.latticeStabilizer.comap D.filling.inclHFin).relIndex (stdLevel D.E D.shape.κ) =
      (D.N ^ D.k - 1 : ℝ) ^ D.f := by
  -- The index of a preimage under reduction is the product of the indices of the stabilisers;
  -- each such stabiliser has index `N ^ k - 1`, and there are `f` places.
  rw [D.comap_inclHFin_latticeStabilizer_eq_levelOf,
    relIndex_levelOf (h := ⟨by simp, by simp [D.isSplitLevel_piNPlaces.star_notMem]⟩)]
  simp [TauCeti.subgroup_index_pi_univ, reducedRowStabilizer, index_comap,
    TauCeti.index_stabilizer_vector_eq_card_pow_sub_one, card_ResField,
    D.isSplitLevel_piNPlaces.q_eq, ↓card_X₀, Fin.pos', card_piNPlaces]

/-- The number of classes of level `New.Data.levelX 0` on `U(X₀)` is `|H̄| (N^k - 1)^f` times
the mass `New.mass` in rank `k`, where `H̄` is the image (`New.Filling.reducedImage`) under
reduction of the integral points of `H = besselH`, the copy of `U(X₀)` in the unitary group, `N` is
the prime level and `f` is the number of infinite places. -/
lemma card_classes_eq_card_mul_pow_mul_mass :
    (Fintype.card D.filling.Classes : ℝ) =
      Nat.card (D.filling.reducedImage besselH) * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k := by
  -- The classes have trivial automorphism groups, so their number is the index of `D.levelX 0`
  -- in `stdLevel` times the mass; the index splits along
  -- `D.levelX 0 ≤ (preimage of latticeStabilizer) ≤ stdLevel`.
  rw [card_eq_nat_card]
  refine (card_classes_eq_classSum D.classAut_levelX_zero_eq_bot).trans ?_
  rw [classSum_one_of_le IsLevel.le, classSum_stdRatPoints_eq_mass, card_X₀,
    ← relIndex_mul_relIndex _ (D.filling.latticeStabilizer.comap D.filling.inclHFin) _
      (D.levelX_zero_eq_comap.trans_le (comap_mono (map_subtype_le _)))
      fun x hx ↦ (D.filling.inclHFin_mem_latticeStabilizer_iff.1 hx).1,
    levelX_zero_eq_comap, D.filling.relIndex_comap_principalLevel]
  simp [D.relIndex_latticeStabilizer]

/-- With `fr_v` the frame mass, and `d_v`, `deg_v` the dimension and the degree of the Bessel system
at `v`, the product of the `fr_v d_v ^ 2 / deg_v` is `(∏ fr_v) d ^ 2 / deg`, where `d` and `deg` are
the dimension and the degree of the tensor product of the Bessel systems. -/
lemma prod_frameMass_mul_div_eq :
    ∏ v : D.Φ, D.frameMass v * Fintype.card (D.filling.besselSystem v).Index ^ 2 /
        (D.filling.besselSystem v).deg =
      (∏ v : D.Φ, D.frameMass v) * Fintype.card D.filling.BesselCoord ^ 2 /
        D.filling.besselDegree := by
  rw [prod_div_distrib, prod_mul_distrib, prod_pow, Fintype.card_pi, Nat.cast_prod, besselDegree]

/-- For the filling data of admissible data `D`, let `H̄` be the reduced image of `besselH`, `n_X`
the number of classes, `d_v` and `deg_v` the dimension and the degree of the Bessel system at `v`
and `fr_v` the frame mass. Then `|H̄| n_X ∏ fr_v d_v ^ 2 / deg_v` is at most `(1 + b⁻⁹)` times the
main second moment `(n_X ∏ d_v) ^ 2 / (mass_r ∏ deg_v)`. Here `mass_r` is the mass `New.mass` in the
rank `r` of `Y₀`, and `b = D.b` is the weight at the `b`-places. -/
theorem card_mul_card_classes_mul_prod_le :
    Nat.card (D.filling.reducedImage besselH) * Fintype.card D.filling.Classes *
        ∏ v : D.Φ, D.frameMass v * Fintype.card (D.filling.besselSystem v).Index ^ 2 /
          (D.filling.besselSystem v).deg ≤
      (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment := by
  -- Convert the frame-mass comparison into the weighted Bessel product bound via Tau Ceti.
  have h := (TauCeti.card_mul_prod_frameMass_le
    (fun v : D.Φ ↦ (Fintype.card (D.filling.besselSystem v).Index : ℝ))
    (sub_pos.mp D.pow_sub_one_pos) (prod_nonneg fun v _ ↦ (D.frameMass_pos v).le)
    D.filling.besselDegree_pos.le (mass_pos D.E D.r) D.card_classes_eq_card_mul_pow_mul_mass
    (by rw [mul_assoc (1 + _)]; exact D.prod_frameMass_mul_le)).1
  rw [mainSecondMoment, sourceDim, besselDegree, Shape.r, D.card_rowIndex,
    Fintype.card_pi, Nat.cast_mul, Nat.cast_prod, ← mul_div_assoc]
  exact h

/-- The order of the reduced unipotent group `Ū` of `D.filling`, cast to `ℝ`, is
`M ^ (f * (ϱ * (2 * k + 2 * ϱ + 1)))`. -/
private lemma unipotentOrder_eq :
    (D.filling.unipotentOrder : ℝ) = D.M ^ (D.f * (D.ϱ * (2 * D.k + 2 * D.ϱ + 1))) := by
  rw [unipotentOrder, Shape.k, card_X₀, Nat.cast_pow]
  rfl

/-- The product of `unipotentCovolume` and `frameScaleProd` simplifies by cancelling
`frameScaleProd` and expressing the unipotent row-exponent power of `M` in terms of
`unipotentOrder`. -/
private lemma unipotentCovolume_mul_frameScaleProd_eq :
    D.filling.unipotentCovolume * D.filling.frameScaleProd =
      D.filling.unipotentOrder / (D.N ^ D.k) ^ D.f / volÔ D.E ^ (D.ϱ * (D.ϱ + D.k)) *
        √√|NumberField.discr D.E| ^ D.ϱ := by
  have h_order : ((D.filling.M : ℝ) ^ (2 * (D.ϱ * (D.ϱ + D.k)) + D.ϱ)) ^ D.f =
      D.filling.unipotentOrder := by
    rw [← pow_mul, D.unipotentOrder_eq]
    congr 1
    ring
  -- The factor `frameScaleProd` cancels from the definition of the covolume.
  rw [Filling.unipotentCovolume, div_mul_cancel₀ _ D.filling.frameScaleProd_pos.ne', Shape.k,
    card_X₀, sum_unipotent_row_exponents, div_pow, h_order]
  rfl

/-- For the filling data of admissible data `D`, the scaled Siegel constant `|S̄| |Ū| n_X c_S` is at
most `(1 + b⁻⁹)` times the main second moment `(n_X d)² / (deg mass_r)` times
`deg c^f / vol^n (cov Λ / d)²`. Here `S̄` is the reduced image of the Bessel subgroup `besselS`,
`|Ū| = unipotentOrder`, `n_X` is the number of classes, `c_S = siegelConst`, `b = D.b` is the weight
at the `b`-places, `d` and `deg` are the number of coordinates and the degree of the tensor product
of the Bessel systems, and `mass_r` is the mass in the rank `r` of `Y₀`. Further
`c = openCellConst`, `f` is the number of infinite places, `vol` the volume of the integral finite
adeles, `n` the number of frame vectors, `cov = unipotentCovolume` and `Λ = frameScaleProd`. -/
lemma scaledSiegelConst_le : D.filling.scaledSiegelConst ≤
    (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment * D.filling.besselDegree * D.shape.openCellConst ^
      D.f /
      volÔ D.E ^ D.shape.n * (D.filling.unipotentCovolume * D.filling.frameScaleProd /
        Fintype.card D.filling.BesselCoord) ^ 2 := by
  -- The scaled Siegel constant is the left side of `card_mul_card_classes_mul_prod_le` times
  -- `scale`.
  let scale : ℝ := D.filling.besselDegree * D.shape.openCellConst ^ D.f / volÔ D.E ^ D.shape.n *
    (D.filling.unipotentCovolume * D.filling.frameScaleProd / Fintype.card D.filling.BesselCoord) ^
      2
  have deg_pos : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have cell_pos : 0 < D.shape.openCellConst := D.shape.openCellConst_pos
  have vol_pos : (0 : ℝ) < volÔ D.E := by
    rw [volÔ_eq]
    positivity [rootDiscr_pos D.E]
  have N_pos : (0 : ℝ) < D.N := mod_cast D.N_prime.pos
  have h_siegel : D.filling.siegelConst = (∏ v : D.Φ, D.frameMass v) *
      (D.shape.openCellConst ^ D.f * (√√|NumberField.discr D.E| ^ D.ϱ) ^ 2) /
        (((D.N ^ D.k) ^ D.f) ^ 2 * volÔ D.E ^ (D.ϱ + 1 + 2 * (D.ϱ * (D.ϱ + D.k)))) := by
    rw [D.prod_frameMass_mul_openCellConst_eq, mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  calc
    _ = Nat.card (D.filling.reducedImage besselH) * Fintype.card D.filling.Classes *
        (∏ v : D.Φ, D.frameMass v * Fintype.card (D.filling.besselSystem v).Index ^ 2 /
          (D.filling.besselSystem v).deg) * scale := by
      -- Insert the constants; the powers of N, of the volume and of the discriminant cancel.
      rw [prod_frameMass_mul_div_eq, scaledSiegelConst, card_reducedImage_besselS, h_siegel]
      simp only [scale, D.unipotentCovolume_mul_frameScaleProd_eq, Shape.n]
      push_cast
      field
    _ ≤ (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment * scale :=
      mul_le_mul_of_nonneg_right D.card_mul_card_classes_mul_prod_le (by positivity)
    _ = _ := by ring

/-- Reduction at the chosen places maps the integral group `New.Filling.latticeStabilizer` of the
filling data onto the finite group `New.Filling.ResidueGL`. -/
lemma filling_reduction_surjective : Function.Surjective D.filling.reduction := by
  intro x
  -- A preimage is the lift of the residues of `x`, written in the lattice basis of the filling.
  let lift : stdLevel D.E D.shape.BesselIndex := liftResidue (w := D.chosenPlace) (Sigma.uncurry x)
  obtain ⟨h_mem, h_reduction⟩ := (D.filling_fits.reduction_finiteEquiv_iff lift.val x).mpr
    ⟨lift.property, reduceFamily_liftResidue (w := D.chosenPlace) (Sigma.uncurry x)⟩
  exact ⟨⟨D.filling_fits.finiteEquiv lift.val, h_mem⟩, h_reduction⟩

/-- The main second moment of the filling data, divided by their identity second moment, is
`d (N ^ k - 1) ^ f mass_k / (deg mass_r |Ū|)`. Here `d` and `deg` are the number of coordinates and
the degree of the tensor product of the Bessel systems, `mass_l` is the mass in rank `l`, and `|Ū|`
is the order `unipotentOrder` of the reduced unipotent group; `N` is the prime level, `k` and `r`
are the ranks of `X₀` and `Y₀`, and `f` is the number of infinite places. -/
lemma mainSecondMoment_div_identitySecondMoment_eq :
    D.filling.mainSecondMoment / D.filling.identitySecondMoment =
      Fintype.card D.filling.BesselCoord * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k /
        (D.filling.besselDegree * mass D.E D.r * D.filling.unipotentOrder) := by
  have h_rank : D.shape.r = D.r := D.card_rowIndex
  have card_image_ne_zero : (Nat.card (D.filling.reducedImage besselH) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h_dim : (D.filling.sourceDim : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_pos Fintype.card_pos Fintype.card_pos).ne'
  calc
    _ = D.filling.sourceDim / (Nat.card (D.filling.reducedImage besselS) *
        (D.filling.besselDegree * mass D.E D.r)) := by
      rw [mainSecondMoment, identitySecondMoment, h_rank]
      field_simp
    _ = _ := by
      rw [sourceDim, card_reducedImage_besselS, Nat.cast_mul, Nat.cast_mul,
        card_classes_eq_card_mul_pow_mul_mass]
      field_simp

/-- For admissible data `D`, the ratio of the main second moment to the identity second moment lies
between `b ^ (11 k f)` and `(M / b ^ 6) ^ (k f)`. Here `b = D.b` is the weight at the `b`-places,
`M = p₀ p₁` is the principal level, `k` the rank of `X₀` and `f` the number of infinite places. -/
theorem mainSecondMoment_div_identitySecondMoment_mem_Icc :
    D.filling.mainSecondMoment / D.filling.identitySecondMoment ∈
      Set.Icc (D.b ^ (11 * (D.k * D.f))) ((D.M / D.b ^ 6) ^ (D.k * D.f)) := by
  -- Express the moment ratio as the scalar quotient bounded by `fillingMomentQuotient_mem_Icc`.
  have h_mass_k_pos := mass_pos D.E D.k
  have h_mass_r_pos := mass_pos D.E D.r
  refine Set.mem_of_eq_of_mem ?_ (TauCeti.OneSidedBound.fillingMomentQuotient_mem_Icc
    (N := D.N) (rd := D.rootDisc) (F := ∑ i ∈ Ico D.k D.r, log (i.factorial : ℝ))
    (W := ∑ v : D.Φ, log (D.weight v)) (x := D.x)
    D.m_eq_two_mul_varrho_add_two D.r_add_one D.nat_le_of_hasLogBound
    (by rw [log_exp]; exact D.le_of_hasLogBound) ⟨D.le_of_hasLogBound, D.le_of_hasLogBound⟩
    ⟨D.le_of_hasLogBound, D.le_of_hasLogBound⟩ (mod_cast D.N_prime.two_le)
    D.filling.besselDegree_pos (div_pos h_mass_r_pos h_mass_k_pos)
    (Fintype.card_pos (α := D.filling.BesselCoord)) D.le_of_hasLogBound ?_
    (by rw [TauCeti.ThetaLift.logLevelMin_def, log_exp]; exact D.log_N_mem_Icc_logLevelTarget)
    ?_ ?_ ?_)
  · -- Match the moment ratio with the scalar quotient via the unipotent-order exponent `k + r`.
    rw [mainSecondMoment_div_identitySecondMoment_eq, D.unipotentOrder_eq,
      show D.f * (D.ϱ * (2 * D.k + 2 * D.ϱ + 1)) = D.f * D.ϱ * (D.k + D.r) by
        rw [D.r_eq_k_add_two_mul_varrho_add_one]; ring]; field_simp
  · -- Sum of logarithmic weights lies in `[0, f log b]`.
    exact ⟨sum_nonneg fun v _ ↦ log_nonneg D.le_of_hasLogBound,
      (sum_le_sum fun v _ ↦ log_le_log (HasLogBound.pos D) (D.weight_le_b v)).trans_eq
        (by rw [sum_const, Finset.card_univ, nsmul_eq_mul])⟩
  · -- Split off the `(k - 1)!` term from the Bessel degree bound.
    have h := D.log_filling_besselDegree_mem_Icc
    rw [sum_eq_sum_Ico_succ_bot (by have := D.k_pos; have := D.k_le_r; omega),
      Nat.sub_add_cancel D.k_pos, add_comm (log ((D.k - 1).factorial : ℝ))] at h
    simp only [← mul_assoc, ← mul_sum, sum_add_distrib, sum_const, Finset.card_univ, nsmul_eq_mul,
      ← div_eq_mul_inv] at h; exact h
  · -- Telescope the mass-ratio sum and evaluate the arithmetic sums over `Ico k r`.
    have h_m : (D.m : ℝ) = 2 * D.ϱ + 2 := mod_cast D.m_eq_two_mul_varrho_add_two
    have h_r : (D.r : ℝ) = D.k + 2 * D.ϱ + 1 := mod_cast D.r_eq_k_add_two_mul_varrho_add_one
    have h_sum := D.abs_sum_log_mass_ratio_sub_le
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, ← sum_mul, nsmul_eq_mul,
      sum_Ico_sub (fun i ↦ log (mass D.E i)) D.k_le_r,
      ← log_div h_mass_r_pos.ne' h_mass_k_pos.ne', D.sum_Ico_k_r_cast, D.cast_card_Ico_k_r] at h_sum
    refine (le_of_eq_of_le (congrArg abs (by rw [h_m, h_r]; ring)) h_sum).trans ?_
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + D.b⁻¹ ^ 9),
      pow_le_one₀ (n := 9) (by positivity) (inv_le_one_of_one_le₀ (D.le_of_hasLogBound : 1 ≤ D.b)),
      show (1 : ℝ) ≤ D.f from D.le_of_hasLogBound,
      show (0 : ℝ) ≤ 2 * (D.f * (2 / D.N)) by positivity]
  · -- Logarithmic form of `card_besselCoord_mul_factorial_le`.
    have h_log := log_le_log (by positivity) D.card_besselCoord_mul_factorial_le
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow,
      log_sqrt (sqrt_nonneg _), log_sqrt (exp_nonneg _), log_exp] at h_log
    rw [log_exp]; push_cast at h_log; linarith

/-- The prime level `N` is at most `b ^ (60 n)`, where `n` is `D.shape.n`. -/
lemma N_le_pow : (D.N : ℝ) ≤ D.b ^ (60 * D.shape.n) := by
  have h_log : log D.N ≤ 30 * (2 * D.ϱ + 2) * D.logB := by
    simpa [D.m_eq_two_mul_varrho_add_two] using D.log_N_mem_Icc.2
  rw [← log_le_log_iff (Nat.cast_pos.2 D.N_prime.pos) (by positivity), log_pow, log_exp]
  push_cast
  linarith

/-- Replacing `N ^ k` by `N ^ k - 1` loses at most the factor `b`, as both `b` and `N ^ k` are at
least `2`. -/
lemma pow_div_le_pow_sub_one : (D.N : ℝ) ^ D.k / D.b ≤ D.N ^ D.k - 1 := by
  have two_le_b : 2 ≤ D.b := D.le_of_hasLogBound
  have two_le_pow : (2 : ℝ) ≤ D.N ^ D.k :=
    mod_cast D.N_prime.two_le.trans (Nat.le_self_pow D.k_pos.ne' _)
  calc (D.N : ℝ) ^ D.k / D.b ≤ D.N ^ D.k / 2 := by gcongr
    _ ≤ D.N ^ D.k - 1 := by linarith

/-- The filling data of `D` satisfy the standing hypotheses `New.Filling.IsAdmissible`: the level
is the preimage of the principal level, reduction is onto, and the size inequalities hold. -/
instance : D.filling.IsAdmissible := by
  have h_energy : 0 < D.filling.identitySecondMoment :=
    mul_pos (Nat.cast_pos.2 Nat.card_pos)
      (Nat.cast_pos.2 (Nat.mul_pos Fintype.card_pos Fintype.card_pos))
  have h_rank : D.shape.k = D.k := D.card_X₀
  have h_b : D.filling.b = D.b := rfl
  have h_varpi (v : InfinitePlace D.E) : ‖Φ v D.filling.deltaE.val‖ = v
    (P.deltaE D.towerExp).val :=
    PlaceEmbedding.norm_apply v _
  have h_kappa (v : InfinitePlace D.E) :
      |D.filling.realM v| = D.M * v (P.deltaE D.towerExp).val / (2 * π) := by
    rw [abs_realM_eq, ← h_varpi v]
    rfl
  exact
    { sourceLevel_eq := D.levelX_zero_eq_comap
      reduction_surjective := D.filling_reduction_surjective
      norm_deltaE_le := fun v ↦ by
                  rw [h_varpi v, h_b]
                  exact (D.apply_deltaE_mem_Icc v).2
      one_le_abs_realM := fun v ↦ D.le_of_hasLogBound.trans_eq (h_kappa v).symm
      abs_realM_le := fun v ↦ by
        rw [h_kappa v, h_b]
        exact D.le_of_hasLogBound
      N_le := D.N_le_pow
      mul_identitySecondMoment_le := by
                    rw [h_rank]
                    exact (le_div_iff₀ h_energy).1
                      D.mainSecondMoment_div_identitySecondMoment_mem_Icc.1
      mainSecondMoment_le := by
              rw [h_rank]
              exact (div_le_iff₀ h_energy).1 D.mainSecondMoment_div_identitySecondMoment_mem_Icc.2
      card_besselCoord_le := by
        rw [h_rank]
        exact D.card_besselCoord_le_pow
      le_relIndex := by
        rw [D.relIndex_latticeStabilizer, h_rank]
        exact pow_le_pow_left₀ (by positivity) D.pow_div_le_pow_sub_one _
      scaledSiegelConst_le := D.scaledSiegelConst_le }

end New.Data

end
