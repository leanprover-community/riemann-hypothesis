module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Ring.IsFormallyReal
public import New.OneLift.ComparisonOperator.LineCoordinates
public import New.UpperBound.Kernels.DefiniteKernelSize
import Lib.GLn.SchurModule.SchurNorm
import Lib.General.LinearAlgebra.MatrixNormBounds
import New.Determinant.Twist.FitTwists
import New.UpperBound.Kernels.ThetaLiftGauge
import New.UpperBound.Size.Estimates

/-!
# The first factors: P_V along W_j and W^add, integrality and size

Fix admissible data `D`, a tame character `ϑ` and an index `1 ≤ j ≤ m`. Write `E^n` for
the standard definite space of rank `n`, V″ for the one on `New.Data.FirstFactorIndex` and
W^add = E^{3m−j} ⊕ W♭ ⊕ E^{3m} for the one on `New.Data.AddedIndex`. Throughout, k = `D.k`,
m = `D.m`, M = `D.M`, and W_j is the space on `D.RowIndex` with r₊ = `D.posRank j` = k + j − 1
plus signs. This file writes P_V as a sum of products of a polynomial in X and a coordinate of
ζ(z), where X are the variables in the positive basis vectors of W_j and z those in W^add. Each
value of Υ is a double class sum of products of three theta kernels of definite spaces, and this
file bounds these kernels. By `New.Data.exists_isIntegralAndSmall_leftSideSeries`, for one constant
`c″ ≠ 0` the first factors φ″, the complex conjugates of c″Υ, are integral away from the norm of Q
and, if Q is empty, all their images under automorphisms of ℂ are small
(`New.Data.IsIntegralAndSmall`).

## Main definitions and results

* `New.Data.renameRowsCols_stackedDetProd_eq_sum`: P_V as a sum of products of a polynomial in X and
  a coordinate of ζ(z).
* `New.Data.exists_isIntegralAndSmall_leftSideSeries`: for 1 ≤ j ≤ m there is one c ≠ 0, independent
  of i, ϑ and h, such that every first factor y = conj (c · Υ) is integral and small in the sense of
  `New.Data.IsIntegralAndSmall`.

Notions from other files:
* `New.toPoly`, `New.weylNormSq`: the polynomial of a coordinate vector of weight κ, and the squared
  norm of the vector for the Gram matrix of κ. Here `κ τ h` counts the columns of height `h` at `τ`.
* `New.Data.FirstFactorIndex`: the indices of W_j, (E^j)⁻, E^{3m−j} and W♭ = E^{6m+1}.
* `New.Data.TameChar`, `New.Data.twistModulus`: a character `ϑ` of U(1)(𝔸) of weight 0 with tame
  part on a finite set Q = `ϑ.Q` of places, and the moduli ϖ^c Q.
* `New.Data.stackedDetProdCoords`: the coordinates of the polynomial map ζ.
* `New.Data.leftSideSeries`: the series Υ, built from theta kernels of definite spaces.

## Relation to the literature

The first factors enter the comparison of twisted theta forms on U(W_j) with twist-free ones,
`New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` in
`New.OneLift.ComparisonOperator.ThreeExchanges`: for every twist, an explicit theta form times a
number is a twist-free function, and the squared modulus of the number is a constant independent of
the twist divided by a product of squared Hecke L-values and powers of norms of places. This file
proves that the first factors are integral off the conductor and small when untwisted. The rank one
case (the lift is a scalar of square modulus an L-value), twisting on a square block and integral
theta data are known in the literature. Related work: T. Yang, Theta liftings and Hecke L-functions,
1997; Böcherer–Schmidt, p-adic measures attached to Siegel modular forms, 2000; Harris–Li–Skinner,
The Rallis inner product formula and p-adic L-functions, 2005.
-/

@[expose] public section

noncomputable section

/-!
## The product of determinants as a sum of products, along W_j and W^add
-/

section LineLeftSide

open Matrix MvPolynomial New Rows Finset

/-- The column renaming `f ∘ D.rowIndexOfNumber ∘ Fin.val ⊕ᵥ g` factors through `inFirstCols`:
the first columns go to the letters of sign `1` on `D.RowIndex` placed by `f`, and the remaining
columns go to the variables on `AddedIndex j` placed by `g`. -/
private lemma New.Data.renameRowsCols_eq_aevalTower_comp_inFirstCols {P : Parameters} {D : Data P}
    (j : D.LiftIndex) {n : Type*} (f : D.RowIndex → n) (g : AddedIndex j → n) :
    renameRowsCols (id : FirstFactorIndex j → FirstFactorIndex j)
        (f ∘ D.rowIndexOfNumber ∘ Fin.val ⊕ᵥ g) =
      (aevalTower (renameRowsCols id g) fun x : ((_ : D.Φ) × FirstFactorIndex j) × ℕ ↦
          renameRowsCols id f (fockLetters (D.signsW j) (untwistedDescentPair j).numbering 1
            (.X x))).comp
        (inFirstCols (Φ := D.Φ) (p := D.posRank j)) := by
  ext1 ⟨τ, a, s | s⟩
  · -- exactly one index has sign `1` and number `s`, namely `D.rowIndexOfNumber s`
    simp only [rename_X, Prod.map_apply, id_eq, Sum.elim_inl, Function.comp_apply,
      fockLetters, descentPair, Int.pred_toNat, aeval_X, map_sum, inFirstCols,
      AlgHom.coe_comp, aevalTower_X]
    rw [sum_eq_single] <;> grind [rowIndexOfNumber, D.basisNumber.eq_symm_apply, signsW]
  · simp [inFirstCols]

/-- The determinant product `New.Rows.stackedDetProd` of the matrices `New.Data.constantRows` for
the short basis `D.shortRows i` at the class chosen by `i` has its columns renamed. `f` renames the
positive indices of W_j, the space of the `j`-th lift with indices `D.RowIndex`. `g` renames the
indices `AddedIndex j` of W^add. The result equals the sum over `l` of the products of two factors:
the letter polynomial (`New.letterPoly`) of the `l`-th unit vector in the letters of sign `1`,
renamed by `f`, and the `l`-th coordinate `New.Data.stackedDetProdCoords`, renamed by `g`. -/
lemma New.Data.renameRowsCols_stackedDetProd_eq_sum {P : Parameters} {D : Data P}
    (j : D.LiftIndex) (i : D.RowChoice) {n : Type*} (f : D.RowIndex → n) (g : AddedIndex j → n) :
    renameRowsCols id (f ∘ D.rowIndexOfNumber ∘ Fin.val ⊕ᵥ g)
        (stackedDetProd (posEquiv j) (constantRows j i (D.shortRows i))) =
      ∑ l : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus,
        renameRowsCols id f (letterPoly (D.signsW j) (untwistedDescentPair j).numbering 1
            (untwistedDescentPair j).colsPlus (Pi.single l 1)) *
          renameRowsCols id g (stackedDetProdCoords j i (D.shortRows i) l) := by
  -- The renaming factors through `inFirstCols` (`renameRowsCols_eq_aevalTower_comp_inFirstCols`).
  have rename_eq := renameRowsCols_eq_aevalTower_comp_inFirstCols j f g
  -- `toPoly_stackedDetProdCoords` expands `inFirstCols (stackedDetProd …)` in the basis
  -- `nablaBasis` with coordinates `stackedDetProdCoords`; both sides become the same double sum, up
  -- to the order of summation.
  rw [rename_eq]
  simp only [AlgHom.coe_comp, Function.comp_apply, ← toPoly_stackedDetProdCoords, toPoly,
    Matrix.map, LinearMap.coe_comp, mulVecBilin_apply, Fintype.linearCombination_apply, mulVec,
    dotProduct, of_apply, nablaBasis, tableauPoly, minor, smul_eq_C_mul, map_sum,
    map_intCast, sum_mul, map_mul, aevalTower_C, map_prod, AlgHom.map_det, AlgHom.mapMatrix_apply,
    aevalTower_X, mul_right_comm _ (rename _ _), letterPoly, AlgHom.coe_toLinearMap,
    mulVec_single, MulOpposite.op_one, col_of, one_smul]
  exact sum_comm

end LineLeftSide

/-!
## Integrality and size of the first factors

Each value of Υ is a double class sum of products of three theta kernels of definite pairs, to which
`New.Rows.exists_ne_zero_isModKernelScale` applies; the third is evaluated on the polynomial
coordinates `New.Data.stackedDetProdCoords`, whose degree and denominator come from
`New.Data.exists_isHomogeneousOverEntries_smul_stackedDetProdCoords`.

`New.weylGauge κ e h y ≤ 1` says that `y` is `p`-integral for the lattice at `h`, read through the
embedding `ιₚ : ℂ → ℂ_[p]` given by the instance `[PadicPlace p]`.
-/

namespace New.Data

open Real Matrix Finset Rows MvPolynomial Ideal ComplexConjugate Sum Fintype NeZero RingHom

variable {P : Parameters} {D : Data P} {ϑ : D.TameChar} (j : D.LiftIndex)

/-- With `M = D.M`, the integer `ϑ.normQ * M ^ c` lies in the ideal of the modulus
`D.twistModulus ϑ c`: the `c`-th power of the product of the chosen places (the places
`D.chosenPlace` of the data) times the product of the places in `ϑ.Q`. -/
lemma normQ_mul_M_pow_mem_modulus {c : ℕ} :
    ↑(ϑ.normQ * D.M ^ c) ∈ (D.twistModulus ϑ c).ideal := by
  -- The chosen primes have product `D.piM`, a factor of `D.M`.
  have hM_dvd : D.piM ^ c ∣ (D.M : NumberField.RingOfIntegers D.E) ^ c :=
    pow_dvd_pow_of_dvd (Dvd.intro _ D.piM_mul_star) c
  rw [Nat.cast_mul, Nat.cast_pow, mul_comm]
  exact D.mul_normQ_mem_twistModulus ϑ hM_dvd
