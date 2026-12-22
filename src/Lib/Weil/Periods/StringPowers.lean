module

public import Lib.Weil.Periods.PointLattice
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Basic

/-!
# The string of a graded space as the powers `𝔢 ^ i`

The orthogonal complement of `X` in a graded space with a string of `s` vectors behaves like
`E[𝔢] / (𝔢 ^ s)`: the vector called `𝔢 ^ i` is `New.Grading.stringPower`, a multiple of the string
vector with number `i`. That vector has grade `s - 1 - 2 * i`.

* `New.Grading.stringMap_mulVec_stringPower`: the map `New.Grading.stringMap` between neighbouring
  spaces is the projection `E[𝔢] / (𝔢 ^ s) → E[𝔢] / (𝔢 ^ (s - 1))`.
* `New.Grading.exists_stringSum_eq`, `New.Grading.stringMapFin_stringSum`: over the finite adeles
  the `𝔢 ^ i` span the complement `New.Grading.stringSpace` of `X` (the span of the string
  vectors, onto which `New.Grading.stringProj` projects), and `New.Grading.stringMapFin` keeps the
  coordinates in `𝔢 ^ i` for `i < s - 1`.

Notions from other files:
* `New.Space E ι ε`: a hermitian matrix `V.J` over `E`, indexed by `ι`, with an adelic point;
* `New.Grading V N X s`: an identification `X ⊕ Fin s ≃ ι` under which string vector `i` pairs only
  with string vector `s - 1 - i`, to `1` (to `-N` in the middle), a constant `c = star c ≠ 0`, and
  the fact `N = star N ≠ 0`;
* `New.Grading.stringMap`, `New.Grading.stringMapFin`: the map that kills `X` and the string vector
  `s - 1` and keeps the number of any other string vector, up to a factor, and its part at the
  finite adeles;
-/

@[expose] public section

open Matrix

noncomputable section

namespace New.Grading

variable {E X X' ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [DecidableEq X] [DecidableEq X']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  (Y : Grading V N X s)

/-- The coefficient of `𝔢 ^ i` at the string vector `i`: a power of the constant `c` of the grading,
times `-N` if that vector has negative grade, that is if `s ≤ 2 * i`. -/
def powerCoeff (i : ℕ) : E :=
  if 2 * i < s then Y.genericConst.val ^ (i - s / 2 : ℤ) else -N * Y.genericConst.val ^
    (i - (s - 1) / 2 : ℤ)

/-- The vector `𝔢 ^ i` of the complement `E[𝔢] / (𝔢 ^ s)` of `X`: the multiple `Y.powerCoeff i` of
the string vector `i`, and `0` for `s ≤ i`. -/
def stringPower (i : ℕ) (k : ι) : E :=
  (Y.indexEquiv.symm k).elim 0 fun b : Fin s ↦ if b.val = i then Y.powerCoeff i else 0

@[simp]
lemma stringPower_apply_inl (i : ℕ) (a : X) : Y.stringPower i (Y.indexEquiv (.inl a)) = 0 := by
  simp [stringPower]

@[simp]
lemma stringPower_apply_inr (i : ℕ) (b : Fin s) :
    Y.stringPower i (Y.indexEquiv (.inr b)) = if b.val = i then Y.powerCoeff i else 0 := by
  simp [stringPower]

/-- Under `Y.indexEquiv`, the vector `Y.stringPower i` agrees with Tau Ceti's
`TauCeti.stringPower`. -/
private lemma stringPower_comp_indexEquiv (i : ℕ) :
    Y.stringPower i ∘ Y.indexEquiv = TauCeti.stringPower X s N Y.genericConst.val i := by
  have hc : Y.genericConst.val ≠ 0 := Y.genericConst.property.left
  ext (a | b)
  · simp
  · simp only [Function.comp_apply, stringPower_apply_inr, TauCeti.stringPower_inr]
    split_ifs with h
    · rw [powerCoeff, TauCeti.stringPowerCoeff_def, Ring.inverse_eq_inv']
      split_ifs with hi
      · rw [show (s : ℤ) / 2 = ((s / 2 : ℕ) : ℤ) by omega, zpow_sub₀ hc, zpow_natCast,
          zpow_natCast, div_eq_inv_mul, inv_pow]
      · rw [show ((s : ℤ) - 1) / 2 = (((s - 1) / 2 : ℕ) : ℤ) by omega, zpow_sub₀ hc,
          zpow_natCast, zpow_natCast, show (s + 1) / 2 = (s - 1) / 2 + 1 by omega, inv_pow]
        field_simp [hc]
        ring
    · rfl

/-- The coefficient `Y.powerCoeff i` of `𝔢 ^ i` is nonzero, as `c` and `N` are. -/
lemma powerCoeff_ne_zero (i : ℕ) : Y.powerCoeff i ≠ 0 := by
  simp [powerCoeff, ite_eq_iff, zpow_ne_zero _ Y.genericConst.property.left,
    Y.N_ne_zero_and_star_eq.left]

/-- For `i < s` the vector `𝔢 ^ i` is supported at the string index `i`. -/
lemma stringPower_eq_single (i : Fin s) :
    Y.stringPower i = Pi.single (Y.indexEquiv (.inr i)) (Y.powerCoeff i) := by
  funext k
  obtain ⟨a | b, rfl⟩ := Y.indexEquiv.surjective k <;>
    simp [Pi.single_apply, Fin.ext_iff]

/-- The `i`-th string power `Y.stringPower i` vanishes for all indices `i ≥ s`. -/
lemma stringPower_eq_zero {i : ℕ} (hi : s ≤ i) : Y.stringPower i = 0 := by
  funext k
  obtain ⟨k', rfl⟩ := Y.indexEquiv.surjective k
  simpa [TauCeti.stringPower_eq_zero (X := X) N Y.genericConst.val hi] using
    congrFun (Y.stringPower_comp_indexEquiv i) k'

/-- Under `Y'.indexEquiv` and `Y.indexEquiv`, the matrix `Y.stringMap Y'` agrees with the adelic
image of `TauCeti.stringMap`. -/
private lemma stringMap_submatrix_indexEquiv {s' : ℕ} (Y : Grading V N X (s' + 1))
    (Y' : Grading V' N X' s') :
    (Y.stringMap Y').submatrix Y'.indexEquiv Y.indexEquiv =
      (TauCeti.stringMap X X' s' N Y.genericConst.val).map toAdele := by
  rw [stringMap, Matrix.submatrix_map]
  refine congrArg (Matrix.map · toAdele) ?_
  ext (a' | b') (a | b) <;>
    simp [gradedBlocks, TauCeti.stringMapCoeff_def, Nat.odd_iff, Nat.even_iff,
      Fin.ext_iff, eq_comm]
  split_ifs <;> first | (exfalso; omega) | ring

section StringMap

variable (Y' : Grading V' N X' (s - 1)) (hc : Y'.genericConst = Y.genericConst)

include hc

/-- Let `Y'` be a grading of a second space `V'` with the same `N` and string length `s - 1`. Assume
`Y'` carries the same constant `c` as `Y`, where `c = c̄ ≠ 0` is the element of `E` that each
grading carries for the generic character. Then for `i < s` the matrix `Y.stringMap Y'` sends
`Y.stringPower i` (the vector `𝔢 ^ i` of `V`, seen over the adeles by the diagonal embedding
`toAdele`) to `Y'.stringPower i` (the vector `𝔢 ^ i` of `V'`), which is `0` for `i = s - 1`. -/
lemma stringMap_mulVec_stringPower (i : Fin s) :
    Y.stringMap Y' *ᵥ toAdele ∘ Y.stringPower i = toAdele ∘ Y'.stringPower i := by
  cases s with
  | zero => exact i.elim0
  | succ s' =>
    have : Fintype X :=
      Fintype.ofInjective (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv.injective.comp Sum.inl_injective)
    have h_step := TauCeti.stringMap_mulVec_stringPower (X := X) (X' := X') (s := s') (N := N)
      (c := Y.genericConst.val) (IsUnit.mk0 _ Y.genericConst.property.left) i
    funext k
    obtain ⟨k', rfl⟩ := Y'.indexEquiv.surjective k
    have h_mul : (Y.stringMap Y' *ᵥ toAdele ∘ Y.stringPower i) (Y'.indexEquiv k') =
        toAdele ((TauCeti.stringMap X X' s' N Y.genericConst.val *ᵥ
          TauCeti.stringPower X (s' + 1) N Y.genericConst.val i) k') := by
      rw [RingHom.map_mulVec, ← Y.stringMap_submatrix_indexEquiv Y',
        ← Y.stringPower_comp_indexEquiv, mulVec, mulVec, dotProduct, dotProduct,
        ← Equiv.sum_comp Y.indexEquiv]
      rfl
    rw [h_mul, h_step, ← hc]
    exact congrArg toAdele (congrFun (Y'.stringPower_comp_indexEquiv i) k').symm

end StringMap

/-- The vector `∑ i < s, t i • 𝔢 ^ i` over the finite adeles, with coefficients `t`. -/
def stringSum (t : ℕ → 𝔸f E) : ι → 𝔸f E :=
  ∑ i ∈ Finset.range s, t i • algebraMap E (𝔸f E) ∘ Y.stringPower i

variable {Y}

/-- The string sum `Y.stringSum t` lies in the complement `X^⊥` of `X`. -/
lemma stringSum_mem_stringSpace (t : ℕ → 𝔸f E) : Y.stringSum t ∈ Y.stringSpace :=
  mem_stringSpace_iff_apply_inl_eq_zero.2 (by simp [stringSum])

/-- At the string index `b` the sum `∑ t i • 𝔢 ^ i` has the entry `Y.powerCoeff b * t b`. -/
lemma stringSum_apply_inr (t : ℕ → 𝔸f E) (b : Fin s) :
    Y.stringSum t (Y.indexEquiv (.inr b)) = algebraMap E (𝔸f E) (Y.powerCoeff b) * t b := by
  simp [stringSum, apply_ite (algebraMap E (𝔸f E)), mul_comm]

/-- The vectors `𝔢 ^ i` span the complement `X^⊥` of `X` over the finite adeles: a vector `y` of
`X^⊥` is a sum `∑ t i • 𝔢 ^ i`. -/
lemma exists_stringSum_eq {y : ι → 𝔸f E} (hy : y ∈ Y.stringSpace) :
    ∃ t : ℕ → 𝔸f E, Y.stringSum t = y := by
  -- The coefficient of `𝔢 ^ i` is the entry of `y` at the string index `i` over `Y.powerCoeff i`.
  let t (i : ℕ) : 𝔸f E := if hi : i < s then
    algebraMap E (𝔸f E) (Y.powerCoeff i)⁻¹ * y (Y.indexEquiv (.inr ⟨i, hi⟩)) else 0
  refine ⟨t, funext fun k ↦ ?_⟩
  obtain ⟨a | b, rfl⟩ := Y.indexEquiv.surjective k
  · -- Both vectors lie in `X^⊥`, so both vanish at the indices in `X`.
    rw [mem_stringSpace_iff_apply_inl_eq_zero.1 (stringSum_mem_stringSpace t) a,
      mem_stringSpace_iff_apply_inl_eq_zero.1 hy a]
  · simp [stringSum_apply_inr, t, ← mul_assoc, ← map_mul, Y.powerCoeff_ne_zero b]

section StringMapFin

variable {Y' : Grading V' N X' (s - 1)} (hc : Y'.genericConst = Y.genericConst)
include hc

/-- For gradings with the same constant `c`, the map `Y.stringMapFin Y'`, the finite part of
`Y.stringMap Y'`, sends `𝔢 ^ i` to `𝔢 ^ i`. -/
lemma stringMapFin_stringPower (i : Fin s) :
    Y.stringMapFin Y' (algebraMap E (𝔸f E) ∘ Y.stringPower i) =
      algebraMap E (𝔸f E) ∘ Y'.stringPower i := by
  funext k
  have h_adele : (Y.stringMap Y' *ᵥ toAdele ∘ Y.stringPower i) k = toAdele (Y'.stringPower i k) :=
    congrFun (Y.stringMap_mulVec_stringPower Y' hc i) k
  -- Take the finite component.
  simpa [stringMapFin, mulVec, dotProduct, Prod.snd_sum, toAdele] using congrArg Prod.snd h_adele

/-- For gradings `Y` and `Y'` of string lengths `s` and `s - 1` with the same constant `c`, the map
`Y.stringMapFin Y'`, the finite part of `Y.stringMap Y'`, acts on the sums `∑ t i • 𝔢 ^ i` as the
projection `E[𝔢] / (𝔢 ^ s) → E[𝔢] / (𝔢 ^ (s - 1))`: it keeps `t i` for `i < s - 1`. -/
lemma stringMapFin_stringSum (t : ℕ → 𝔸f E) :
    Y.stringMapFin Y' (Y.stringSum t) = Y'.stringSum t := by
  calc Y.stringMapFin Y' (Y.stringSum t)
    _ = ∑ i ∈ Finset.range s, t i • algebraMap E (𝔸f E) ∘ Y'.stringPower i := by
      rw [stringSum, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [map_smul, stringMapFin_stringPower hc ⟨i, Finset.mem_range.1 hi⟩]
    _ = Y'.stringSum t := by
      -- The term for `i = s - 1` vanishes in `Y'`.
      refine (Finset.sum_subset (by simp) fun i _ hi ↦ ?_).symm
      simp [Y'.stringPower_eq_zero (show s - 1 ≤ i by simpa using hi)]

end StringMapFin

end New.Grading

end
