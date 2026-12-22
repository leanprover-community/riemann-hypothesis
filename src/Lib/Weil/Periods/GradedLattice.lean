module

import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Gram
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Iwasawa
public import Lib.Weil.Periods.PointLattice
import Lib.Adelic.Adeles.LocalFactors

/-!
# Iwasawa decomposition for the flag of the grades

`New.Grading.exists_isGraded`: let `V` be a hermitian space over a CM field with a primitive root of
unity of order 5040, with a grading `Y` of its basis. Every point of the finite adelic unitary group
is moved by some unipotent element to a point whose lattice is graded.

The lattice has a basis that does not lower grades (Hermite form). A unimodular hermitian matrix
over `Ô` that vanishes between grades of positive sum, with an inverse that vanishes between grades
of negative sum, is carried to its part between opposite grades by a unipotent change of basis. So
the basis can be corrected until its Gram matrix is that of its part of degree `0`. The map between
the corrected basis and that part is a unipotent isometry.

The linear algebra is that of Tau Ceti's `Matrix.degreeComponent`, the part of a matrix of a given
degree, and `Matrix.RaisesDegree`.

Notions from other files:
* `New.Grading`: an indexing of the basis of a hermitian space by `X` and a string of `s` vectors in
  which the Gram matrix `V.J` is the standard one, `gradedGram Y.indexEquiv N`, with constant `N`
  (and `V.J⁻¹` is the one with constant `N⁻¹`); it gives every index a grade `Y.gradeOf i`.
* `New.HasDegreeGe w' w d A`: the entry `A i k` is `0` whenever `w' i < w k + d`.
* `New.intGL ι (Ô E)`: the invertible matrices with entries in the integral finite adeles `Ô E`
  whose inverse has entries there too.
* `New.Space.lattice V x`: the vectors whose coordinates in the frame `V.frameFin x` are integral,
  where `x` is a finite adelic unitary matrix and the frame is the matrix `V.xFin * x`.
* `New.Grading.IsGraded`: a lattice contains the part in each grade of each of its vectors.

## Relation to the literature

Known result: the Iwasawa decomposition of an unramified unitary group. Source: J. Tits, Reductive
groups over local fields, Proc. Sympos. Pure Math. 33 (1979), 3.3.2.
-/

@[expose] public section

open Matrix

noncomputable section

namespace New

/-- For weights `w` on both the rows and the columns, `HasDegreeGe w w d` is Tau Ceti's
`Matrix.RaisesDegree w d`. -/
private lemma raisesDegree_iff_hasDegreeGe {R ι : Type*} [Zero R] {w : ι → ℤ} {d : ℤ}
    {A : Matrix ι ι R} : A.RaisesDegree w d ↔ HasDegreeGe w w d A :=
  raisesDegree_iff.trans <| forall₂_congr fun _ _ ↦ by rw [← not_lt, not_imp_comm, not_not]

variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  [DecidableEq X] {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

namespace Grading

/-- Hermite form for the flag of the grades: for an invertible adelic matrix `Z`, the `Ô`-lattice
spanned by its columns has a basis `b` (so `Z⁻¹ * b ∈ GL(Ô)`) that does not lower the grades of the
grading `Y`. -/
private lemma exists_basis_raisesDegree (Z : GL ι (𝔸f E)) :
    ∃ b : GL ι (𝔸f E), Z⁻¹ * b ∈ intGL ι (Ô E) ∧ b.val.RaisesDegree Y.gradeOf 0 := by
  obtain ⟨k, hb, -⟩ :=
    IsDedekindDomain.FiniteAdeleRing.exists_raisesDegree_mul_integralGL E Y.gradeOf Z.val
  let K : GL ι (𝔸f E) := IsDedekindDomain.FiniteAdeleRing.integralGL E ι k
  exact ⟨Z * K, by simp [Ô, K, mem_intGL], hb⟩

/-- The matrix `gradedGram Y.indexEquiv M`, the standard Gram matrix for the indexing of `Y` with
any constant `M`, has row `i` zero outside column `Y.stringReversal i`, so it pairs grade `d` only
with grade `-d`; this is stated for its image in the finite adeles. -/
lemma map_gradedGram_apply_eq_zero [Fintype X] (M : E) {i k : ι}
    (h_ne : Y.gradeOf i + Y.gradeOf k ≠ 0) :
    (gradedGram Y.indexEquiv M).map (algebraMap E (𝔸f E)) i k = 0 := by
  have hik : Y.stringReversal i ≠ k := by grind [Y.gradeOf_stringReversal i]
  rw [Matrix.map_apply, Y.gradedGram_apply_eq_zero M hik, map_zero]

/-- The part of degree `0` of a matrix `A`, for the grades of `Y`, commutes with the projection to
each grade. -/
private lemma degreeComponent_mulVec_gradeProj (A : Matrix ι ι (𝔸f E)) (e : ℤ) (y : ι → 𝔸f E) :
    A.degreeComponent Y.gradeOf Y.gradeOf 0 *ᵥ Y.gradeProj e y =
      Y.gradeProj e (A.degreeComponent Y.gradeOf Y.gradeOf 0 *ᵥ y) := by
  simp only [gradeProj, mulVecLin_apply, mulVec_mulVec]
  congr 1
  ext i k
  grind [mul_diagonal, diagonal_mul, degreeComponent_apply]

/-- For a finite point `x` of `V`, let `b` be a basis of the lattice `V.lattice x` (that is, `b`
differs from the frame `V.frameFin x` by an element of `GL(Ô)`) that does not lower the grades of
the grading `Y`. Then for some `n` in `GL(Ô)`, with `n - 1` raising grades, the basis `b * n` has
the same Gram matrix for the form `V.J` as the part of degree `0` of `b`. Here `E` is a CM field
containing a primitive root of unity of order `5040`. -/
private lemma exists_gram_mul_eq_gram_degreeComponent [Fintype X] [HasEnoughRootsOfUnity E 5040]
    {x : Gf E ι} {b : GL ι (𝔸f E)} (hb_int : (V.frameFin x)⁻¹ * b ∈ intGL ι (Ô E))
    (hb_deg : b.val.RaisesDegree Y.gradeOf 0) :
    ∃ n ∈ intGL ι (Ô E),
      (n.val - 1).RaisesDegree Y.gradeOf 1 ∧
      (b.val * n.val)ᴴ * V.J.map (algebraMap E (𝔸f E)) * (b.val * n.val) =
        (b.val.degreeComponent Y.gradeOf Y.gradeOf 0)ᴴ * V.J.map (algebraMap E (𝔸f E)) *
          b.val.degreeComponent Y.gradeOf Y.gradeOf 0 := by
  -- The matrix `k` of `b` in the orthonormal frame of the lattice comes from `GL(Ô)`. So the Gram
  -- matrix of `b` comes from the unimodular matrix `G = kᴴ * k` over `Ô`.
  set w : ι → ℤ := Y.gradeOf
  set J : Matrix ι ι (𝔸f E) := V.J.map (algebraMap E (𝔸f E))
  obtain ⟨k, hk⟩ := hb_int
  let G : Matrix ι ι (Ô E) := k.valᴴ * k.val
  have h_star (A : Matrix ι ι (Ô E)) : Aᴴ.map (Ô E).subtype = (A.map (Ô E).subtype)ᴴ := rfl
  have hG_unit : IsUnit G.det :=
    (isUnit_iff_isUnit_det _).1 (((isUnit_conjTranspose _).2 k.isUnit).mul k.isUnit)
  have hG_map : G.map (Ô E).subtype = b.valᴴ * J * b.val := by
    have hk_val : k.val.map (Ô E).subtype = (V.frameFin x)⁻¹.val * b.val := congrArg Units.val hk
    rw [Matrix.map_mul, h_star, hk_val]
    simp only [J, ← Space.gram_frameFin_inv x, conjTranspose_mul, mul_assoc]
  have hG_inv_map : G⁻¹.map (Ô E).subtype =
      b⁻¹.val * V.J⁻¹.map (algebraMap E (𝔸f E)) * b⁻¹.valᴴ := by
    have h_inv : G⁻¹.map (Ô E).subtype * G.map (Ô E).subtype = 1 := by
      rw [← Matrix.map_mul, nonsing_inv_mul _ hG_unit, Matrix.map_one _ rfl rfl]
    rw [← inv_eq_left_inv h_inv, hG_map, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.map_nonsing_inv, coe_units_inv, conjTranspose_nonsing_inv, mul_assoc]
  -- The form pairs grade `d` only with grade `-d`, so `G i j = 0` when `w i + w j > 0` and
  -- `G⁻¹ i j = 0` when `w i + w j < 0`.
  have hJ {i j : ι} (h_ne : w i + w j ≠ 0) : J i j = 0 := by
    simpa only [J, Y.gram_eq] using Y.map_gradedGram_apply_eq_zero N h_ne
  have hJ_inv {i j : ι} (h_ne : w i + w j ≠ 0) : V.J⁻¹.map (algebraMap E (𝔸f E)) i j = 0 := by
    simpa only [Y.J_inv_eq_gradedGram] using Y.map_gradedGram_apply_eq_zero N⁻¹ h_ne
  have hG_zero (i j : ι) (h : 0 < w i + w j) : G i j = 0 := Subtype.ext <|
    (congrFun₂ hG_map i j).trans (hb_deg.conjTranspose_mul_mul_apply_eq_zero (fun _ _ ↦ hJ) h)
  have hG_inv_zero (i j : ι) (h : w i + w j < 0) : G⁻¹ i j = 0 := Subtype.ext <|
    (congrFun₂ hG_inv_map i j).trans <|
      ((coe_units_inv b).symm ▸ hb_deg.inv).mul_mul_conjTranspose_apply_eq_zero (fun _ _ ↦ hJ_inv) h
  -- As some `τ` in `Ô` has `τ + star τ = 1`, a change of basis `n` over `Ô` that raises grades
  -- carries `G` to its part between opposite grades, the Gram matrix of the part of `b`.
  obtain ⟨-, -, τ, hτ, -, -, hτ_add⟩ := IsAdelic.exists_skew_unit (R := Ô E)
  obtain ⟨n, hn_unit, hn_deg, hn⟩ :=
    IsHermitian.exists_conjTranspose_mul_mul_eq_degreeComponent_of_add_star_eq_one
      (a := (⟨τ, hτ⟩ : Ô E)) (Subtype.ext hτ_add) (isHermitian_conjTranspose_mul_self k.val)
      hG_unit hG_zero hG_inv_zero
  refine ⟨GeneralLinearGroup.map (Ô E).subtype hn_unit.unit, ⟨_, rfl⟩, ?_, ?_⟩
  · exact raisesDegree_iff_hasDegreeGe.2 fun i j h ↦ by
      simpa [Matrix.one_apply, apply_ite] using congrArg Subtype.val (hn_deg.apply_eq_zero h)
  · rw [← hb_deg.degreeComponent_conjTranspose_mul_mul fun _ _ ↦ hJ, ← hG_map,
      degreeComponent_map (Ô E).subtype, ← hn, gram_mul, ← hG_map]
    exact (map_conjTranspose_mul_mul (Ô E).subtype (fun _ ↦ rfl) ..).symm

/-- Given a lattice basis `b` of `V.lattice x` not lowering grades and `n ∈ GL(Ô)` with `n - 1`
raising grades such that `b * n` has the same Gram matrix as the degree-`0` part `d` of `b`, the
unipotent isometry `v = b * n * d⁻¹` gives `g : Gf E ι` with `(1, g) ∈ Y.unipotent` whose inverse
carries `V.lattice x` to the vectors mapped into `Ô^ι` by the degree-`0` part of `b⁻¹`. -/
private lemma exists_mem_unipotent_lattice_iff {x : Gf E ι} {b n : GL ι (𝔸f E)}
    (hb_int : (V.frameFin x)⁻¹ * b ∈ intGL ι (Ô E)) (hb_deg : b.val.RaisesDegree Y.gradeOf 0)
    (hn_int : n ∈ intGL ι (Ô E)) (hn_deg : (n.val - 1).RaisesDegree Y.gradeOf 1)
    (hn : (b.val * n.val)ᴴ * V.J.map (algebraMap E (𝔸f E)) * (b.val * n.val) =
      (b.val.degreeComponent Y.gradeOf Y.gradeOf 0)ᴴ * V.J.map (algebraMap E (𝔸f E)) *
        b.val.degreeComponent Y.gradeOf Y.gradeOf 0) :
    ∃ g : Gf E ι, ((1, g) : G E ε) ∈ Y.unipotent ∧
      ∀ y : ι → 𝔸f E,
        y ∈ V.lattice (g⁻¹ * x) ↔
          b⁻¹.val.degreeComponent Y.gradeOf Y.gradeOf 0 *ᵥ y ∈ intVectors (Ô E) ι := by
  let v : Matrix ι ι (𝔸f E) := b.val * n.val * b⁻¹.val.degreeComponent Y.gradeOf Y.gradeOf 0
  obtain ⟨hv_gram, hv_deg⟩ : vᴴ * V.J.map (algebraMap E (𝔸f E)) * v = V.J.map (algebraMap E (𝔸f E)) ∧
      (v - 1).RaisesDegree Y.gradeOf 1 :=
    hb_deg.conjTranspose_mul_mul_eq_and_raisesDegree b.mul_inv hn_deg hn
  obtain ⟨g, hg⟩ : ∃ g : Gf E ι, V.ratCoordMatrixFin g = v := by
    refine ⟨U.of isUnit_one (V.xFin⁻¹.val * v * V.xFin.val) ?_, ?_⟩
    · rw [gram_mul, gram_mul, gram_inv_of_gram_eq V.gram_xFin, hv_gram, V.gram_xFin]
    · simp [Space.ratCoordMatrixFin, mul_assoc]
  refine ⟨g, Y.mem_unipotent_one_snd_iff.2 (hg ▸ raisesDegree_iff_hasDegreeGe.1 hv_deg),
    fun y ↦ ?_⟩
  rw [← Space.mulVec_mem_lattice_mul (g := g), mul_inv_cancel_left, hg,
    ← mulVec_mem_intVectors_iff (mul_mem hb_int hn_int)]
  simp [Space.mem_lattice, v, intVectors, mul_assoc]

/-- Iwasawa decomposition for the flag of the grades of the grading `Y` of `V`, over a CM field with
a primitive root of unity of order 5040: for every point `x` of the finite adelic unitary group
there is a `u` such that `(1, u)`, the adelic element that is `1` at the infinite places, lies in
`Y.unipotent` (its matrix in rational coordinates, minus `1`, raises grades) and the lattice
`V.lattice (u * x)` of the point `u * x` is graded, that is, contains the part in each grade of each
of its vectors.

This is a special case of [Tits, *Reductive groups over local fields* (3.3.2, p. 51)][tits1979]. -/
lemma exists_isGraded [Fintype X] [HasEnoughRootsOfUnity E 5040] (x : Gf E ι) :
    ∃ u : Gf E ι, ((1, u) : G E ε) ∈ Y.unipotent ∧ Y.IsGraded (V.lattice (u * x)) := by
  -- The lattice has a basis `b * n` with the Gram matrix of the part `d` of degree `0` of `b`. So
  -- `v = b * n * d⁻¹` is a unipotent isometry, and `v⁻¹` carries the lattice to the span of `d`.
  obtain ⟨b, hb_int, hb_deg⟩ := Y.exists_basis_raisesDegree (V.frameFin x)
  obtain ⟨n, hn_int, hn_deg, hn⟩ := Y.exists_gram_mul_eq_gram_degreeComponent hb_int hb_deg
  obtain ⟨g, hg_mem, h_lattice⟩ :=
    Y.exists_mem_unipotent_lattice_iff hb_int hb_deg hn_int hn_deg hn
  refine ⟨g⁻¹, by simpa using inv_mem hg_mem, fun e y hy ↦ ?_⟩
  rw [h_lattice] at hy ⊢
  rw [Y.degreeComponent_mulVec_gradeProj]
  intro i
  simpa [gradeProj, mulVec_diagonal, ite_mem] using fun (_ : Y.gradeOf i = e) ↦ hy i

end Grading

end New

end
