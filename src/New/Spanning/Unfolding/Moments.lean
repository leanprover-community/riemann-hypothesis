module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Trace
public import New.Spanning.SecondMoment.FewTranslates
public import Lib.General.Groups.CharacterTheory
public import New.Spanning.RemainingTerms.Size
import New.Spanning.Unfolding.MomentBounds
import New.Spanning.Unfolding.SquareExpansion

/-!
# The second moments of the operators `P* s P`

Let `S` be admissible filling data, with size parameter `b = S.b`. The finite group
`Ḡ = S.ResidueGL` has one factor for each of the two level primes `p_i = S.levelPrime i`, and
`R̄₀ = S.reducedImage besselS` is the image of the Bessel subgroup in it. The source is the space of
dimension `D_X = S.sourceDim` with coordinates indexed by the classes and the coordinates of the
Bessel function. For a map `P` from the source to a representation `ρ` of `Ḡ` put `P_s = P* ρ(s) P`;
all norms of operators are Hilbert–Schmidt norms. The file proves the two moment bounds for the
`P_s` and the remainder bound against a central idempotent of one factor. The deduction that `e₀ P`
is almost an isometry for the projection `e₀` onto the target forms is in
`New.Spanning.Unfolding.GoodForms`. We write `𝒟_id = S.identitySecondMoment` and
`𝒟_main = S.mainSecondMoment`.

## Main definitions and results

* `New.Filling.HasAmplitudeBlocks`: the blocks of `P_s` are the conjugates of the amplitude sums,
  divided by the covolume.
* `New.Filling.besselTranslate`: the unitary representation `r_ψ` of `R̄₀` on the source, extended
  by `0`.
* `New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le`: over `R̄₀`
  times one factor of `Ḡ`, `∑ ‖P_s - r_ψ(s)‖² ≤ b⁻¹² 𝒟_id`.
* `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sub_one_sq_le`: `‖P* P - 1‖² ≤ b⁻¹² D_X`.
* `New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le`: `∑ ‖P_s‖² ≤ (1 + 9 b⁻⁴) 𝒟_main`
  over `Ḡ`.

Notions from other files:
* `New.Filling.reduction`: the homomorphism from the stabilizer `K = S.latticeStabilizer` of the
  lattice to `Ḡ` that reduces matrix entries modulo the chosen places above `p₀` and `p₁`.
* `New.Filling.termsOver`: the terms over a block `(c, s, c')`, the rational `γ` such that
  `h_c⁻¹ γ h_c'` lies in `K` and has reduction `s`.
* `New.Filling.amplitudeSum`: the sum of the amplitudes of the terms of a set over a block.
* `New.Filling.identitySecondMoment`, `New.Filling.mainSecondMoment`: the numbers `#R̄₀ · D_X` and
  `D_X² / (deg · mass)`, with `deg = S.besselDegree` and the mass `New.mass` of the genus of the
  standard lattice of rank `r`.

## Relation to the literature

For the normalised Poincaré map `P`, the mean over level translates `s` of `‖P* s P‖²` is at most
nearly `D_X² / D₀`, with `D₀` the expected dimension of the target, and bad types carry little of
`P`. In rank one, Poisson summation on a product of two Kloosterman sides with a sharp diagonal term
is known in the literature. Related work: Herman, Beyond endoscopy for the Rankin–Selberg
L-function, 2011; Iwaniec–Li, The orthogonality of Hecke eigenvalues, 2007;
Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023.

See `New.Spanning.Unfolding.GoodForms`, `New.Spanning.SecondMoment.SpanningTheorem` and
`New.Spanning.RemainingTerms.Sum` for related work.
-/

@[expose] public section

namespace New.Filling

/-!
## The operators `P_s` and `r_ψ(s)`, and the second moments

In statements about `P`, `ρ` is a representation of `Ḡ`, unitary where stated, on a space of finite
dimension.
-/

section Moments

open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [ok : S.IsAdmissible]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open scoped Classical in
variable (S) in
/-- Let `Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields at the
chosen places of `S`. The source is the Euclidean space with coordinates `(c, i)`, where `c` is a
class (a double coset of the definite unitary group `U(X₀)` for the level) and `i` is a coordinate
of the Bessel function `W` at the infinite places. For a representation `ρ` of `Ḡ` on `V` and a
linear map `P` from the source to `V`, this says that the block `(c, c')` of `P_s = P* ρ(s) P` is
the complex conjugate of `A(c, s, c') / ν`. Here `ν = unipotentCovolume`, and
`A(c, s, c') = amplitudeSum .full .univ c s c'` is the sum of the amplitudes
`∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy` over all terms, the rational `γ` such that
`h_c⁻¹ γ h_c'` is integral with reduction `s`; `h_c` represents the class `c` and
`β_c = classCutoff c`. This holds for the Poincaré map after scaling. -/
def HasAmplitudeBlocks (ρ : Representation ℂ S.ResidueGL V)
    (P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V) : Prop :=
  ∀ (s : S.ResidueGL) (x y : S.Classes × S.BesselCoord), ⟪ρ s (P (.single y 1)),
    P (.single x 1)⟫_ℂ =
    S.amplitudeSum .full .univ x.1 s y.1 (x.2, y.2) / S.unipotentCovolume

variable [FiniteDimensional ℂ V] {ρ : Representation ℂ S.ResidueGL V}
  {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}

open scoped Classical in
omit ok [FiniteDimensional ℂ V] in
/-- Let `S` be filling data for a unitary group over the CM field `E`, and `Ḡ = S.ResidueGL` the
product of the general linear groups over the residue fields at the chosen places. Let `ρ` be a
representation of `Ḡ` on `V` and `P` a linear map to `V` from the Euclidean space with basis `e_x`,
where `x` is a pair of a class (a double coset of the definite unitary group `U(X₀)` for the level)
and a coordinate of the Bessel function `W` at the infinite places. Suppose that
`⟪ρ(s) P e_y, P e_x⟫` is `c > 0` times the entry of `amplitudeSum .full .univ`, the sum over all
rational terms of the amplitude integrals of the uncut function `W`. Then `(c ν) ^ (-1/2) P`
satisfies `HasAmplitudeBlocks`, the same identity with `ν⁻¹` in place of `c`, where
`ν = S.unipotentCovolume > 0`. -/
lemma hasAmplitudeBlocks_smul_of_inner_eq {c : ℝ} (hc : 0 < c)
    (hP : ∀ (s : S.ResidueGL) (x y : S.Classes × S.BesselCoord),
      ⟪ρ s (P (.single y 1)), P (.single x 1)⟫_ℂ =
        ofReal c * S.amplitudeSum .full .univ x.1 s y.1 (x.2, y.2)) :
    S.HasAmplitudeBlocks ρ (ofReal √(c * S.unipotentCovolume)⁻¹ • P) := by
  intro s x y
  have hν : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, inner_smul_left, inner_smul_right,
    hP, conj_ofReal, ← mul_assoc, ← ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  field [ofReal_ne_zero.2 hc.ne']

open scoped Classical in
omit ok in
private lemma hilbertSchmidtNorm_sq_of_entries
    {L : Module.End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord))}
    {A : S.Classes → S.ResidueGL → S.Classes → EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord)}
    {s : S.ResidueGL} (h : ∀ x y : S.Classes × S.BesselCoord,
      ⟪L (.single y 1), .single x 1⟫_ℂ = A x.1 s y.1 (x.2, y.2) / S.unipotentCovolume) :
    hilbertSchmidtNorm L ^ 2 = secondMoment (S := S) A {s} := by
  rw [hilbertSchmidtNorm_sq_eq_sum_entries (basisFun _ ℂ) (basisFun _ ℂ)]
  simp only [basisFun_apply, h]
  simp [secondMoment, sum_filter, norm_sq_eq, sum_prod_type, sum_div, div_pow,
    sum_comm (α := S.Classes) (γ := S.BesselCoord)]

omit ok in
/-- Let `S` be filling data (`Filling`) for a unitary group `G` over the CM field `E`, and let
`Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields at the chosen
places above the two level primes `p₀`, `p₁`. The source is the Euclidean space with coordinates
`(c, i)`, where `c` is a class (a double coset of the definite unitary group `U(X₀)` for the level)
and `i` is a coordinate of the Bessel function `W` at the infinite places. Let `ρ` be a
representation of `Ḡ` on `V` and `P` a linear map from the source to `V`. Suppose
`HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the conjugate of
`A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum, over the
rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral of
`W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Then the squared
Hilbert–Schmidt norm of `P_s` is `∑ ‖A(c, s, c')‖² / ν²` over pairs of classes, the second moment at
`s` of all terms (`.univ`) for the uncut function `W` (`.full`). -/
lemma HasAmplitudeBlocks.hilbertSchmidtNorm_sq_eq_secondMoment (hP : S.HasAmplitudeBlocks ρ P)
    (s : S.ResidueGL) :
    hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P) ^ 2 =
      secondMoment (S.amplitudeSum .full .univ) {s} := by
  apply hilbertSchmidtNorm_sq_of_entries
  intro x y
  simpa [LinearMap.adjoint_inner_left] using hP s x y

open scoped Classical in
variable (S) in
/-- The operator `r_ψ(s)` on the source: its blocks are the complex conjugates of the sums of
amplitudes (`amplitudeSum`) of the terms in the Bessel subgroup, divided by `unipotentCovolume`. For
`s` in the image `R̄₀` of the Bessel subgroup it is the translation by `s`, twisted by the
character: each class `c` has a term of the Bessel subgroup over some block `(c, s, c')`
(`exists_besselS_mem_termsOver`), its matrix is given by `besselFn_mul_of_eq_embedH`, and
`besselTranslate_apply` gives the value of the operator. -/
noncomputable def besselTranslate (s : S.ResidueGL) :
    EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ]
      EuclideanSpace ℂ (S.Classes × S.BesselCoord) :=
  toEuclideanLin <| of fun x y ↦
    star (S.amplitudeSum .full (S.ratMiddle E).besselS x.1 s y.1 (x.2, y.2) / S.unipotentCovolume)

omit ok in
/-- The operator `r_ψ(s) = besselTranslate s`, whose blocks are sums over rational elements of the
Bessel subgroup with reduction `s`, vanishes for `s` off the image of that subgroup in
`S.ResidueGL`. -/
lemma besselTranslate_eq_zero {s : S.ResidueGL} (hs : s ∉ S.reducedImage besselS) :
    S.besselTranslate s = 0 := by
  ext φ x
  simp [besselTranslate, amplitudeSum_besselS_eq_zero hs, mulVec, dotProduct]

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which contains
a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. Let
`r_ψ(s) = S.besselTranslate s` be the operator on the source `ℂ^(classes × Bessel coordinates)`
whose blocks are the complex conjugates of the normalised amplitude sums of the rational elements of
the Bessel subgroup `besselS`. Let `γ` be a rational element of that subgroup over the block
`(c, s, c')`: `h_c⁻¹ γ h_c'` is integral with reduction `s`, where `h_c` represents the class `c`.
Suppose `W(γ y) = M W(y)` for all points `y` of `G` at the infinite places, where
`W = S.besselFn .full` is the vector of Bessel functions. Then the value of `r_ψ(s) φ` at the class
`c` is the entrywise conjugate of `M` applied to the value of `φ` at `c'`. -/
lemma besselTranslate_apply [HasEnoughRootsOfUnity E 5040] {γ : S.G E} {c c' : S.Classes}
    {s : S.ResidueGL} (hγ : γ ∈ besselS) (hγ_over : γ ∈ S.termsOver c s c')
    {M : Matrix S.BesselCoord S.BesselCoord ℂ}
    (hM : ∀ y : NumberField.InfinitePlace E → 𝔰.G₁,
      S.besselFn .full (S.ratToInf γ * y) = M *ᵥ S.besselFn .full y)
    (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (i : S.BesselCoord) :
    S.besselTranslate s φ (c, i) = ∑ j : S.BesselCoord, star (M i j) * φ (c', j) := by
  classical
  simp [besselTranslate, mulVec, dotProduct, sum_prod_type,
    amplitudeSum_besselS_apply hγ hγ_over hM, apply_ite, ite_div, S.unipotentCovolume_pos.ne']

/-- For admissible filling data `S` over a CM field `E` with a primitive `5040`-th root of unity,
the operator `r_ψ(1) = besselTranslate 1` is the identity. -/
lemma besselTranslate_one [HasEnoughRootsOfUnity E 5040] : S.besselTranslate 1 = 1 := by
  ext φ ⟨c, i⟩
  have h_over : (1 : S.G E) ∈ S.termsOver c 1 c := (S.classUnipotent c).one_mem.2
  rw [besselTranslate_apply (one_mem _) h_over (M := 1) (by simp)]
  simp [Matrix.one_apply, apply_ite]

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which contains
a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. Then
`r_ψ(s t) = r_ψ(s) r_ψ(t)` for `s` and `t` in `R̄₀`. -/
lemma besselTranslate_mul [HasEnoughRootsOfUnity E 5040] {s t : S.ResidueGL}
    (hs : s ∈ S.reducedImage besselS) (ht : t ∈ S.reducedImage besselS) :
    S.besselTranslate (s * t) = S.besselTranslate s * S.besselTranslate t := by
  -- If `γ` lies over `(c, s, c')` and `δ` over `(c', t, c'')`, then `γ δ` is over `(c, s t, c'')`.
  ext φ ⟨c, i⟩
  obtain ⟨c', γ, hγ, hγ_over⟩ := exists_besselS_mem_termsOver c hs
  obtain ⟨c'', δ, hδ, hδ_over⟩ := exists_besselS_mem_termsOver c' ht
  obtain ⟨M, -, hM⟩ := exists_unitary_besselFn_mul (side := .full) hγ
  obtain ⟨N, -, hN⟩ := exists_unitary_besselFn_mul (side := .full) hδ
  have hMN (y : NumberField.InfinitePlace E → 𝔰.G₁) :
      S.besselFn .full (S.ratToInf (γ * δ) * y) = (M * N) *ᵥ S.besselFn .full y := by
    rw [S.ratToInf.map_mul, mul_assoc, hM, hN, mulVec_mulVec]
  have h_matrix : S.besselTranslate (s * t) φ (c, i) =
      ∑ k : S.BesselCoord, star ((M * N) i k) * φ (c'', k) :=
    besselTranslate_apply (mul_mem hγ hδ) (termsOver.mul hγ_over hδ_over) hMN φ i
  rw [h_matrix, mul_apply_eq_comp, besselTranslate_apply hγ hγ_over hM]
  simp only [besselTranslate_apply hδ hδ_over hN, Matrix.mul_apply, star_sum, star_mul', sum_mul,
    mul_sum, mul_assoc]
  exact sum_comm

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which contains
a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. Then
`r_ψ(t s) = r_ψ(t) r_ψ(s)` for `t` in `R̄₀` and every `s` in `Ḡ`. -/
lemma besselTranslate_mul_left [HasEnoughRootsOfUnity E 5040] {t : S.ResidueGL}
    (ht : t ∈ S.reducedImage besselS) (s : S.ResidueGL) :
    S.besselTranslate (t * s) = S.besselTranslate t * S.besselTranslate s := by
  by_cases hs : s ∈ S.reducedImage besselS
  · exact besselTranslate_mul ht hs
  · rw [besselTranslate_eq_zero hs, mul_zero,
      besselTranslate_eq_zero (mt (mul_mem_cancel_left ht).1 hs)]

/-- Let `S` be admissible filling data over a CM field `E` with a primitive `5040`-th root of unity.
The adjoint of `r_ψ(s) = besselTranslate s` is `r_ψ(s⁻¹)`. So, by `besselTranslate_mul` and
`besselTranslate_one`, `r_ψ` is a unitary representation of the image of the Bessel subgroup. -/
lemma adjoint_besselTranslate [HasEnoughRootsOfUnity E 5040] (s : S.ResidueGL) :
    (S.besselTranslate s).adjoint = S.besselTranslate s⁻¹ := by
  classical
  rw [besselTranslate, besselTranslate, ← toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1
  ext x y
  -- The block at `(c', s⁻¹, c)` is the adjoint of that at `(c, s, c')`.
  simp [amplitudeSum_besselS_inv y.1 x.1 s]

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which contains
a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. For `t`
in `R̄₀` the operator `r_ψ(t)` is unitary, so composing an operator `A` of the source on the left
with it does not change the Hilbert–Schmidt norm. -/
lemma hilbertSchmidtNorm_besselTranslate_comp [HasEnoughRootsOfUnity E 5040] {t : S.ResidueGL}
    (ht : t ∈ S.reducedImage besselS)
    (A : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ]
      EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
    hilbertSchmidtNorm (S.besselTranslate t ∘ₗ A) = hilbertSchmidtNorm A := by
  have h_adjoint : (S.besselTranslate t).adjoint * S.besselTranslate t = 1 := by
    rw [adjoint_besselTranslate, ← besselTranslate_mul (inv_mem ht) ht, inv_mul_cancel,
      besselTranslate_one]
  have h_inner (x y : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
      ⟪S.besselTranslate t x, S.besselTranslate t y⟫_ℂ = ⟪x, y⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← mul_apply_eq_comp, h_adjoint, one_apply_eq_self]
  exact LinearMap.frobenius_linearIsometry_comp
    ((S.besselTranslate t).isometryOfInner h_inner) A

/-- Let `S` be admissible filling data over a CM field `E` with a primitive `5040`-th root of unity.
The trace of `r_ψ(s) = besselTranslate s` is a sum over classes `c` and Bessel coordinates `i`. Each
summand is the `(i, i)` entry of the full amplitude sum `amplitudeSum` of the terms in the Bessel
subgroup `besselS` over the block `(c, s⁻¹, c)`, divided by `unipotentCovolume`. -/
lemma trace_besselTranslate [HasEnoughRootsOfUnity E 5040] (s : S.ResidueGL) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (S.besselTranslate s) =
      ∑ y : S.Classes × S.BesselCoord,
        S.amplitudeSum .full (S.ratMiddle E).besselS y.1 s⁻¹ y.1 (y.2, y.2) /
          S.unipotentCovolume := by
  classical
  simp [LinearMap.trace_eq_sum_inner _ (basisFun _ ℂ), besselTranslate, inner_single_left,
    amplitudeSum_besselS_inv]

/-- Equivariance on the right. Let `S` be admissible filling data for a unitary group `G` over the
CM field `E`, which contains a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the
product of the general linear groups over the residue fields at the chosen places above the two
level primes `p₀`, `p₁`. The source is the Euclidean space with coordinates `(c, i)`, where `c` is a
class (a double coset of the definite unitary group `U(X₀)` for the level) and `i` is a coordinate
of the Bessel function `W` at the infinite places. Let `ρ` be a representation of `Ḡ` on `V` and `P`
a linear map from the source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of
`P_s = P* ρ(s) P` is the conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and
`A(c, s, c')` is the sum, over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with
reduction `s`, of an integral of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class
`c`). Let `r_ψ(s) = S.besselTranslate s` be the operator on the source with the same blocks, but
summed only over the `γ` in the Bessel subgroup `besselS` (block unitriangular elements times
`U(X₀)`), and let `R̄₀` be the image of that subgroup in `Ḡ`. Then `P_(s t) = P_s r_ψ(t)` for `t` in
`R̄₀`. -/
lemma HasAmplitudeBlocks.adjoint_comp_rep_mul_right [HasEnoughRootsOfUnity E 5040]
    (hP : S.HasAmplitudeBlocks ρ P) (s : S.ResidueGL) {t : S.ResidueGL}
      (ht : t ∈ S.reducedImage besselS) :
    P.adjoint ∘ₗ ρ (s * t) ∘ₗ P = (P.adjoint ∘ₗ ρ s ∘ₗ P) ∘ₗ S.besselTranslate t := by
  classical
  refine (basisFun _ ℂ).toBasis.ext fun ⟨d, j⟩ ↦ ext_inner_right_basis (basisFun _ ℂ).toBasis ?_
  rintro ⟨c, i⟩
  -- A term `δ` of the Bessel subgroup over `(d, t⁻¹, d')` gives column `(d, j)` of `r_ψ(t)`.
  obtain ⟨d', δ, hδ, hδ_over⟩ := exists_besselS_mem_termsOver d (inv_mem ht)
  obtain ⟨N, -, hN⟩ := exists_unitary_besselFn_mul (side := .full) hδ
  have h_col : S.besselTranslate t (.single (d, j) 1) =
      ∑ k : S.BesselCoord, N j k • EuclideanSpace.single (d', k) 1 := by
    ext ⟨e, k⟩
    have h_block : starRingEnd ℂ (S.amplitudeSum .full (S.ratMiddle E).besselS e t d (k, j)) =
        if d' = e then S.unipotentCovolume * N j k else 0 := by
      rw [← Complex.star_def, ← amplitudeSum_besselS_inv, amplitudeSum_besselS_apply hδ hδ_over hN]
    by_cases h : d' = e
    · simp [besselTranslate, h_block, h, S.unipotentCovolume_pos.ne', Pi.single_apply,
        Function.swap]
    · simp [besselTranslate, h_block, h, Ne.symm h]
  -- The blocks of all terms transform in the same way, as the set of all terms is stable.
  have h_move : S.amplitudeSum .full .univ c (s * t) d (i, j) =
      ∑ k : S.BesselCoord, star (N j k) * S.amplitudeSum .full .univ c s d' (i, k) := by
    simpa using amplitudeSum_mul_inv_apply (by simp [IsStable] : S.IsStable Set.univ) hδ hδ_over
      (fun γ ↦ by simp) hN c s i j
  simp only [OrthonormalBasis.coe_toBasis, basisFun_apply]
  calc ⟪(P.adjoint ∘ₗ ρ (s * t) ∘ₗ P) (.single (d, j) 1), .single (c, i) 1⟫_ℂ
      = ∑ k : S.BesselCoord,
          star (N j k) * (S.amplitudeSum .full .univ c s d' (i, k) / S.unipotentCovolume) := by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.comp_apply,
          hP (s * t) (c, i) (d, j), h_move, sum_div]
        simp only [mul_div_assoc]
    _ = ⟪((P.adjoint ∘ₗ ρ s ∘ₗ P) ∘ₗ S.besselTranslate t) (.single (d, j) 1),
          .single (c, i) 1⟫_ℂ := by
        simp only [LinearMap.comp_apply, h_col, map_sum, map_smul, sum_inner, inner_smul_left,
          LinearMap.adjoint_inner_left, hP s (c, i), Complex.star_def]

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which contains
a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a double coset of the
definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the Bessel function `W` at
the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V` and `P` a linear map from the
source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the
conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum,
over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral
of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Let
`r_ψ(s) = S.besselTranslate s` be the operator on the source with the same blocks, but summed only
over the `γ` in the Bessel subgroup `besselS` (block unitriangular elements times `U(X₀)`), and let
`R̄₀` be the image of that subgroup in `Ḡ`. Then `ρ(t) P = P r_ψ(t)` for `t` in `R̄₀`. -/
lemma HasAmplitudeBlocks.rep_comp_eq_comp_besselTranslate [HasEnoughRootsOfUnity E 5040]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) {t : S.ResidueGL}
    (ht : t ∈ S.reducedImage besselS) :
    ρ t ∘ₗ P = P ∘ₗ S.besselTranslate t := by
  -- The difference `d` is orthogonal to all translates of the image of `P`, hence to itself.
  ext1 φ
  set d : V := ρ t (P φ) - P (S.besselTranslate t φ) with hd
  have h_orth (s : S.ResidueGL) (φ' : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
      ⟪ρ s (P φ'), d⟫_ℂ = 0 := by
    have h_apply : P.adjoint (ρ (s⁻¹ * t) (P φ)) =
        P.adjoint (ρ s⁻¹ (P (S.besselTranslate t φ))) :=
      LinearMap.congr_fun (hP.adjoint_comp_rep_mul_right s⁻¹ ht) φ
    have h_zero : P.adjoint (ρ s⁻¹ d) = 0 := by
      rw [hd, map_sub, map_sub, ← h_apply, map_mul, mul_apply_eq_comp, sub_self]
    rw [← hρ s⁻¹, ρ.inv_self_apply, ← LinearMap.adjoint_inner_right, h_zero, inner_zero_right]
  have h_self : ⟪d, d⟫_ℂ = 0 := by
    calc ⟪d, d⟫_ℂ = ⟪ρ t (P φ), d⟫_ℂ - ⟪P (S.besselTranslate t φ), d⟫_ℂ := inner_sub_left ..
      _ = 0 := by simpa [h_orth t φ] using h_orth 1 (S.besselTranslate t φ)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h_self)

/-- Equivariance on the left. Let `S` be admissible filling data for a unitary group `G` over the CM
field `E`, which contains a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the
product of the general linear groups over the residue fields at the chosen places above the two
level primes `p₀`, `p₁`. The source is the Euclidean space with coordinates `(c, i)`, where `c` is a
class (a double coset of the definite unitary group `U(X₀)` for the level) and `i` is a coordinate
of the Bessel function `W` at the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V`
and `P` a linear map from the source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of
`P_s = P* ρ(s) P` is the conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and
`A(c, s, c')` is the sum, over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with
reduction `s`, of an integral of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class
`c`). Let `r_ψ(s) = S.besselTranslate s` be the operator on the source with the same blocks, but
summed only over the `γ` in the Bessel subgroup `besselS` (block unitriangular elements times
`U(X₀)`), and let `R̄₀` be the image of that subgroup in `Ḡ`. Then `P_(t s) = r_ψ(t) P_s` for `t` in
`R̄₀`. -/
lemma HasAmplitudeBlocks.adjoint_comp_rep_mul_left [HasEnoughRootsOfUnity E 5040]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) (s : S.ResidueGL)
    {t : S.ResidueGL} (ht : t ∈ S.reducedImage besselS) :
    P.adjoint ∘ₗ ρ (t * s) ∘ₗ P = S.besselTranslate t ∘ₗ (P.adjoint ∘ₗ ρ s ∘ₗ P) := by
  -- The adjoint of `t⁻¹ P = P r_ψ(t⁻¹)` is `P* t = r_ψ(t) P*`.
  have h_adjoint : P.adjoint ∘ₗ ρ t = S.besselTranslate t ∘ₗ P.adjoint := by
    simpa [LinearMap.adjoint_comp, adjoint_rep_of_unitary hρ, adjoint_besselTranslate] using
      congrArg LinearMap.adjoint (hP.rep_comp_eq_comp_besselTranslate hρ (inv_mem ht))
  rw [map_mul, End.mul_eq_comp, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, h_adjoint]
  simp only [LinearMap.comp_assoc]

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which contains
a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`. Suppose `HasAmplitudeBlocks`: the block
`(c, c')` of `P_s = P* ρ(s) P` is the conjugate of `A(c, s, c') / ν`, where
`ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum, over the rational `γ` in `G` such that
`h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs
(`h_c` represents the class `c`). Then the squared Hilbert–Schmidt norm of `P_s - r_ψ(s)` is the
second moment `∑ ‖A'(c, s, c')‖² / ν²` over pairs of classes, where `A'` is summed over the `γ`
outside the Bessel subgroup and `‖·‖` is the Euclidean norm of the entries. -/
lemma HasAmplitudeBlocks.hilbertSchmidtNorm_sub_besselTranslate_sq [HasEnoughRootsOfUnity E 5040]
    (hP : S.HasAmplitudeBlocks ρ P) (s : S.ResidueGL) :
    hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s) ^ 2 =
      secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) {s} := by
  classical
  apply hilbertSchmidtNorm_sq_of_entries
  intro x y
  rw [LinearMap.sub_apply, inner_sub_left, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    LinearMap.comp_apply, hP s x y, amplitudeSum_eq_inter_compl_add_inter Set.univ
      (S.ratMiddle E).besselS]
  simp [besselTranslate, inner_single_right, add_div, Set.univ_inter]

open scoped Classical in
/-- **Second moment near the Bessel subgroup.** Let `S` be admissible filling data for a unitary
group `G` over the CM field `E`, which contains a primitive `5040`-th root of unity, and let
`Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields at the chosen
places above the two level primes `p₀`, `p₁`. The source is the Euclidean space with coordinates
`(c, i)`, where `c` is a class (a double coset of the definite unitary group `U(X₀)` for the level)
and `i` is a coordinate of the Bessel function `W` at the infinite places. Let `ρ` be a
representation of `Ḡ` on `V` and `P` a linear map from the source to `V`. Suppose
`HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the conjugate of
`A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum, over the
rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral of
`W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Let
`r_ψ(s) = S.besselTranslate s` be the operator on the source with the same blocks, but summed only
over the `γ` in the Bessel subgroup `besselS` (block unitriangular elements times `U(X₀)`), and let
`R̄₀` be the image of that subgroup in `Ḡ`. Then `∑ ‖P_s - r_ψ(s)‖² ≤ b⁻¹² 𝒟_id` in Hilbert–Schmidt
norm, the sum being over the `s` that coincide with an element of `R̄₀` above the prime `p_(i+1)`
other than `p_i`. Here `b = S.b ≥ 1000` is the size parameter of `S`, and
`𝒟_id = S.identitySecondMoment` is `#R̄₀` times the dimension of the source. -/
theorem HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le
    [HasEnoughRootsOfUnity E 5040] (hP : S.HasAmplitudeBlocks ρ P) (i : Fin 2) :
    ∑ s : S.ResidueGL with ∃ t ∈ S.reducedImage besselS, s (i + 1) = t (i + 1),
      hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s) ^ 2 ≤
      (S.b ^ 12)⁻¹ * S.identitySecondMoment := by
  simp only [hP.hilbertSchmidtNorm_sub_besselTranslate_sq]
  exact (secondMoment_eq_sum_secondMoment_singleton _
    {s | ∃ t ∈ S.reducedImage besselS, s (i + 1) = t (i + 1)}).symm.trans_le
      (secondMoment_compl_besselS_le (i + 1))

omit ok in
open scoped Classical in
/-- If `#R̄₀ · y ≤ b⁻¹² 𝒟_id`, then `y ≤ b⁻¹² D_X`. Here `R̄₀` is the image of the Bessel subgroup
in `S.ResidueGL`, `b = S.b`, `D_X = sourceDim` and `𝒟_id = identitySecondMoment = #R̄₀ · D_X`. -/
lemma le_sourceDim_div_of_card_nsmul_le {y : ℝ}
    (h_le : #{s : S.ResidueGL | s ∈ S.reducedImage besselS} • y ≤
      (S.b ^ 12)⁻¹ * S.identitySecondMoment) :
    y ≤ S.sourceDim / S.b ^ 12 := by
  rw [identitySecondMoment, nsmul_eq_mul, ← Fintype.card_subtype, card_eq_nat_card, mul_left_comm,
    ← div_eq_inv_mul] at h_le
  exact le_of_mul_le_mul_left h_le (Nat.cast_pos.2 Nat.card_pos)

/-- Suppose `HasAmplitudeBlocks`. For `s` in `S.reducedImage besselS` we have
`P* ρ(s) P - r_ψ(s) = (P* P - 1) r_ψ(s)` with `r_ψ(s) = S.besselTranslate s`, so this operator has
the Hilbert–Schmidt norm of `P* P - 1`. -/
private lemma HasAmplitudeBlocks.hilbertSchmidtNorm_sub_one_eq [HasEnoughRootsOfUnity E 5040]
    (hP : S.HasAmplitudeBlocks ρ P) {s : S.ResidueGL} (hs : s ∈ S.reducedImage besselS) :
    hilbertSchmidtNorm (P.adjoint ∘ₗ P - 1) =
      hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s) := by
  have h_right : P.adjoint ∘ₗ ρ s ∘ₗ P = (P.adjoint ∘ₗ P) ∘ₗ S.besselTranslate s := by
    simpa [End.one_eq_id] using hP.adjoint_comp_rep_mul_right 1 hs
  calc hilbertSchmidtNorm (P.adjoint ∘ₗ P - 1)
    _ = hilbertSchmidtNorm (S.besselTranslate s⁻¹ ∘ₗ (P.adjoint ∘ₗ P - 1).adjoint) := by
      rw [hilbertSchmidtNorm_besselTranslate_comp (inv_mem hs), hilbertSchmidtNorm_adjoint]
    _ = hilbertSchmidtNorm ((P.adjoint ∘ₗ P - 1) ∘ₗ S.besselTranslate s) := by
      rw [← adjoint_besselTranslate, ← LinearMap.adjoint_comp, hilbertSchmidtNorm_adjoint]
    _ = hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s) := by
      rw [h_right, LinearMap.sub_comp, End.one_eq_id, LinearMap.id_comp]

/-- **Near isometry.** Let `S` be admissible filling data for a unitary group `G` over the CM field
`E`, which contains a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the product of
the general linear groups over the residue fields at the chosen places above the two level primes
`p₀`, `p₁`. The source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a
double coset of the definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the
Bessel function `W` at the infinite places. Let `ρ` be a representation of `Ḡ` on `V` and `P` a
linear map from the source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of
`P_s = P* ρ(s) P` is the conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and
`A(c, s, c')` is the sum, over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with
reduction `s`, of an integral of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class
`c`). Then `‖P* P - 1‖² ≤ b⁻¹² D_X` in Hilbert–Schmidt norm, where `D_X = S.sourceDim` is the
dimension of the source and `b = S.b ≥ 1000` is the size parameter of `S`. -/
theorem HasAmplitudeBlocks.hilbertSchmidtNorm_sub_one_sq_le [HasEnoughRootsOfUnity E 5040]
    (hP : S.HasAmplitudeBlocks ρ P) :
    hilbertSchmidtNorm (P.adjoint ∘ₗ P - 1) ^ 2 ≤ S.sourceDim / S.b ^ 12 := by
  classical
  -- For `s ∈ R̄₀` we have `P_s - r_ψ(s) = (P* P - 1) r_ψ(s)`, which has the norm of `P* P - 1`.
  set D : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) := P.adjoint ∘ₗ P - 1
  have h_eq (s : S.ResidueGL) (hs : s ∈ S.reducedImage besselS) :
      hilbertSchmidtNorm D = hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s) :=
    hP.hilbertSchmidtNorm_sub_one_eq hs
  refine le_sourceDim_div_of_card_nsmul_le ?_
  calc #{s : S.ResidueGL | s ∈ S.reducedImage besselS} • hilbertSchmidtNorm D ^ 2
    _ ≤ ∑ s with s ∈ S.reducedImage besselS,
        hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s) ^ 2 :=
      card_nsmul_le_sum _ _ _ fun s hs ↦ by rw [h_eq s (mem_filter.1 hs).2]
    _ ≤ ∑ s with ∃ t ∈ S.reducedImage besselS, s (0 + 1) = t (0 + 1),
        hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun s _ hs ↦ ⟨s, hs, rfl⟩)
        fun s _ _ ↦ sq_nonneg _
    _ ≤ (S.b ^ 12)⁻¹ * S.identitySecondMoment :=
      hP.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le 0

omit ok in
/-- The identity of the source has squared Hilbert–Schmidt norm `D_X = sourceDim`. -/
lemma hilbertSchmidtNorm_one_sq_eq_sourceDim :
    hilbertSchmidtNorm (1 : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord))) ^ 2 =
      S.sourceDim := by
  simp [hilbertSchmidtNorm_sq_eq_sum (basisFun _ ℂ), sourceDim]

/-- Let `S` be admissible filling data (`Filling`, `IsAdmissible`) for a unitary group `G` over the
CM field `E`, which contains a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the
product of the general linear groups over the residue fields at the chosen places above the two
level primes `p₀`, `p₁`. The source is the Euclidean space with coordinates `(c, i)`, where `c` is a
class (a double coset of the definite unitary group `U(X₀)` for the level) and `i` is a coordinate
of the Bessel function `W` at the infinite places. Let `ρ` be a representation of `Ḡ` on `V` and `P`
a linear map from the source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of
`P_s = P* ρ(s) P` is the conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and
`A(c, s, c')` is the sum, over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with
reduction `s`, of an integral of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class
`c`). Then `‖P* P‖² ≤ 2 D_X` in Hilbert–Schmidt norm, where `D_X = S.sourceDim` is the dimension of
the source. -/
lemma HasAmplitudeBlocks.hilbertSchmidtNorm_adjoint_comp_sq_le [HasEnoughRootsOfUnity E 5040]
    (hP : S.HasAmplitudeBlocks ρ P) :
    hilbertSchmidtNorm (P.adjoint ∘ₗ P) ^ 2 ≤ 2 * S.sourceDim := by
  -- `‖P* P‖ ≤ ‖P* P - 1‖ + ‖1‖ ≤ (1/3 + 1) ‖1‖`
  have hb : 1000 ≤ S.b := S.thousand_le_b
  set one : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) := 1
  have h_triangle : hilbertSchmidtNorm (P.adjoint ∘ₗ P) ≤ hilbertSchmidtNorm (P.adjoint ∘ₗ P - one)
    + hilbertSchmidtNorm one := by
    simpa only [hilbertSchmidtNorm, sub_add_cancel] using
      map_add_le_add (TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ _ _)
        (P.adjoint ∘ₗ P - one) one
  have h_near : hilbertSchmidtNorm (P.adjoint ∘ₗ P - one) ≤ hilbertSchmidtNorm one / 3 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide)
      (div_nonneg (hilbertSchmidtNorm_nonneg _) zero_le_three) ?_
    grw [hP.hilbertSchmidtNorm_sub_one_sq_le, div_pow, hilbertSchmidtNorm_one_sq_eq_sourceDim,
      ← hb]
    gcongr
    norm_num
  rw [← hilbertSchmidtNorm_one_sq_eq_sourceDim]
  nlinarith [hilbertSchmidtNorm_nonneg (P.adjoint ∘ₗ P), hilbertSchmidtNorm_nonneg one]

/-- **Second moment.** Let `S` be admissible filling data (`Filling`, `IsAdmissible`) for a unitary
group `G` over the CM field `E`, which carries Weil data (a primitive `5040`-th root of unity and a
splitting character, see `WeilData`), and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a double coset of the
definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the Bessel function `W` at
the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V` and `P` a linear map from the
source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the
conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum,
over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral
of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Then
`∑ ‖P_s‖² ≤ (1 + 9 b⁻⁴) 𝒟_main` in Hilbert–Schmidt norm, the sum being over all `s` in `Ḡ`. Here
`b = S.b ≥ 1000` is the size parameter of `S`, and `𝒟_main = S.mainSecondMoment` is the square of
the dimension of the source divided by the product of `S.besselDegree` (the product of the degree
constants of the local Bessel systems) and `New.mass` (the sum of `1 / #Aut` over the genus of the
standard lattice). -/
theorem HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le [WeilData E] (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) :
    ∑ s : S.ResidueGL, hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P) ^ 2 ≤
      (1 + 9 / S.b ^ 4) * S.mainSecondMoment := by
  -- `s ↦ ‖P_s‖²` has positive type and `‖P_1‖² ≤ 2 D_X`, so `sum_secondMoment_le` applies.
  have h_gram (s t : S.ResidueGL) : ⟪hilbertSchmidtVector ((ρ s ∘ₗ P) ∘ₗ (ρ s ∘ₗ P).adjoint),
      hilbertSchmidtVector ((ρ t ∘ₗ P) ∘ₗ (ρ t ∘ₗ P).adjoint)⟫_ℂ =
        (secondMoment (S.amplitudeSum .full .univ) {s⁻¹ * t} : ℝ) := by
    rw [inner_hilbertSchmidtVector_translate hρ, hP.hilbertSchmidtNorm_sq_eq_secondMoment]
  have h_one : secondMoment (S.amplitudeSum .full .univ) {1} ≤ 2 * S.sourceDim := by
    rw [← hP.hilbertSchmidtNorm_sq_eq_secondMoment, map_one, End.one_eq_id (M := V),
      LinearMap.id_comp]
    exact hP.hilbertSchmidtNorm_adjoint_comp_sq_le
  simpa [hP.hilbertSchmidtNorm_sq_eq_secondMoment] using sum_secondMoment_le _ h_gram h_one

/-! ## Good forms: the remainder -/

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
open scoped Classical in
/-- **The remainder.** Let `S` be admissible filling data (`Filling`, `IsAdmissible`) for a unitary
group `G` over the CM field `E`, which contains a primitive `5040`-th root of unity, and let
`Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields at the chosen
places above the two level primes `p₀`, `p₁`. The source is the Euclidean space with coordinates
`(c, i)`, where `c` is a class (a double coset of the definite unitary group `U(X₀)` for the level)
and `i` is a coordinate of the Bessel function `W` at the infinite places. Let `ρ` be a unitary
representation of `Ḡ` on `V` and `P` a linear map from the source to `V`. Suppose
`HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the conjugate of
`A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum, over the
rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral of
`W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Let
`r_ψ(s) = S.besselTranslate s` be the operator on the source with the same blocks, but summed only
over the `γ` in the Bessel subgroup `besselS` (block unitriangular elements times `U(X₀)`). Write
`Ḡ = G_0 × G_1`, where `G_i` is the factor above `p_i`, made of matrices indexed by the basis
`𝔰.BesselIndex` of the hermitian space of shape `𝔰`, and embedded by `Pi.mulSingle i`. Then for a
central idempotent `x = ∑ x(t) t` of `ℂ[G_i]` (an idempotent whose coefficients form a class
function; it is then self-adjoint) we have `‖∑ x(t) (P_t - r_ψ(t))‖² ≤ b⁻¹² D_X` in Hilbert–Schmidt
norm, the sum being over `t` in `G_i`. Here `b = S.b ≥ 1000` is the size parameter of `S` and
`D_X = S.sourceDim` is the dimension of the source. -/
lemma HasAmplitudeBlocks.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le
    [HasEnoughRootsOfUnity E 5040] {ρ : Representation ℂ S.ResidueGL V}
    {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V} (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (v v' : V), ⟪ρ s v, ρ s v'⟫_ℂ = ⟪v, v'⟫_ℂ) (i : Fin 2)
    {x : MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}
    (hx : IsCentralProj x) :
    hilbertSchmidtNorm (∑ t : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val),
        x.coeff t •
          (P.adjoint ∘ₗ ρ (Pi.mulSingle i t) ∘ₗ P - S.besselTranslate (Pi.mulSingle i t))) ^ 2 ≤
      S.sourceDim / S.b ^ 12 := by
  -- Put `P'_s = P_s - r_ψ(s)` and `P'_x = ∑ x(t) P'_t`. The map `f ↦ ∑ x(t) f(· t)` is a
  -- contraction on functions on the group. Apply it to `P'` cut down to `Ω = R̄₀ G_i`, where `R̄₀`
  -- is the image of the Bessel subgroup; the value at `s ∈ R̄₀` is `r_ψ(s) P'_x`, which has the
  -- norm of `P'_x`.
  let G (j : Fin 2) : Type := ∀ w : S.chosenPlaces j, GL 𝔰.BesselIndex (ResField w.val)
  let φ : G i →* S.ResidueGL := MonoidHom.mulSingle G i
  let P' (s : S.ResidueGL) : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :=
    P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s
  let Ω : Set S.ResidueGL := {s | ∃ r ∈ S.reducedImage besselS, s (i + 1) = r (i + 1)}
  -- `f` is `P'` cut down to `Ω`, with values in the Hilbert space of operators.
  let f (s : S.ResidueGL) :
      PiLp 2 fun _ : Fin (finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord))) ↦
        EuclideanSpace ℂ (S.Classes × S.BesselCoord) :=
    if s ∈ Ω then hilbertSchmidtVector (P' s) else 0
  have h_left {s : S.ResidueGL} (hs : s ∈ S.reducedImage besselS) (u : S.ResidueGL) :
      P' (s * u) = S.besselTranslate s ∘ₗ P' u := by
    simp only [P', hP.adjoint_comp_rep_mul_left hρ u hs, besselTranslate_mul_left hs,
      LinearMap.comp_sub, End.mul_eq_comp]
  have h_value {s : S.ResidueGL} (hs : s ∈ S.reducedImage besselS) :
      ‖∑ t : G i, x.coeff t • f (s * φ t)‖ = hilbertSchmidtNorm
        (∑ t : G i, x.coeff t • P' (φ t)) := by
    -- `φ t` is trivial above the other prime, so `s * φ t` lies in `Ω`.
    have h_mem (t : G i) : s * φ t ∈ Ω := ⟨s, hs, by simp [φ]⟩
    have h_sum : ∑ t : G i, x.coeff t • f (s * φ t) =
        hilbertSchmidtVector (S.besselTranslate s ∘ₗ ∑ t : G i, x.coeff t • P' (φ t)) := by
      simp only [f, h_mem, ite_true, h_left hs, ← End.mul_eq_comp, mul_sum, mul_smul_comm, map_sum,
        map_smul]
    rw [h_sum, norm_hilbertSchmidtVector, hilbertSchmidtNorm_besselTranslate_comp hs]
  have h_conv : ∑ s : S.ResidueGL, ‖∑ t : G i, x.coeff t • f (s * φ t)‖ ^ 2 ≤
      ∑ s : S.ResidueGL, ‖f s‖ ^ 2 := by
    calc ∑ s : S.ResidueGL, ‖∑ t : G i, x.coeff t • f (s * φ t)‖ ^ 2
      _ = ∑ s : S.ResidueGL, ‖∑ t : G i, x.coeff t • f ((φ t)⁻¹ * s)⁻¹‖ ^ 2 := by
        rw [← Equiv.sum_comp (Equiv.inv S.ResidueGL)]
        simp
      _ ≤ ∑ s : S.ResidueGL, ‖f s⁻¹‖ ^ 2 := hx.sum_norm_sq_conv_le φ fun s ↦ f s⁻¹
      _ = ∑ s : S.ResidueGL, ‖f s‖ ^ 2 := Equiv.sum_comp (Equiv.inv S.ResidueGL) fun s ↦ ‖f s‖ ^ 2
  refine le_sourceDim_div_of_card_nsmul_le ?_
  calc #{s : S.ResidueGL | s ∈ S.reducedImage besselS} • hilbertSchmidtNorm
         (∑ t : G i, x.coeff t • P' (φ t)) ^ 2
    _ ≤ ∑ s : S.ResidueGL with s ∈ S.reducedImage besselS, ‖∑ t : G i,
      x.coeff t • f (s * φ t)‖ ^ 2 :=
      card_nsmul_le_sum _ _ _ fun s hs ↦ by rw [h_value (mem_filter.1 hs).2]
    _ ≤ ∑ s : S.ResidueGL, ‖∑ t : G i, x.coeff t • f (s * φ t)‖ ^ 2 := by grw [← subset_univ]
    _ ≤ ∑ s : S.ResidueGL, ‖f s‖ ^ 2 := h_conv
    _ = ∑ s : S.ResidueGL with s ∈ Ω, hilbertSchmidtNorm (P' s) ^ 2 := by
      simp [f, sum_filter, apply_ite (‖·‖), ite_pow, norm_hilbertSchmidtVector]
    _ ≤ (S.b ^ 12)⁻¹ * S.identitySecondMoment :=
      hP.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le i

end Moments

end New.Filling
