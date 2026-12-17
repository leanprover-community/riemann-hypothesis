module

import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
public import New.Congruences.FirstOrder.RibetMatrices
import TauCeti.LinearAlgebra.Matrix.Charpoly.Family
import TauCeti.RepresentationTheory.GroupAlgebra.MatrixCoordinates
import TauCeti.RepresentationTheory.GroupAlgebra.Ribet.Element
import TauCeti.RepresentationTheory.GroupAlgebra.TraceIdeal
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Ribet

/-!
# Ribet's method to first order over a discrete valuation ring

This file proves an algebraic form of Ribet's method to first order that does not involve Galois
groups. Here `u x` (`x : Y`) is a finite family of representations of a group `G` over a discrete
valuation ring `O`; at certain `x`, `u x` is the sum of a main summand (the block) and of
characters. The file glues the matrices of tied rows for the block and for the characters, so that
one element serves the determinants of all combinations `∑ ω g (u x g - 1)`, and passes from
coefficients modulo powers of `p` to coefficients in `K/O`. The result is applied to Galois
representations in `New.Selmer.ribet_columns`.

In that application the data of `New.Selmer.exists_isCommonRibetElement_addVal_le` are as follows.
The elements `τ (j, true)` and `φ (j, true)` are a tame generator and a Frobenius element at the new
place `j`, and `τ (j, false)`, `φ (j, false)` are the inverses of their conjugates. The `δ v` are
tame generators at the old places, `γ x` acts on the summand by a scalar `y x` with `y x - 1` a
unit, `a` generates the cyclotomic quotient, `p` is `ℓ ^ ν`, and `C : O` is the cost of telling the
characters apart. The `X j` are free variables; only the coefficients of the monomials that divide
`∏ X j` are read.

## Main definitions and results

* `New.Selmer.exists_isCommonRibetElement_addVal_le`: the determinants of all combinations
  `∑ ω g (u x g - 1)` have one Ribet element whose coefficient comes from `O` and has bounded
  valuation. The proof finds matrices of tied rows with bounded determinant on the block
  (`exists_tiedRows_addVal_det_le`) and on the characters (`nonempty_characterRows`), and glues them
  (`exists_traceIdeal_multiplier_eq_sum_det`).
* `New.Selmer.exists_traceIdeal_multiplier_eq_sum_det`: the gluing, on the set where `u x` is the
  block `ρ x` plus the characters `ξ e`, with `ξ 0 = 1`.

Notions from other files:
* `New.Selmer.ribetCocyclesIn u ρ B`: the cocycles `G → B^d` for `ρ` that obey the linear relations
  among the families `(u x g - 1)_x`.
* `New.Selmer.IsCommonRibetElement` (`FittingBlock`): one `f : S` that serves as Ribet element for
  a family `β` of functions `β i : Y → L`.
* `New.Selmer.IsTraceIdeal` (`FittingBlock`): `S` holds the characteristic polynomials, and the
  `S`-module `𝒥` holds the traces of given relations.
* `New.Selmer.tiedRows` (`RibetMatrices`): the rows whose element `∑ r i (gen i - 1)` lies in the
  tie ideal.
-/

@[expose] public section

section RibetFirstOrder

namespace New.Selmer

open IsDiscreteValuationRing Matrix Module Submodule Polynomial MonoidAlgebra Finset Sum
  CompleteLattice

open Finsupp (linearCombination)

open MvPolynomial hiding X C aeval eval funext comap ext

attribute [local instance] algebraMvPolynomial

section Steps

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

variable {p : O} {τ φ : J × Bool → G} {ε : J → O[X]}

/-! ### The gluing -/

/-- View a `New.Selmer.IsTraceIdeal` over `O` as a `TauCeti.IsTraceIdeal` for the matrices mapped
into `L`. -/
private lemma toTauCeti_isTraceIdeal
    (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε) :
    TauCeti.IsTraceIdeal 𝒥 (fun x g ↦ (u x g).map (algebraMap O L)) p τ φ Prod.fst ε := by
  let Φ : Matrix σ σ O →ₐ[O] Matrix σ σ L := (Algebra.ofId O L).mapMatrix
  have hmap (A : Matrix σ σ O) : A.map (algebraMap O L) = Φ A := rfl
  have htr (A : Matrix σ σ O) : (Φ A).trace = algebraMap O L A.trace :=
    (AddMonoidHom.map_trace (algebraMap O L).toAddMonoidHom A).symm
  refine ⟨h𝒥.X_mem, fun g n ↦ ?_, fun g ↦ ?_, fun g i ↦ ?_⟩
  · simp only [Matrix.charpoly_map, Polynomial.coeff_map]
    exact h𝒥.charpoly_coeff_mem g n
  · simp only [hmap, htr, Algebra.smul_def, ← map_mul]
    exact h𝒥.smul_trace_mem g
  · simp only [hmap, ← map_one Φ, ← map_sub Φ, Polynomial.aeval_algHom_apply Φ, ← map_mul Φ, htr]
    exact h𝒥.trace_relation_mem g i

/-- If `u x` is a block `ρ` plus characters `ξ e` with `ξ 0 = 1`, every combination
`∑ ω g (u x g - 1)` has determinant zero: its column at `ξ 0` is zero. -/
lemma det_linearCombination_sub_one_eq_zero {r : Type} {t : ℕ} [NeZero t]
    (blockEquiv : r ⊕ Fin t ≃ σ) {x : Y} {ρ : G → Matrix r r O} {ξ : Fin t → G →* O} (hξ₀ : ξ 0 = 1)
    (hu : ∀ g : G, u x g = reindex blockEquiv blockEquiv
      (fromBlocks (ρ g) 0 0 (diagonal fun e : Fin t ↦ ξ e g)))
    (ω : G →₀ O) : (linearCombination O (fun g : G ↦ u x g - 1) ω).det = 0 := by
  have h_column (g : G) (i : σ) :
      u x g i (blockEquiv (inr 0)) = (1 : Matrix σ σ O) i (blockEquiv (inr 0)) := by
    obtain ⟨i | i, rfl⟩ := blockEquiv.surjective i
    · simp [hu]
    · simp +contextual [hu, hξ₀, Matrix.one_apply, diagonal_apply]
  refine det_eq_zero_of_column_eq_zero (blockEquiv (inr 0)) fun i ↦ ?_
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Matrix.sum_apply, h_column]

/-- The gluing. Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`). On a finite `𝓧`,
`u x` is, after reindexing along `blockEquiv`, the block `ρ x` plus the characters `ξ e`, with
`ξ 0 = 1`.
Further let `S` be an algebra of families `Y → L[X j]`, where `L[X j]` is `MvPolynomial J L`, and
`𝒥` an `S`-module of such families; `S` contains the `X j` and the coefficients of the
characteristic polynomials of the `u x g`, and `𝒥` the traces under the `u x` of the `p g` and of
the ties (see below) times `g` (`IsTraceIdeal`). Representations act on `O[X j][G]` through
`polyAction` and characters through `polyChar`. Let `γ x` act on `ρ x` by a scalar `y x` with
`y x - 1` a unit and trivially on the characters, and let `q₀` be `μ₀` on `ξ 0` and `0` on the
other characters. Let `B₀` and the `M i` (`i : κ`) be matrices of tied rows for
`ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ' - 1)` (`tiedNormalizer`), and `wt i` weights. Then one
`f : S` multiplies the determinants of all
combinations `∑ ω g (u x g - 1)` into `𝒥`, and its value at `x ∈ 𝓧` is
`∑ wt i μ₀ det (B₀ on the block) ∏ det (M i on ξ e)`. A row `r` over `O[X j][G]` is tied
(`tiedRows`) if `∑ r i (gen i - 1)` lies in `tieIdeal`, the left ideal of `O[X j][G]` spanned by the
elements that every `u x` kills, by `p I`, by the ties `τ l - 1 - X j * (ε j)(φ l) * (φ l - 1)` for
`l = (j, b)`, and by `I ρ₀`; here `p : O`, the `τ l` and `φ l` are elements of `G`, the `ε j` are
polynomials over `O`, and `I` is the augmentation ideal. -/
lemma exists_traceIdeal_multiplier_eq_sum_det {r : Type} [Fintype r] [DecidableEq r]
    {t : ℕ} [NeZero t] (blockEquiv : r ⊕ Fin t ≃ σ) {𝓧 : Set Y} [Finite 𝓧]
    (ρ : 𝓧 → G →* Matrix r r O) {ξ : Fin t → G →* O} (hξ₀ : ξ 0 = 1)
    (hu_block : ∀ (x : 𝓧) (g : G),
      u x g = reindex blockEquiv blockEquiv
        (fromBlocks (ρ x g) 0 0 (diagonal fun e : Fin t ↦ ξ e g)))
    (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε)
    {ι : Type} [Fintype ι] [DecidableEq ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z)
    {γ : 𝓧 → G} {y : 𝓧 → O} (hργ : ∀ x : 𝓧, ρ x (γ x) = y x • 1)
    (hy_unit : ∀ x : 𝓧, IsUnit (y x - 1)) (hξγ : ∀ (x : 𝓧) (e : Fin t), ξ e (γ x) = 1)
    {γ' a : G} {c₁ : O} {q₀ : (MvPolynomial J O)[G]} {μ₀ : MvPolynomial J O}
    (hq₀ : ∀ e : Fin t, polyChar J (ξ e) q₀ = if e = 0 then μ₀ else 0)
    (B₀ : Matrix ι ι (MvPolynomial J O)[G])
    (hB₀ : ∀ i : ι, B₀ i ∈ tiedRows u gen p τ φ ε (tiedNormalizer J γ' a c₁))
    {κ : Type} [Fintype κ] (wt : κ → MvPolynomial J O) (M : κ → Matrix ι ι (MvPolynomial J O)[G])
    (hM : ∀ (i : κ) (j : ι), M i j ∈ tiedRows u gen p τ φ ε (tiedNormalizer J γ' a c₁)) :
    ∃ f : S,
      (∀ ω : G →₀ O, (f : Y → MvPolynomial J L) * (fun x : Y ↦ MvPolynomial.C
        (algebraMap O L (linearCombination O (fun g : G ↦ u x g - 1) ω).det)) ∈ 𝒥) ∧
      ∀ x : 𝓧, (f : Y → MvPolynomial J L) x =
        algebraMap (MvPolynomial J O) (MvPolynomial J L) (∑ i : κ, wt i * (μ₀ *
          (Matrix.comp ι ι r r (MvPolynomial J O) (B₀.map (polyAction J (ρ x)))).det *
            ∏ e : Fin t, ((M i).map (polyChar J (ξ e))).det)) := by
  have hpoly {n : Type} [Fintype n] [DecidableEq n] (v : G →* Matrix n n O) (g : G) :
      polyAction J v (.single g 1) = (v g).map (algebraMap O (MvPolynomial J O)) := by
    rw [polyAction_single, one_smul]
    rfl
  have hη (e : Fin t) (g : G) :
      polyChar J (ξ e) (.single g 1) = algebraMap O (MvPolynomial J O) (ξ e g) := by
    rw [polyChar_single, one_mul, MvPolynomial.algebraMap_eq]
  have hz' (g : G) (x : Y) : u x g - 1 = ∑ i, z g i • (u x (gen i) - 1) := by
    rw [← congrFun (hz g) x, Fintype.linearCombination_apply, Finset.sum_apply]
    rfl
  have hρ₀ : tiedNormalizer J γ' a c₁ = TauCeti.tiedNormalizer γ' a c₁ :=
    (TauCeti.tiedNormalizer_def γ' a c₁).symm
  obtain ⟨f, hfS, hf𝒥, hf⟩ := TauCeti.exists_ribet_element_sum_of_isTraceIdeal
    (e := blockEquiv) (u := fun x g ↦ u x g) (toTauCeti_isTraceIdeal u 𝒥 h𝒥)
    (fun x ↦ hpoly (u x)) hz' (fun x ↦ polyAction J (ρ x)) (fun e ↦ polyChar J (ξ e))
    (fun x ↦ TauCeti.map_eq_reindex_fromBlocks (hu_block x) (hpoly (u x)) (hpoly (ρ x)) hη)
    0 (fun g ↦ by rw [hη, hξ₀, MonoidHom.one_apply, map_one]) γ y
    (fun x ↦ by rw [polyAction_single, one_smul, hργ, map_smul, map_one]) hy_unit
    (fun x e ↦ by rw [hη, hξγ, map_one]) γ' a c₁ hq₀ B₀ (hρ₀ ▸ hB₀) wt M (hρ₀ ▸ hM)
  exact ⟨⟨f, hfS⟩, hf𝒥, hf⟩

/-- Finitely many generators. Let `u x` (`x : Y`) be finitely many matrix representations of `G`
over the discrete valuation ring `O`. There are a finite `s₀ ⊆ G` and vectors `z g` over `O` with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`), where `gen` lists
the `δ w`, the members of `s₀` and those of `s` (`ribetGenerators`). -/
lemma exists_areCoordinates_ribetGenerators [DVR O] [Fintype Y] [Fintype W]
    (δ : W → G) (s : Finset G) :
    ∃ (s₀ : Finset G) (z : G → W ⊕ s₀ ⊕ s → O),
      AreCoordinates u (ribetGenerators δ s₀ s) z := by
  classical
  let v (g : G) : Y → Matrix σ σ O := fun x ↦ u x g - 1
  obtain ⟨s₀, hs₀⟩ :=
    ((fg_iff_compact (⨆ g : G, O ∙ v g)).1 .of_finite).exists_finset_of_le_iSup _ le_rfl
  let T := Fintype.linearCombination O fun i ↦ v (ribetGenerators δ s₀ s i)
  have h_range : ⨆ g ∈ s₀, (O ∙ v g) ≤ T.range := iSup₂_le fun g hg ↦
    (span_singleton_le_iff_mem _ _).2 ⟨Pi.single (inr (inl ⟨g, hg⟩)) 1, by simp [T]⟩
  choose z hz using fun g ↦
    LinearMap.mem_range.1 (hs₀.trans h_range (mem_iSup_of_mem g (mem_span_singleton_self _)))
  exact ⟨s₀, z, hz⟩

namespace CharacterRows

variable {u : Y → G →* Matrix σ σ O}
variable [DVR O] [Fintype J] [LinearOrder J] [DecidableEq G] {t : ℕ} {ξ : Fin t → G →* O}
  [Fintype W] [DecidableEq W] {δ : W → G} {o : W → O[X]} {s₀ s : Finset G} {γ a : G} {c₁ C : O}
  {ty : J →o Fin t} {b : Fin t → ℕ∞} (R : CharacterRows u ξ δ o s₀ s γ a c₁ C p τ φ ε ty b)

/-- Let `R` be a system of matrices for the characters `ξ e`, `e : Fin t` (`CharacterRows`). For
each `e` it has `R.count e` matrices `R.charMatrix e j` over `O[X j]` and weights `R.coeff e j` with
`∑ j, R.coeff e j det (R.charMatrix e j) = R.detSum e`. For each choice `i` of one index `i e` for
every `e`, it has a matrix `R.tiedMatrix i` over `O[X j][G]` whose determinant on `ξ e` is
`c₀ det (R.charMatrix e (i e))`, where `c₀ = (∏ o v (1)) C ^ #s`. Then the products over `e` of the
determinants of `R.tiedMatrix i` on the `ξ e`, summed with the weights `∏ R.coeff e (i e)`, give
`c₀ ^ t ∏ R.detSum e`. -/
lemma sum_prod_coeff_mul_prod_det_tiedMatrix :
    ∑ i : ∀ e : Fin t, Fin (R.count e),
        (∏ e : Fin t, R.coeff e (i e)) * ∏ e : Fin t,
          ((R.tiedMatrix i).map (polyChar J (ξ e))).det =
      MvPolynomial.C ((∏ v : W, (o v).eval 1) * C ^ #s) ^ t * ∏ e : Fin t, R.detSum e := by
  set c₀ : MvPolynomial J O := MvPolynomial.C ((∏ v : W, (o v).eval 1) * C ^ #s) with hc₀
  calc _ = ∑ i : ∀ e : Fin t, Fin (R.count e), c₀ ^ t * ∏ e,
         R.coeff e (i e) * (R.charMatrix e (i e)).det := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [R.det_map, ← hc₀, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        ring
    _ = c₀ ^ t * ∏ e, ∑ j, R.coeff e j * (R.charMatrix e j).det := by
      rw [Fintype.prod_sum, Finset.mul_sum]
    _ = c₀ ^ t * ∏ e, R.detSum e := by simp only [R.sum_det]

/-- Let `O` be a discrete valuation ring with additive valuation `v = addVal O`, and let `R` be a
system of matrices for the characters `ξ e`, `e : Fin t` (`CharacterRows`). It has polynomials
`R.multiplier e` in the variables `X j` with
`R.detSum e + R.correction e = R.multiplier e * ∏ j with ty j = e, X j`, and the constant term of
`R.multiplier e` has valuation at most `b e + (#{j | ty j = e} + #s) v(C)`. As the sets
`{j | ty j = e}` partition `J`, the constant term of `∏ R.multiplier e` has valuation at most
`∑ b e + (#J + t #s) v(C)`. -/
lemma addVal_constantCoeff_prod_le :
    addVal O (constantCoeff (∏ e : Fin t, R.multiplier e)) ≤
      ∑ e : Fin t, b e + (Fintype.card J + t * #s) * addVal O C := by
  have h_card : ∑ e : Fin t, (#{j : J | ty j = e} : ℕ∞) = Fintype.card J := by
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _, card_univ]
  rw [map_prod, addVal_prod]
  calc _ ≤ ∑ e : Fin t, (b e + (#{j : J | ty j = e} + #s) * addVal O C) :=
        sum_le_sum fun e _ ↦ R.addVal_constantCoeff_le e
    _ = _ := by simp [sum_add_distrib, ← sum_mul, h_card]

/-- The scalar `(∏ v, (o v).eval 1) * C ^ #s` pulled out of each character's tied determinant
sum. -/
private noncomputable abbrev baseScalar (o : W → O[X]) (C : O) (s : Finset G) : O :=
  (∏ v : W, (o v).eval 1) * C ^ #s

/-- The polynomial factor `D * .C (C * baseScalar o C s ^ t)` multiplying `∏ R.detSum e` after
summing the weighted tied character matrices. -/
private noncomputable abbrev scaledFactor (o : W → O[X]) (C : O) (s : Finset G) (t : ℕ)
    (D : MvPolynomial J O) : MvPolynomial J O :=
  D * .C (C * baseScalar o C s ^ t)

/-- For any factor `D : MvPolynomial J O`, evaluating the weighted sum of
`(.C C * D) * ∏ det (R.tiedMatrix i)` in `MvPolynomial J L` and reading the coefficient at a
monomial `i ≤ ∑ j, single j 1` yields the constant term of
`scaledFactor o C s t D * ∏ R.multiplier e` at `i = ∑ j, single j 1` and `0` at every proper
divisor. -/
private lemma coeff_map_sum_prod_coeff_mul_det_tiedMatrix (D : MvPolynomial J O)
    {i : J →₀ ℕ} (hi : i ≤ ∑ j : J, .single j 1) :
    (algebraMap (MvPolynomial J O) (MvPolynomial J L)
      (∑ k : ∀ e : Fin t, Fin (R.count e), (∏ e : Fin t, R.coeff e (k e)) *
        (.C C * D * ∏ e : Fin t, ((R.tiedMatrix k).map (polyChar J (ξ e))).det))).coeff i =
      algebraMap O L (if ∑ j : J, .single j 1 = i then
        constantCoeff (scaledFactor o C s t D * ∏ e : Fin t, R.multiplier e)
      else 0) := by
  have h_sum : ∑ k : ∀ e : Fin t, Fin (R.count e), (∏ e : Fin t, R.coeff e (k e)) *
        (.C C * D * ∏ e : Fin t, ((R.tiedMatrix k).map (polyChar J (ξ e))).det) =
      scaledFactor o C s t D * ∏ e : Fin t, R.detSum e := by
    calc ∑ k : ∀ e : Fin t, Fin (R.count e), (∏ e : Fin t, R.coeff e (k e)) *
          (.C C * D * ∏ e : Fin t, ((R.tiedMatrix k).map (polyChar J (ξ e))).det)
        = .C C * D * ∑ k : ∀ e : Fin t, Fin (R.count e),
          (∏ e : Fin t, R.coeff e (k e)) *
            ∏ e : Fin t, ((R.tiedMatrix k).map (polyChar J (ξ e))).det := by
          simp only [Finset.mul_sum, mul_left_comm (∏ e, R.coeff e _)]
      _ = .C C * D * (.C (baseScalar o C s) ^ t * ∏ e : Fin t, R.detSum e) := by
          rw [R.sum_prod_coeff_mul_prod_det_tiedMatrix]
      _ = scaledFactor o C s t D * ∏ e : Fin t, R.detSum e := by
          simp only [scaledFactor, map_mul, map_pow]
          ring
  rw [h_sum, ← coeff_mul_prod_of_mem_colon ty R.correction_mem_colon R.add_eq_mul_prod _ hi]
  exact MvPolynomial.coeff_map (algebraMap O L) (scaledFactor o C s t D * ∏ e : Fin t, R.detSum e) i

end CharacterRows
end Steps

section Lemma

variable {O L Y G J σ r W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ]
  [DecidableEq σ] [Fintype r] [DecidableEq r] [Group G] (u : Y → G →* Matrix σ σ O)
  {S : Subalgebra O (Y → MvPolynomial J L)} (𝒥 : Submodule S (Y → MvPolynomial J L))

/-- Membership in `ribetCocyclesIn`: `c` is a cocycle for `ρ`, and it obeys every linear relation
among the families `u · g - 1`. -/
lemma mem_ribetCocyclesIn_iff {ρ : G →* Matrix r r O}
    {B : Type} [AddCommGroup B] [Module O B] {c : G → r → B} :
    c ∈ ribetCocyclesIn u ρ B ↔ c ∈ obeying (cocycleRelations ρ) B ∧ ∀ θ : G →₀ O,
      linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0 → linearCombination O c θ = 0 :=
  Iff.rfl

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, and let `f` be an
injective linear map of coefficient modules. Then `c` is a cocycle for `ρ` with `∑ θ g • c g = 0`
whenever `∑ θ g • (u x g - 1) = 0` for all `x` (`ribetCocyclesIn`) if and only if `f ∘ c` is one. -/
lemma comp_mem_ribetCocyclesIn_iff
    {ρ : G →* Matrix r r O} {B B' : Type} [AddCommGroup B] [Module O B] [AddCommGroup B']
    [Module O B'] {f : B →ₗ[O] B'} (hf : Function.Injective f) {c : G → r → B} :
    (fun (g : G) (i : r) ↦ f (c g i)) ∈ ribetCocyclesIn u ρ B' ↔ c ∈ ribetCocyclesIn u ρ B := by
  have h_lc (θ : G →₀ O) : linearCombination O (fun (g : G) (i : r) ↦ f (c g i)) θ =
      f.compLeft r (linearCombination O c θ) :=
    (Finsupp.apply_linearCombination O (f.compLeft r) c θ).symm
  rw [mem_ribetCocyclesIn_iff, mem_ribetCocyclesIn_iff]
  refine and_congr (comp_mem_obeying_iff_of_injective f hf) (forall₂_congr fun θ _ ↦ ?_)
  rw [h_lc, map_eq_zero_iff (f.compLeft r) hf.comp_left]

/-- Let `u x` be a finite family of representations of `G` over a discrete valuation ring `O` with
fraction field `K`. The cocycles of `ρ` with values in `K/O` that obey the linear relations among
the families `(u x g - 1)_x` are torsion: the target `Y → M_σ(O)` is noetherian, and each element of
`(K/O)^r` has a nonzero denominator. -/
lemma exists_smul_eq_zero_of_mem_ribetCocyclesIn [DVR O] [Fintype Y]
    {ρ : G →* Matrix r r O} {c : G → r → DivisibleQuot O}
    (hc : c ∈ ribetCocyclesIn u ρ (DivisibleQuot O)) : ∃ a : O, a ≠ 0 ∧ a • c = 0 := by
  have hV : Module.IsTorsion' (r → DivisibleQuot O) (nonZeroDivisors O) := fun v ↦ by
    obtain ⟨a, ha, hv⟩ := exists_common_denominator v
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, funext hv⟩
  obtain ⟨a, ha, h⟩ := TauCeti.exists_mem_forall_smul_eq_zero_of_isTorsion' hV
    ((mem_ribetCocyclesIn_iff u).1 hc).2
  exact ⟨a, nonZeroDivisors.ne_zero ha, funext h⟩

/-- Dividing by a nonzero element `a` identifies the Ribet cocycles modulo `a` that vanish on
`T` and at `γ` with the `a`-torsion of the same cocycles in `Frac(O) / O`. In particular the two
modules have equal length. -/
lemma length_torsionBy_ribetCocyclesVanishingOn [DVR O]
    (ρ : G →* Matrix r r O) (T : Set G) (γ : G) {a : O} (ha : a ≠ 0) :
    length O (torsionBy O (ribetCocyclesVanishingOn u ρ (DivisibleQuot O) T γ) a) =
      length O (ribetCocyclesVanishingOn u ρ (QuotSpan a) T γ) := by
  refine length_torsionBy_eq_of_compLeft (divQuot_injective ha)
    (fun _ hy ↦ exists_divQuot_eq ha hy) fun c ↦ ?_
  have h_zero (g : G) : (fun i ↦ divQuot a (c g i)) = 0 ↔ c g = 0 := by
    simp [funext_iff, map_eq_zero_iff _ (divQuot_injective ha)]
  change (fun g i ↦ divQuot a (c g i)) ∈ ribetCocyclesVanishingOn u ρ _ T γ ↔ _
  simp only [mem_ribetCocyclesVanishingOn,
    comp_mem_ribetCocyclesIn_iff u (divQuot_injective ha), h_zero]

/-- Let `u` be a finite family of representations over a discrete valuation ring `O`. If the
length of the Ribet cocycles vanishing on `T` and at `γ` modulo `a ≠ 0` is strictly below
`addVal O a`, the module modulo `a` and the module in `Frac(O) / O` have equal lengths. -/
lemma length_ribetCocyclesVanishingOn_divisibleQuot_eq_of_lt [DVR O] [Fintype Y]
    (ρ : G →* Matrix r r O) (T : Set G) (γ : G) {a : O} (ha : a ≠ 0)
    (h_lt : length O (ribetCocyclesVanishingOn u ρ (QuotSpan a) T γ) < addVal O a) :
    length O (ribetCocyclesVanishingOn u ρ (DivisibleQuot O) T γ) =
      length O (ribetCocyclesVanishingOn u ρ (QuotSpan a) T γ) := by
  have h_torsion (z : ribetCocyclesVanishingOn u ρ (DivisibleQuot O) T γ) :
      ∃ d : O, d ≠ 0 ∧ d • z = 0 := by
    obtain ⟨hc, -⟩ := (mem_ribetCocyclesVanishingOn u).1 z.property
    obtain ⟨d, hd, hz⟩ := exists_smul_eq_zero_of_mem_ribetCocyclesIn u hc
    exact ⟨d, hd, Subtype.ext hz⟩
  rw [← length_torsionBy_ribetCocyclesVanishingOn u ρ T γ ha] at h_lt ⊢
  exact length_eq_length_torsionBy_of_lt_addVal h_torsion h_lt

/-- Ribet's lemma to first order, for any group and any discrete valuation ring. Let `u x` (`x : Y`)
be a finite family of matrix representations of `G` over `O` and `L` an `O`-algebra; let `S` be an
algebra of families `Y → L[X j]`, where `L[X j]` is `MvPolynomial J L`, and `𝒥` an `S`-module of
such families. (1) On `𝓧`, `u x` is, after reindexing along `blockEquiv`, a block `ρ x` plus
characters `ξ e` with `ξ 0 = 1`, and `ρ π` spans all matrices. (2) An element `γ x` acts on the
block by a scalar `y x` with `y x - 1` a unit, and trivially on the characters. (3) For `p ≠ 0` in
`O`, elements `τ k`, `φ k` of `G` (`k : J × Bool`) and polynomials `ε j` over `O`, `S` contains the
`X j` and the coefficients of the characteristic polynomials of the `u x g`, and `𝒥` contains the
families over `x` of the traces under `u x` of `p g` and of
`(τ k - 1 - X j * (φ k - 1) * (ε j)(φ k)) * g` for `g : G` and `k = (j, b)` (`IsTraceIdeal`); `ε j`
is `1` modulo `p` at the `ξ e (φ k)`. (4) For an element `a` of `G` and each `e`, the product of the
`ξ e a - ξ k a` over `k ≠ e` divides `C`; each `j` has a type `ty j`, monotone in `j`. (5) The
cocycles `c` of `ρ π` with values in `Frac(O) / O` that have `∑ θ g • c g = 0` whenever
`∑ θ g • (u x g - 1) = 0` for all `x` and vanish at the `τ k` and at `γ π` form a module of length
at most `b₀`. (6) The `δ v` are trivial on the characters and `o v * (X - 1)` kills every
`u x (δ v)`. (7) Every module `Z` of character cocycles for `ξ e` satisfies `HasTriangleCost` along
the `j` of type `e`, and a member of `Z` that vanishes on the finite set `s ⊆ G` is zero
(`IsDetectedBy`). Then the determinants of all combinations `∑ ω g (u x g - 1)` lie in `S` and
vanish on `𝓧`, one `f : S` multiplies them into `𝒥`, `f` has on `𝓧` no monomial properly dividing
`∏ X j`, and the coefficient of `∏ X j` in `f π` comes from some `c : O` of valuation at most
`b₀ + ∑ b e + t (∑ val (o v (1)) + 2 #s val C) + (#J + 1) val C`, with `val = addVal O` and `t` the
number of characters. A character cocycle for `ξ e` is a cocycle `c : G → O / p` for `ξ e` that has
`∑ θ g • c g = 0` whenever `∑ θ g • (u x g - 1) = 0` for all `x`, vanishes at the `δ v`, and, if it
vanishes at `γ π`, has `(ξ e g - 1) • c a = 0` for all `g`. `HasTriangleCost` asks for a set `A ⊆ G`
such that, with `Z₀` the part of `Z` vanishing on `A`: for `j` of type `e` and `c ∈ Z₀`, `C` kills
`c (τ (j, true)) - c (τ (j, false))` as soon as `c (τ (i, true)) = c (τ (i, false))` for all `i < j`
and `c (φ (i, true)) = c (φ (i, false))` for the `i < j` of type `e`; and the length of `Z / Z₀`
plus the length of `Z₁` modulo its `C`-torsion is at most `b e`, for every submodule `Z₁ ≤ Z₀` whose
members vanish at all `τ k` and have `c (φ (j, true)) = c (φ (j, false))` for `j` of type `e`. -/
lemma exists_isCommonRibetElement_addVal_le [DVR O] [Fintype Y] [Fintype J] [LinearOrder J]
    {t : ℕ} [NeZero t] (blockEquiv : r ⊕ Fin t ≃ σ)
    -- (1) on `𝓧`, `u x` is the block `ρ x` plus the characters `ξ e`
    {𝓧 : Set Y} (π : 𝓧) (ρ : 𝓧 → G →* Matrix r r O) {ξ : Fin t → G →* O} (hξ₀ : ξ 0 = 1)
    (hu_block : ∀ (x : 𝓧) (g : G),
      u x g = reindex blockEquiv blockEquiv
        (fromBlocks (ρ x g) 0 0 (diagonal fun e : Fin t ↦ ξ e g)))
    (hρ_span : span O (Set.range (ρ π)) = ⊤)
    -- (2) `γ x` is a scalar `y x` on the block, `y x - 1` a unit, and trivial on the characters
    {γ : 𝓧 → G} {y : 𝓧 → O} (hργ : ∀ x : 𝓧, ρ x (γ x) = y x • 1)
    (hy_unit : ∀ x : 𝓧, IsUnit (y x - 1)) (hξγ : ∀ (x : 𝓧) (e : Fin t), ξ e (γ x) = 1)
    -- (3) two relations in `𝒥` for each `j : J`, indexed by `(j, true)` and `(j, false)`, whose
    -- factors `ε` are `1` modulo `p` on the characters
    {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} (hp : p ≠ 0)
    (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε)
    (hε : ∀ (e : Fin t) (k : J × Bool), p ∣ (ε k.1).eval (ξ e (φ k)) - 1)
    -- (4) `a` separates the characters up to `C`; `ty j` is the character that `j` belongs to
    (a : G) {C : O}
    (hC_dvd : ∀ e : Fin t, ∏ k ∈ ({e}ᶜ : Finset (Fin t)), (ξ e a - ξ k a) ∣ C) (ty : J →o Fin t)
    -- (5) the bound `b₀` for cocycles of the block with values in `K/O` that vanish at the `τ k`
    -- and at `γ π`
    {b₀ : ℕ}
    (hb₀ : length O (ribetCocyclesVanishingOn u (ρ π) (DivisibleQuot O) (Set.range τ) (γ π)) ≤ b₀)
    -- (6) elements `δ v`, trivial on the characters, with `u x (δ v)` killed by `o v * (X - 1)`
    [Fintype W] {δ : W → G} {o : W → O[X]} (hξδ : ∀ (v : W) (e : Fin t), ξ e (δ v) = 1)
    (hδ_poly : ∀ (v : W) (x : Y), aeval (u x (δ v)) (o v * (X - 1)) = 0)
    -- (7) a module `Z` of cocycles of `ξ e` modulo `p` costs at most `b e` and is detected by `s`
    {s : Finset G} {b : Fin t → ℕ∞}
    (hb : ∀ (e : Fin t) (Z : Submodule O (G → Unit → QuotSpan p)),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ (γ π) a c) →
      HasTriangleCost Z (fun j : J ↦ τ (j, true)) (fun j : J ↦ τ (j, false))
          (fun j : J ↦ φ (j, true)) (fun j : J ↦ φ (j, false)) {j : J | ty j = e} C (b e) ∧
        IsDetectedBy Z s) :
    ∃ c : O,
      -- (a) `c` is the coefficient of `∏ X j` at `π` in one Ribet element for every `ω`
      IsCommonRibetElement 𝒥
        (fun (ω : G →₀ O) (x : Y) ↦
          algebraMap O L (linearCombination O (fun g : G ↦ u x g - 1) ω).det)
        π (algebraMap O L c) ∧
      -- (b) its valuation is at most the bounds `b₀`, `b e` plus the loss
      addVal O c ≤ b₀ + (∑ e : Fin t, b e +
        t * (∑ v : W, addVal O (eval 1 (o v)) + 2 * #s * addVal O C) +
        (Fintype.card J + 1) * addVal O C) := by
  classical
  -- Over `O[X j][G]`: a matrix `B₀` of tied rows whose determinant on the summand `ρ π` has bounded
  -- valuation at `X j = 0`, and matrices of tied rows giving a multiple of `∏ X j` on the
  -- characters, up to monomials that are not read, are glued into one element.
  -- Elements `q e` that are `C` on the character `ξ e` and `0` on the other characters.
  have exists_q (e : Fin t) : ∃ q : (MvPolynomial J O)[G],
      ∀ e' : Fin t, polyChar J (ξ e') q = if e' = e then .C C else 0 := by
    refine exists_apply_eq_ite_of_prod_dvd (fun e' ↦ polyChar J (ξ e')) (.single a 1) ?_
    simpa [polyChar_single] using map_dvd (MvPolynomial.C (σ := J)) (hC_dvd e)
  choose q hq using exists_q
  -- Generators: the `δ v`, a finite `s₀` whose `u · g - 1` span all the others, and `s`.
  obtain ⟨s₀, z, hz⟩ : ∃ (s₀ : Finset G) (z : G → W ⊕ s₀ ⊕ s → O),
      AreCoordinates u (ribetGenerators δ s₀ s) z := exists_areCoordinates_ribetGenerators u δ s
  -- With `c₁ = 1 / (y π - 1)`, the element `c₁ (γ π - 1)` of `tiedNormalizer` is `1` on `ρ π`.
  obtain ⟨c₁, hc₁⟩ : ∃ c : O, c * (y π - 1) = 1 := (hy_unit π).exists_left_inv
  -- The block: tied rows `B₀` whose determinant on `ρ π`, at `X j = 0`, has valuation at most `b₀`.
  obtain ⟨B₀, hB₀, hB₀_val⟩ : ∃ B₀ : Matrix (W ⊕ s₀ ⊕ s) (W ⊕ s₀ ⊕ s) (MvPolynomial J O)[G],
      (∀ i, B₀ i ∈ tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormalizer J (γ π) a c₁)) ∧
      addVal O (Matrix.comp _ _ r r O (B₀.map (polyActionAtZero J (ρ π)))).det ≤ b₀ :=
    exists_tiedRows_addVal_det_le u (ρ π) hρ_span (hργ π) hc₁ a hz hb₀
  -- The characters: matrices `R.tiedMatrix i` of tied rows for all characters.
  obtain ⟨R⟩ : Nonempty (CharacterRows u ξ δ o s₀ s (γ π) a c₁ C p τ φ ε ty b) :=
    nonempty_characterRows u hξδ hδ_poly hz (hξγ π) c₁ hp hε hq ty (fun e Z hZ ↦ (hb e Z hZ).1)
      fun e Z hZ ↦ (hb e Z hZ).2
  -- The gluing, with the weights `∏ R.coeff e (i e)`. At `x ∈ 𝓧` the value is
  -- `CharacterRows.scaledFactor o C s t (D x) * ∏ R.detSum e`.
  let D (x : 𝓧) : MvPolynomial J O :=
    (Matrix.comp _ _ r r (MvPolynomial J O) (B₀.map (polyAction J (ρ x)))).det
  obtain ⟨f, hf_mem, hf_val⟩ : ∃ f : S,
      (∀ ω : G →₀ O, f.val * (fun x : Y ↦ MvPolynomial.C
        (algebraMap O L (linearCombination O (fun g ↦ u x g - 1) ω).det)) ∈ 𝒥) ∧
      ∀ x : 𝓧, f.1 x = algebraMap (MvPolynomial J O) (MvPolynomial J L) (∑ i : ∀ e, Fin (R.count e),
        (∏ e, R.coeff e (i e)) * (.C C * D x * ∏ e,
          ((R.tiedMatrix i).map (polyChar J (ξ e))).det)) :=
    exists_traceIdeal_multiplier_eq_sum_det u 𝒥 blockEquiv ρ hξ₀ hu_block h𝒥 hz
      hργ hy_unit hξγ (γ' := γ π) (a := a) (c₁ := c₁) (μ₀ := .C C) (hq 0) B₀ hB₀
      (fun i : ∀ e, Fin (R.count e) ↦ ∏ e, R.coeff e (i e)) R.tiedMatrix R.tied
  have hf_coeff (x : 𝓧) (i : J →₀ ℕ) (hi : i ≤ ∑ j : J, .single j 1) :
      (f.val x).coeff i = algebraMap O L (if ∑ j, .single j 1 = i then
        constantCoeff (CharacterRows.scaledFactor o C s t (D x) * ∏ e, R.multiplier e) else 0) := by
    rw [hf_val x]
    exact R.coeff_map_sum_prod_coeff_mul_det_tiedMatrix (L := L) (D x) hi
  have h_alg (c : O) : algebraMap O (MvPolynomial J L) c = MvPolynomial.C (algebraMap O L c) := by
    rw [IsScalarTower.algebraMap_apply O L (MvPolynomial J L), MvPolynomial.algebraMap_eq]
  have h_det_mem (ω : G →₀ O) : (fun x : Y ↦ MvPolynomial.C
      (algebraMap O L (linearCombination O (fun g : G ↦ u x g - 1) ω).det)) ∈ S := by
    simp only [← h_alg]
    exact TauCeti.algebraMap_det_linearCombination_sub_one_mem u (fun g k ↦ by
      simp only [h_alg]
      exact h𝒥.charpoly_coeff_mem g k) ω
  refine ⟨constantCoeff (CharacterRows.scaledFactor o C s t (D π) * ∏ e, R.multiplier e),
    ⟨h_det_mem, fun ω x ↦ ?_, f, hf_mem, fun x i hi ↦ ?_, ?_⟩, ?_⟩
  · simp only [det_linearCombination_sub_one_eq_zero u blockEquiv hξ₀ (hu_block x), map_zero]
  · rw [hf_coeff x i hi.le, ite_eq_right hi.ne', map_zero]
  · rw [hf_coeff π _ le_rfl, ite_eq_left rfl]
  · -- Add up the valuations.
    have hD_eq : constantCoeff (D π) =
        (Matrix.comp _ _ r r O (B₀.map (polyActionAtZero J (ρ π)))).det := by
      simp [D, polyActionAtZero, det_apply']
    have hD : addVal O (constantCoeff (D π)) ≤ b₀ := by rwa [hD_eq]
    have hc₀ : addVal O (CharacterRows.baseScalar o C s) =
        ∑ v, addVal O (eval 1 (o v)) + #s * addVal O C := by
      simp [CharacterRows.baseScalar, addVal_prod]
    calc addVal O (constantCoeff (CharacterRows.scaledFactor o C s t (D π) * ∏ e, R.multiplier e))
        = addVal O (constantCoeff (D π)) +
            (addVal O C + t * addVal O (CharacterRows.baseScalar o C s)) +
            addVal O (constantCoeff (∏ e, R.multiplier e)) := by
          simp only [CharacterRows.scaledFactor, map_mul, MvPolynomial.constantCoeff_C,
            addVal_mul, addVal_pow, nsmul_eq_mul]
      _ ≤ b₀ + (addVal O C + t * addVal O (CharacterRows.baseScalar o C s)) +
            (∑ e, b e + (Fintype.card J + t * #s) * addVal O C) :=
          add_le_add (add_le_add hD le_rfl) R.addVal_constantCoeff_prod_le
      _ = b₀ + (∑ e, b e + t * (∑ v, addVal O (eval 1 (o v)) + 2 * #s * addVal O C) +
            (Fintype.card J + 1) * addVal O C) := by
          rw [hc₀]
          ring

end Lemma

end New.Selmer

end RibetFirstOrder
