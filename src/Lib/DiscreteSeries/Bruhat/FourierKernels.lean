module

import TauCeti.MeasureTheory.Measure.HermitianPlace.FourierKernel
public import Lib.DiscreteSeries.Bruhat.QuadricBlocks
import Lib.DiscreteSeries.Bruhat.FloorMeasures

/-!
# Fourier kernels between solved measures

The measure theory, valid at any place, that bounds the kernel ψ(ξ ⟨v, y⟩), tested on measurable
integrable functions that vanish off a given set. The square norm of a function is the square of its
L² norm. A measure that is solved in a block has three kinds of coordinates: those of the block,
whose measures give bounded mass to a box; inner coordinates, in which Plancherel's inequality is
applied; and the remaining outer coordinates, which are estimated by the volume of a box.

* `New.Floors.Place.FourierSqNormLe`: the kernel ψ(ξ ⟨v, y⟩) multiplies square norms by at most a
  given constant. The bound passes to images of the measures.
* `New.Floors.Place.IsSolvedIn.setLIntegral_le`: a bound for the integral, over a box, of a function
  of the inner coordinates by its integral in those coordinates alone.
* `New.Floors.Place.IsSolvedIn.fourierSqNormLe`: the bound for the kernel between two measures that
  are solved in two disjoint blocks.

Notions from other files:
* `New.Floors.Place`: a place A, with its character ψ, its modulus |·| = `modulus` and the constant
  c = `kernelBound` of Plancherel's inequality.
* `New.Floors.Place.IsSolvedIn`: a measure on A^κ is the volume in the coordinates off a block times
  a family of measures in the coordinates of the block, each of mass at most M on a box.
* `New.Floors.coordinateBox`: the box of a set R, that is, the vectors with all coordinates in R.

## Relation to the literature
Standard consequences of Fubini's theorem and the inequalities of Cauchy–Schwarz and Plancherel.
-/

@[expose] public section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Fintype Set

namespace Place

private lemma pi_eq_coordinateBox {A : Type} (κ : Type) (R : Set A) :
    (univ.pi fun _ : κ ↦ R) = coordinateBox κ R := by
  ext
  simp [coordinateBox]

private lemma IsSolvedIn.toTau {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A]
    [MeasureSpace A] [Place A] {κ B : Type} {blk : B → κ} {ρ : Measure (κ → A)}
    {R : Set A} {M : ℝ≥0∞} (h : IsSolvedIn blk ρ R M) : TauCeti.IsSolvedIn blk ρ R M := by
  rw [TauCeti.isSolvedIn_iff]
  obtain ⟨η, _, e, ζ, he, hs, hp, hb⟩ := h
  refine ⟨η, _, e, ζ, he, hs, hp, fun w ↦ ?_⟩
  simpa only [pi_eq_coordinateBox] using hb w

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {κ n : Type} [Fintype κ] [Fintype n] {J : Matrix κ κ A} {ξ : A} {ρ' ρ : Measure (κ → A)}
  {S' S : Set (κ → A)} {C : ℝ≥0∞}

/-- The kernel ψ(ξ ⟨v, y⟩), with ψ the character of the place and ⟨v, y⟩ = v* J y, multiplies
square norms by at most C from the functions on (S, ρ) to the functions on (S', ρ'). It is tested on
the measurable integrable functions φ that vanish off S. -/
def FourierSqNormLe (J : Matrix κ κ A) (ξ : A) (ρ' ρ : Measure (κ → A)) (S' S : Set (κ → A))
    (C : ℝ≥0∞) : Prop :=
  ∀ φ : (κ → A) → ℂ, Measurable φ → Integrable φ ρ → (∀ y : κ → A, φ y ≠ 0 → y ∈ S) →
    ∫⁻ v : κ → A in S', ‖∫ y : κ → A, ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ y ∂ρ‖ₑ ^ 2 ∂ρ' ≤
      C * ∫⁻ y : κ → A, ‖φ y‖ₑ ^ 2 ∂ρ

/-- The constant may be enlarged. -/
lemma FourierSqNormLe.mono {C' : ℝ≥0∞} (h : FourierSqNormLe J ξ ρ' ρ S' S C) (hC : C ≤ C') :
    FourierSqNormLe J ξ ρ' ρ S' S C' := by
  intro φ hφ_meas hφ_int hφ_supp
  grw [h φ hφ_meas hφ_int hφ_supp, hC]

/-- A bound for the kernel (`FourierSqNormLe`) passes to the images of the two measures under maps
f', f with ξ₁ ⟨f' v, f y⟩ = ξ ⟨v, y⟩ for all v, y; the two products are formed with J₁ and J. It
holds on all sets U', U, with U' measurable, whose preimages lie in S', S. -/
lemma FourierSqNormLe.map {J₁ : Matrix n n A} {ξ₁ : A} {f' f : (κ → A) → n → A}
    {U' U : Set (n → A)} (h : FourierSqNormLe J ξ ρ' ρ S' S C) (hf' : Measurable f')
    (hf : Measurable f)
    (h_phase : ∀ v y : κ → A, ξ₁ * star (f' v) ⬝ᵥ J₁ *ᵥ f y = ξ * star v ⬝ᵥ J *ᵥ y)
    (hU' : MeasurableSet U') (h_sub' : ∀ v : κ → A, f' v ∈ U' → v ∈ S')
    (h_sub : ∀ y : κ → A, f y ∈ U → y ∈ S) :
    FourierSqNormLe J₁ ξ₁ (ρ'.map f') (ρ.map f) U' U C := by
  intro φ hφ_meas hφ_int hφ_supp
  have h_transform (v : κ → A) :
      ∫ y : n → A, ψ (ξ₁ * star (f' v) ⬝ᵥ J₁ *ᵥ y) * φ y ∂ρ.map f =
        ∫ y : κ → A, ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ (f y) ∂ρ := by
    rw [integral_map hf.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    simp only [h_phase]
  calc ∫⁻ v : n → A in U', ‖∫ y : n → A, ψ (ξ₁ * star v ⬝ᵥ J₁ *ᵥ y) * φ y ∂ρ.map f‖ₑ ^ 2
        ∂ρ'.map f'
      ≤ ∫⁻ v : κ → A in S', ‖∫ y : κ → A, ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ (f y) ∂ρ‖ₑ ^ 2 ∂ρ' := by
        grw [restrict_map hf' hU', lintegral_map_le _ hf'.aemeasurable]
        simp only [h_transform]
        exact lintegral_mono_set h_sub'
    _ ≤ C * ∫⁻ y : κ → A, ‖φ (f y)‖ₑ ^ 2 ∂ρ :=
        h (φ ∘ f) (hφ_meas.comp hf) (hφ_int.comp_measurable hf)
          fun y hy ↦ h_sub y (hφ_supp (f y) hy)
    _ = C * ∫⁻ y : n → A, ‖φ y‖ₑ ^ 2 ∂ρ.map f := by rw [lintegral_map (by fun_prop) hf]

variable {ι B B' : Type} [Fintype ι] [Fintype B'] {blk : B → κ} {blk' : B' → κ}
  {inner : ι → κ} {R R' : Set A} {M M' : ℝ≥0∞}

variable [Fintype B]

/-- Let ρ be solved in a block with fibres of mass at most M on the box of R, that is, let it be the
volume in the coordinates off the block times such measures in the block. For a function G of inner
coordinates off the block, the integral over the box of R is at most the volume of the box in the
outer coordinates, times M, times the integral of G over the box in A^ι. -/
theorem IsSolvedIn.setLIntegral_le (h : IsSolvedIn blk ρ R M) (hR : MeasurableSet R)
    (h_inj : Function.Injective (inner ⊕ᵥ blk)) {G : (ι → A) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x : κ → A in coordinateBox κ R, G (x ∘ inner) ∂ρ ≤
      volume R ^ (card κ - card ι - card B) * M * ∫⁻ w : ι → A in coordinateBox ι R, G w := by
  simpa only [pi_eq_coordinateBox] using h.toTau.setLIntegral_le hR h_inj hG

/-- Let ρ be solved in the block `blk`, meaning it is the volume in the other coordinates times an
s-finite kernel of block measures, each of mass at most M on the box of R (vectors with all
coordinates in R). Let ρ' be solved likewise in `blk'` with M' and a measurable R', and let the
inner coordinates and both blocks be pairwise disjoint. If the rows of J at the inner indices and at
`blk'` are those of the identity, then for a unit ξ the kernel ψ(ξ v* J y), with ψ the character of
the place, multiplies square norms from the box of R with ρ to the box of R' with ρ' by at most
(c / |ξ|) per inner coordinate (c = `kernelBound`, |·| = `modulus`), times M, M' and the volume of R
(resp. R') raised to the number of coordinates outside the inner ones and `blk` (resp. `blk'`). -/
theorem IsSolvedIn.fourierSqNormLe [DecidableEq κ] (h' : IsSolvedIn blk' ρ' R' M')
    (h : IsSolvedIn blk ρ R M) (hR' : MeasurableSet R')
    (h_inj : Function.Injective (inner ⊕ᵥ (blk' ⊕ᵥ blk))) {J : Matrix κ κ A}
    (h_orth : ∀ (i : ι ⊕ B') (k : κ),
      J ((inner ⊕ᵥ blk') i) k = (1 : Matrix κ κ A) ((inner ⊕ᵥ blk') i) k) (ξ : Aˣ) :
    FourierSqNormLe J ξ ρ' ρ (coordinateBox κ R') (coordinateBox κ R)
      (volume R' ^ (card κ - card ι - card B') * M' * (volume R ^ (card κ - card ι - card B) * M) *
        (P.kernelBound / P.modulus ξ) ^ card ι) := by
  rw [P.modulus_eq ξ]
  intro φ hφ hi hs
  have hbound := TauCeti.IsSolvedIn.fourierSqNormLe P.hermitianPlace h.toTau h'.toTau hR'
    h_inj (J := J) (fun i ↦ funext (h_orth i)) ξ
  rw [pi_eq_coordinateBox, pi_eq_coordinateBox, P.hermitianPlace.fourierSqNormLe_iff] at hbound
  exact hbound φ hφ hi fun y hy ↦ not_ne_iff.mp fun hn ↦ hy (hs y hn)

end Place

end New.Floors
