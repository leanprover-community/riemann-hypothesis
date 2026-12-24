module

import TauCeti.MeasureTheory.Measure.HermitianPlace.SphereFibres
public import Lib.DiscreteSeries.Bruhat.ComplexPlace

/-!
# The spheres of ℂ^κ as fibres of the standard form

* `New.Floors.exists_isDisintegration_le_sphereDensity`: in rank at least two, the volume of ℂ^κ
  disintegrates along y ↦ y* y into a measurable family of measures on the spheres, whose mass on a
  box is bounded.

Notions from other files:
* `New.Floors.Place.IsDisintegration`: a family of measures, indexed by the skew scalars, whose
  integrals of compactly supported continuous functions are finite and continuous in the index and
  which integrates over the index to a given measure, the index recording the value of a form.

## Relation to the literature
Elementary: polar coordinates.
-/

@[expose] public section

namespace New.Floors

open MeasureTheory Measure ProbabilityTheory Matrix Real Fintype Set RealPlace

variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable (hκ : 1 < card κ)
include hκ

/-- Let κ have k ≥ 2 elements. Over the complex place the volume of ℂ^κ disintegrates along the
standard form y ↦ y* y into an s-finite kernel l from the skew (purely imaginary) numbers β to ℂ^κ:
the integral of f (y* y, y) over the volume is the iterated integral of f (-2 i β, y) against l β
and then β, and for continuous compactly supported g ≥ 0 the integral of g against l β is finite
and continuous in β. Moreover the mass that l β gives to the vectors with entries of modulus at
most R is at most `sphereDensity k (k R²)`, where `sphereDensity k r` = 2 π^k r^(k-1) / (k-1)!. -/
theorem exists_isDisintegration_le_sphereDensity :
    ∃ l : Kernel (skewAdjoint ℂ) (κ → ℂ), IsSFiniteKernel l ∧
      complexPlace.IsDisintegration volume (1 : Matrix κ κ ℂ) l ∧
      ∀ (β : skewAdjoint ℂ) (R : ℝ), l β {y : κ → ℂ | ∀ i : κ, ‖y i‖ ≤ R} ≤
        ENNReal.ofReal (sphereDensity (card κ) (card κ * R ^ 2)) := by
  -- Tau Ceti puts on the sphere of squared radius `2 * β.val.im` the invariant measure given by
  -- polar coordinates.
  obtain ⟨l, h_sfinite, hl, h_box⟩ :=
    TauCeti.HermitianPlace.exists_isDisintegration_complex_one hκ
  refine ⟨l, h_sfinite, ⟨fun {f} hf hf_supp ↦ ?_, fun f hf ↦ ?_⟩, fun β R ↦ ?_⟩
  · exact ⟨hl.continuous_lintegral ⟨⟨f, hf⟩, hf_supp⟩,
      hl.lintegral_lt_top ⟨⟨f, hf⟩, hf_supp⟩⟩
  · -- both places carry the image of Lebesgue measure under `r ↦ r * I`
    have h_axis :
        (fun r : ℝ ↦ (⟨r * Complex.I, by simp [skewAdjoint.mem_iff]⟩ : skewAdjoint ℂ)) =
          TauCeti.HermitianPlace.imaginaryAxisEquiv := by
      ext r
      simp
    simpa [complexPlace_skewMeasure, h_axis] using hl.lintegral_eq f hf
  · simpa [sphereDensity, div_mul_eq_mul_div] using h_box β R

end New.Floors
