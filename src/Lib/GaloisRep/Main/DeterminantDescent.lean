module

public import Lib.GaloisRep.Main.OddRank
public import Lib.GaloisRep.Main.AttachedRepresentations

@[expose] public section

namespace New

open NumberField Subgroup GaloisRep QZChar Matrix Filter

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E n M M' : Type} [Field E] [CMType E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  {χ : QZChar Gal(Ω/E)} {f : Gf E n → M → ℂ} {f' : Gf (stepField χ) n → M' → ℂ}
  {S : Set (FinPlace E)} {P : FinPlace E → Polynomial ℂ}
  {P' : FinPlace (stepField χ) → Polynomial ℂ} {r' : GalRep ℓ (stepField χ) n}

/-- The determinant needed for a primitive spectral hit survives the actual
Shintani base-change step without strengthening DescendsAt or adding a
trace comparison import. The representations attached to the common
Frobenius polynomials have the same constant coefficient on stepKer. -/
theorem IsWeakBaseChange.det_eq_of_attached_stepKer
    (hs : IsWeakBaseChange (ideleChar χ) S f f')
    (hr' : Attached P' r') (he' : IsEigenform f' P') (he : IsEigenform f P)
    {r : GalRep ℓ E n} (hr : Attached P r) (s : stepKer χ) :
    (r' (stepKerInclusion χ s)).val.det = (r s).val.det := by
  have h_att : Attached P (r'.comp (stepKerInclusion χ)) (stepKer χ).subtype :=
    hs.attached_comp_stepKerInclusion hr' he' he
  have h_coeff : (r' (stepKerInclusion χ s)).val.charpoly.coeff 0 = (r s).val.charpoly.coeff 0 :=
    tendsto_nhds_unique (h_att.tendsto_charpoly_coeff s 0) (hr.tendsto_charpoly_coeff s.val 0)
  rw [det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff, h_coeff]

end New
