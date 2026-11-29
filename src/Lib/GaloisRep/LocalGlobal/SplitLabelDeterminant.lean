module

public import Lib.GaloisRep.LocalGlobal.IwahoriCompatibility
public import Lib.LocalGL.Iwahori.ParahoricStructure
public import Lib.GaloisRep.Main.AttachedDeterminant

@[expose] public section

namespace New
open NumberField Matrix Finset Fintype Filter Representation GaloisRep Polynomial
open Patching
open scoped Classical
set_option maxHeartbeats 1500000
noncomputable section

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type} [Nonempty n] [Field E] [CMType E]
  [EmbeddedNumberField E] [Fintype n] [DecidableEq n] [WeilData E]
  {κ : Weight E} {P : FinPlace E → ℂ[X]} {r : GalRep ℓ E n} {w : FinPlace E}
  {A : ValuationSubring Ω} {hw : w.IsSplit}
  {z : (stdSpace E n).forms κ}

omit [CMType E] [WeilData E] in
/-- Abstract scalar on a local representation, without unfolding the global form. -/
private theorem iwahori_scalar_core {N : ℕ}
    {ρ : Rep ℂ (GL (Fin N) (LocField w))} [IsSmoothRep ρ.ρ]
    {y : ρ} {ξ : Fin N → (LocField w)ˣ →* ℂˣ}
    (h_eig : IsIwahoriEigen ρ (torusChar ξ) y)
    (x : (LocField w)ˣ) (hx : Valued.v x.val = 1) :
    ρ (GeneralLinearGroup.scalar (Fin N) x) y = (∏ i : Fin N, (ξ i x : ℂ)) • y := by
  let g := GeneralLinearGroup.scalar (Fin N) x
  have hdiag : diagGL (fun _ : Fin N ↦ x) = g := by
    ext i j
    by_cases h : i = j <;> simp [g, diagGL, GeneralLinearGroup.scalar, h]
  have hcomm (k : GL (Fin N) (LocField w)) : Commute k g := by
    change k * g = g * k
    apply Units.ext
    ext i j : 1
    simp [g, GeneralLinearGroup.scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  have hmem : ρ g y ∈ levelSpace ρ.ρ proIwahori := by
    exact map_mem_levelSpace_of_commute h_eig.mem_levelSpace (fun k ↦ (hcomm k.val).map ρ.ρ)
  have hmean := h_eig.compactMean_eq_smul (fun _ : Fin N ↦ x) monotone_const
  rw [hdiag, compactMean_eq_self _ hmem] at hmean
  have hprod : (torusChar ξ (fun _ ↦ x) : ℂ) = ∏ i : Fin N, (ξ i x : ℂ) := by
    simp [torusChar, normAbsChar, Pi.monoidHomMulEquiv, hx, Units.coe_prod]
  rw [hprod] at hmean
  exact hmean

omit [Nonempty n] [WeilData E] in
theorem iwahori_scalar_unit_action {ξ : Fin (card n) → (LocField w)ˣ →* ℂˣ}
    (h_eig : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) z)
    (x : (LocField w)ˣ) (hx : Valued.v x.val = 1) :
    rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ) (ofSplitPlace hw (.scalar n x)) z.val =
      (∏ i : Fin (card n), (ξ i x : ℂ)) • z.val := by
  have hh := congrArg Subtype.val (iwahori_scalar_core h_eig x hx)
  have hg : (reindexGL (Fintype.equivFin n)).symm
      (GeneralLinearGroup.scalar (Fin (card n)) x) = GeneralLinearGroup.scalar n x := by
    apply (reindexGL (Fintype.equivFin n)).injective
    rw [MulEquiv.apply_symm_apply]
    apply Units.ext
    ext i j : 1
    by_cases h : i = j <;> simp [reindexGL, GeneralLinearGroup.scalar, h]
  change rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)
      (ofSplitPlace hw ((reindexGL (Fintype.equivFin n)).symm
        (GeneralLinearGroup.scalar (Fin (card n)) x))) z.val =
      (∏ i : Fin (card n), (ξ i x : ℂ)) • z.val at hh
  rwa [hg] at hh

omit [Nonempty n] [WeilData E] in
theorem GaloisRep.Attached.det_eq_of_iwahori_unit_artin {ξ : Fin (card n) → (LocField w)ˣ →* ℂˣ}
    (hr : Attached P r) (he : IsEigenform z.val P)
    (h_eig : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) z)
    (hA : IsPlaceOver A w) (hℓ : (ℓ : 𝓞 E) ∉ w.asIdeal)
    (x : (LocField w)ˣ) (hx : Valued.v x.val = 1)
    (g : decompGroup Gal(Ω/E) A) (hg : localArtin Gal(Ω/E) A w x = ⟦g⟧) :
    (r g.val).val.det = ∏ i : Fin (card n), ιℓ (ξ i x : ℂ) := by
  obtain ⟨θ, h_unit, h_det⟩ := hr.exists_det_eq_avatar_allRanks z.prop he
  rw [h_det, θ.avatar_localArtin hA (.inl hℓ) hg]
  change ιℓ (θ.val.1 (locIdele w x) : ℂ) = _
  rw [h_unit w hw x hx (iwahori_scalar_unit_action h_eig x hx), map_prod]

end
end New
