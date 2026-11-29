module

public import Lib.GaloisRep.Main.AttachedRepresentations
public import Lib.Weil.Unramified.SplitHecke
public import Lib.Weil.Unramified.HeckeGL
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import Lib.Weil.DualPair.FiniteAction
public import Lib.GLn.SchurModule.SchurNorm
import all Lib.Adelic.Unitary.Defs
public import Lib.GLn.SchurModule.SchurMatrix
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Lib.ClassField.Avatar.HeckeBaseChange

@[expose] public section

namespace New
open NumberField Matrix Finset Fintype Representation Filter

variable {E : Type} {n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- The scalar central action at a split place, at arbitrary rank.
The readable rank-one analogue is scalarFin_divStar_locIdele. -/
theorem scalarFin_divStar_locIdele_allRanks
    {w : FinPlace E} (hw : w.IsSplit) (x : (LocField w)ˣ) :
    scalarFin n (divStar (locIdele w x)) = ofSplitPlace hw (.scalar n x) := by
  refine Subtype.ext (Units.ext ?_)
  change Matrix.diagonal (fun _ ↦ (locIdele w x).val * star (locIdele w x)⁻¹.val) = _
  simp [ofSplitPlace, ← map_inv, singleGL, locIdele, ← diagonal_one, star_eq_conjTranspose]

theorem continuous_scalarFin_divStar_allRanks :
    Continuous fun x : (𝔸f E)ˣ ↦ scalarFin n (divStar x) :=
  (Matrix.unitaryGroupOf.isClosedEmbedding_val isUnit_one).continuous_iff.2 <|
    .matrix_diagonal (continuous_pi fun _ ↦ continuous_subtypeVal.comp divStar.continuous)

/-- On the spherical Hecke eigenvector the local uniformizer scalar acts by
the terminal Hecke eigenvalue. The formal-degree/q correction for the
constant polynomial coefficient can be inserted independently. -/
theorem HasHeckePolyAt.rightRegular_ofSplitPlace_scalar_allRanks
    {M : Type} {f : Gf E n → M → ℂ}
    {w : FinPlace E} {hw : w.IsSplit} {Q : Polynomial ℂ} (hQ : HasHeckePolyAt f w hw Q)
    {ϖ : (LocField w)ˣ} (hϖ : Valued.v ϖ.val = WithZero.exp (-1)) :
    ∃ t : ℕ → ℂ, Q = heckePoly w.q (card n) t ∧
      rightRegular ℂ (Gf E n) (M → ℂ) (ofSplitPlace hw (.scalar n ϖ)) f =
        t (card n) • f := by
  obtain ⟨h_sph, t, rfl, ht⟩ := hQ
  set π := rightRegular ℂ (Gf E n) (M → ℂ)
  have h_bar : f ∈ sphericalAt π (star w) := by rwa [sphericalAt, maxCompactAt, Gf.supportedOn_star]
  refine ⟨t, rfl, ?_⟩
  calc
    π (ofSplitPlace hw (.scalar n ϖ)) f =
        π (ofSplitPlace hw (.scalar n ϖ)) (heckeSplit π hw.star 0 f) :=
      congrArg _ (heckeGL_zero ((mem_sphericalAt_iff hw.star).1 h_bar)).symm
    _ = heckeSplit π hw (card n) f := heckeSplit_dual hw 0 _ h_sph hϖ (by simp)
    _ = _ := ht (card n)

end New


namespace New
open Matrix Finset Fintype

variable {n Φ : Type} [Fintype n] [DecidableEq n] [Fintype Φ] [DecidableEq Φ]

/-- Separate scalar determinant and scalar Schur weight before the
principal idele character is normalized. -/
theorem weylRep_scalar_weight (κ : Φ → ℕ → ℕ) (e : Φ → ℤ) (t : Φ → ℂˣ) :
    weylRep κ e (fun v ↦ GeneralLinearGroup.scalar n (t v)) =
      ((∏ v : Φ, (t v).val ^ ((Fintype.card n : ℤ) * e v +
          (∑ i ∈ Finset.range (Fintype.card n), i * κ v i : ℕ))) : ℂ) •
        (1 : Matrix (WeylIndexFamily (fun _ : Φ ↦ n) κ)
          (WeylIndexFamily (fun _ : Φ ↦ n) κ) ℂ) := by
  have hfit : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n) κ := by
    intro τ
    simp
  have hg (τ : Φ) : (↑(GeneralLinearGroup.scalar n (t τ)) : Matrix n n ℂ) =
      (t τ : ℂ) • 1 := by
    ext a b
    by_cases h : a = b <;> simp [GeneralLinearGroup.scalar, h]
  simp only [weylRep, MonoidHom.coe_mk, OneHom.coe_mk, GeneralLinearGroup.det_scalar, hg]
  rw [schur_smul hfit]
  change _ • _ • schur κ (1 : ∀ _ : Φ, Matrix n n ℂ) = _
  simp only [Units.smul_def, Units.coe_prod, smul_smul, ← Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    rw [zpow_add₀ (t v).ne_zero]
    simp [rankAt, ← zpow_natCast, _root_.zpow_mul, ← Units.val_zpow_eq_zpow_val]
  · exact schur_one (1 : ∀ _ : Φ, Matrix n n ℂ) (fun _ ↦ rfl)

end New


namespace New
open NumberField Matrix Finset Fintype
open scoped Classical

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- Principal-idele scalar transformation for the actual arbitrary-rank
definite algebraic forms (the readable attached determinant handled only rank one). -/
theorem apply_mul_scalarFin_divStar_principalIdele_allRanks
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {f : Gf E n → WeylIndex n κ → ℂ}
    (hf : f ∈ (stdSpace E n).forms (κ, e)) (x : Eˣ) :
    (fun g : Gf E n ↦ f (g * scalarFin n (divStar (principalIdele x)))) =
      (∏ v : InfinitePlace E,
        (star (Φ v x.val) / Φ v x.val) ^
          ((card n : ℤ) * e v + (∑ i ∈ range (card n), i * κ v i : ℕ))) • f := by
  let γ : U (stdSpace E n).J :=
    U.of (by simp) ((x.val / star x.val) • 1) (by simp [smul_smul, field])
  funext g
  have h_comm : g * scalarFin n (divStar (principalIdele x)) = stdEmbFin γ * g := by
    refine Subtype.ext (Units.ext ?_)
    ext
    simp [γ, Space.embFin, Space.ratEmbed, Space.toRatCoords, G.toUnitary, U.conj, U.map,
      scalarFin, coe_divStar, Matrix.map_smul', mul_comm, div_eq_mul_inv]
  rw [h_comm, hf.2 γ g, stdSpace_weightRep_apply]
  let t (v : InfinitePlace E) : ℂˣ :=
    Units.map (Φ v).toMonoidHom (star x / x)
  have ht (v : InfinitePlace E) : (t v : ℂ) = star (Φ v x.val) / Φ v x.val := by
    simp [t, div_eq_mul_inv]
  have hγ (v : InfinitePlace E) :
      GeneralLinearGroup.map ((Φ v).comp (starRingEnd E)) γ =
        GeneralLinearGroup.scalar n (t v) := by
    ext a b
    by_cases h : a = b <;> simp [γ, t, GeneralLinearGroup.scalar, h,
      div_eq_mul_inv, _root_.mul_comm, starRingEnd_apply (R := E)]
  rw [show (fun v : InfinitePlace E ↦ GeneralLinearGroup.map ((Φ v).comp (starRingEnd E)) γ) =
      (fun v : InfinitePlace E ↦ GeneralLinearGroup.scalar n (t v)) from funext hγ,
    weylRep_scalar_weight]
  simp only [ht, smul_mulVec, one_mulVec, Pi.smul_apply]

end New


namespace New
open NumberField Matrix Finset Fintype Filter Representation GaloisRep
open scoped Classical
noncomputable section

private theorem phase_square (z : ℂ) (hz : z ≠ 0) :
    (z / (‖z‖ : ℂ)) ^ (2 : ℕ) = z / star z := by
  have h : z * star z = (‖z‖ : ℂ)^2 := by
    simpa only [pow_two, starRingEnd_apply] using Complex.mul_conj' z
  rw [div_pow, ← h, pow_two]
  field_simp [hz, star_ne_zero.mpr hz]

private theorem sqrt_q_power (q d : ℕ) :
    (Real.sqrt q : ℂ) ^ ((-2 * (d : ℤ)) * (-1)) = (q : ℂ) ^ d := by
  rw [show (-2 * (d : ℤ)) * (-1) = ((2*d : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, pow_mul]
  have hh : (Real.sqrt (q : ℝ) : ℂ)^2 = (q : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (by positivity : 0 ≤ (q : ℝ)))
  rw [hh]

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [EmbeddedNumberField E] {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
  {f : Gf E n → WeylIndex n κ → ℂ} {P : FinPlace E → Polynomial ℂ}
  {r : GalRep ℓ E n}

private def scalarWeight (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
    (v : InfinitePlace E) : ℤ :=
  (card n : ℤ)*e v + (∑ i ∈ range (card n), i * κ v i : ℕ)

theorem GaloisRep.Attached.exists_det_eq_avatar_allRanks (hr : Attached P r)
    (hf : f ∈ (stdSpace E n).forms (κ,e)) (he : IsEigenform f P) :
    ∃ θ : AlgHeckeChar E,
      (∀ (w : FinPlace E) (hw : w.IsSplit) (x : (LocField w)ˣ),
        Valued.v x.val = 1 → ∀ {c : ℂ},
        rightRegular ℂ (Gf E n) (WeylIndex n κ → ℂ)
          (ofSplitPlace hw (.scalar n x)) f = c • f →
          (θ.val.1 (locIdele w x) : ℂ) = c) ∧
      ∀ s : Gal(Ω/E), (r s).val.det = θ.avatar s := by
  let π := rightRegular ℂ (Gf E n) (WeylIndex n κ → ℂ)
  let z : (𝔸f E)ˣ →* Gf E n := (scalarFin n).comp divStar.toMonoidHom
  obtain ⟨χ, hχ⟩ := exists_character_of_eigenvalues (π.comp z) he.1
  have h_ker : (rightStabilizer f).comap z ≤ χ.ker := fun x hx ↦
    Units.ext (hχ x 1 ((funext hx).trans (one_smul ℂ f).symm))
  have h_open : IsOpen (χ.ker : Set (𝔸f E)ˣ) :=
    Subgroup.isOpen_mono h_ker (hf.1.preimage (continuous_scalarFin_divStar_allRanks (n := n)))
  let d : ℕ := (card n).choose 2
  let a : InfinitePlace E → ℤ := scalarWeight (n := n) κ e
  let m (σ : E →+* ℂ) := (if σ = Φ (.mk σ) then 1 else -1) * a (.mk σ) - (d : ℤ)
  have hmp (v : InfinitePlace E) : m (Φ v) = a v - (d : ℤ) := by simp [m]
  have hms (v : InfinitePlace E) : m (star (Φ v)) = -a v - (d : ℤ) := by
    simp [m]
  have hsum (v : InfinitePlace E) : m (Φ v) + m (star (Φ v)) = -2*(d : ℤ) := by
    rw [hmp, hms]; ring
  have htype : IsHeckeOfType χ (fun v : InfinitePlace E ↦ m (Φ v) - m (star (Φ v))) := by
    refine ⟨h_open, fun x ↦ ?_⟩
    have h_act := apply_mul_scalarFin_divStar_principalIdele_allRanks hf x
    have hval := hχ (principalIdele x) _ h_act
    rw [hval]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro v _
    change (star ((Φ v) (x : E)) / (Φ v) (x : E)) ^ (a v) *
      ((Φ v) (x : E) / (‖(Φ v) (x : E)‖ : ℂ)) ^ (m (Φ v) - m (star (Φ v))) = 1
    have hphase : ((Φ v) (x : E) / (‖(Φ v) (x : E)‖ : ℂ)) ^ (2 : ℤ) =
        (Φ v) (x : E) / star ((Φ v) (x : E)) := by
      change (_ : ℂ) ^ (2 : ℕ) = _
      exact phase_square _ ((map_ne_zero (Φ v)).2 x.ne_zero)
    rw [hmp, hms, show a v - (d : ℤ) - (-a v - (d : ℤ)) = 2*a v by ring,
      _root_.zpow_mul, hphase, ← mul_zpow]
    simp [mul_comm, x.ne_zero]
  let θ : AlgHeckeChar E := htype.toAlgebraic hsum
  have h_local (w : FinPlace E) (hw : w.IsSplit) (x : (LocField w)ˣ) {c : ℂ}
      (hc : π (ofSplitPlace hw (.scalar n x)) f = c • f) :
      (χ (locIdele w x) : ℂ) = c := by
    apply hχ
    change π (scalarFin n (divStar (locIdele w x))) f = _
    rwa [scalarFin_divStar_locIdele_allRanks]
  have h_unit (w : FinPlace E) (hw : w.IsSplit) (x : (LocField w)ˣ)
      (hx : Valued.v x.val = 1) {c : ℂ}
      (hc : π (ofSplitPlace hw (.scalar n x)) f = c • f) :
      (θ.val.1 (locIdele w x) : ℂ) = c := by
    change ((htype.toAlgebraic hsum).val.1 (locIdele w x) : ℂ) = c
    rw [IsHeckeOfType.toAlgebraic_locIdele, hx, WithZero.log_one, mul_zero, zpow_zero, mul_one]
    exact h_local w hw x hc
  have h_uniformizer (w : FinPlace E) (hw : w.IsSplit) (x : (LocField w)ˣ)
      (hx : Valued.v x.val = WithZero.exp (-1)) {Q : Polynomial ℂ}
      (hQ : HasHeckePolyAt f w hw Q) :
      (θ.val.1 (locIdele w x) : ℂ) = (-1 : ℂ) ^ card n * Q.coeff 0 := by
    obtain ⟨u, rfl, hu⟩ := hQ.rightRegular_ofSplitPlace_scalar_allRanks hx
    change ((htype.toAlgebraic hsum).val.1 (locIdele w x) : ℂ) = _
    rw [IsHeckeOfType.toAlgebraic_locIdele, hx, WithZero.log_exp, sqrt_q_power, h_local w hw x hu]
    simp only [coeff_heckePoly, d, Nat.sub_zero, Nat.zero_le, ite_true]
    push_cast
    have hs : (-1 : ℂ) ^ card n * (-1 : ℂ) ^ card n = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination -((w.q : ℂ) ^ (card n).choose 2 * u (card n)) * hs
  refine ⟨θ, h_unit, fun g ↦ ?_⟩
  have h_frob : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (θ.avatar y.frob).val = ιℓ ((-1 : ℂ) ^ card n * (P y.place).coeff 0) := by
    filter_upwards [eventually_mostFrobenii he.2 fun y h ↦ h y.prime_q, θ.eventually_avatar_frob]
      with y ⟨hw,hQ⟩ h_av
    have h_coeff : heckeCoeff θ.val.1 ∅ y.place = (-1 : ℂ) ^ card n * (P y.place).coeff 0 := by
      simpa [heckeCoeff] using h_uniformizer y.place hw _ (v_uniformizer y.place) hQ
    rw [h_av, h_coeff]
  rw [det_eq_sign_charpoly_coeff]
  have H := (hr.tendsto_charpoly_coeff g 0).const_mul ((-1 : PadicAlgCl ℓ) ^ card n)
  have Ha : Tendsto (fun y : FrobeniusDatum E ↦ (θ.avatar y.frob).val)
      (mostFrobeniiAt E g) (nhds (θ.avatar g).val) :=
    tendsto_mostFrobeniiAt (fun s ↦ (θ.avatar s).val)
  exact tendsto_nhds_unique H (Ha.congr' ((h_frob.filter_mono inf_le_left).mono
    fun y hy ↦ by simpa only [map_mul, map_pow, map_neg, map_one] using hy))

end
end New
