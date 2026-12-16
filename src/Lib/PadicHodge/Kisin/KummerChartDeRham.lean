module

import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.SubmoduleRelation
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel
import TauCeti.RingTheory.Perfectoid.Padic
import TauCeti.RingTheory.Polynomial.WeierstrassDifferent
public import Lib.General.NumberTheory.CoefficientRings
public import Lib.PadicHodge.Kisin.Bicommutant
public import Lib.PadicHodge.Kisin.KummerChartExistence
public import Lib.PadicHodge.TateSen
import Lib.PadicHodge.Crystalline.FixedRatios
import Lib.PadicHodge.Kisin.PeriodMatrixBasis

/-!
# Kummer charts: the different, the primes φ^a E of A_inf and their images in B_dR

Fix a Kummer chart `k` (`New.Lift.KummerChart`) with ring `S ⊆ A_inf` and distinguished element `E`.
The file studies the elements p_a = φ^a E and δ = zτ of A_inf and bounds the different of the chart.

## Main definitions and results

* `New.Lift.KummerChart.exists_derivative_dvd_p_pow`: a bound for the different.
* `New.Lift.phiInvToBdR`: the map `r ↦ φ^{-a} r` from `A_inf` to `B_dR`.
* `New.Lift.KummerChart.phiInvToBdR_mem_hodgeFil_one_iff`,
  `New.Lift.KummerChart.phiInvToBdR_frobE_zpow_mem_hodgeFil`: it sends `r` to an element of positive
  order exactly when `φ^a E` divides `r`, and the `m`-th power of the image of `φ^a E` has order at
  least `m`.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` in which values are taken.
* `New.Lift.KummerChart.sum_phiInvToBdR_map_mul_mem_of_mem_valueField`: `S`-linear maps `A_inf → S`
  preserve linear relations over `𝒦_a`.
* `New.Lift.KummerChart.smul_sub_mem_hodgeFil_of_valueField`: if `φ^a E` divides `gs − s` for all
  `s` in `S`, then `g` fixes the elements of `𝒦_a` of order at least `0` modulo `t`; more generally,
  the same holds for the sums `∑ l, t l s` and `∑ l, t l x`, with the `t l` in the Galois monoid.

Notions from other files:
* `New.Period.Ainf`: the ring A_inf of p-typical Witt vectors over the tilt O^♭ of the ring O_C of
  integers of C_p.
* `New.Period.tau`, `New.Period.xi`: τ = [ε^(1/p)] − 1, with φ τ = μ = [ε] − 1, and ξ = μ/τ.
* `New.Lift.FrobGroup`: the group ℤ × Γ, acting on A_inf by (n, g) ↦ φ^n j(g).
* `New.Lift.Chart.S`, `New.Lift.Chart.bicommutant`: for a chart, the Λ-subalgebra S of A_inf that is
  the image of the chart's map Λ[[X]] → A_inf, with `k.coord₀ : A_inf → S` an S-linear retraction of
  A_inf onto S, and the subalgebra S_B of B^+ of the elements whose multiplication commutes with
  every S-linear map of B^+ that keeps the image of A_max.
* `New.Period.hodgeFil`: the step Fil^n = t^n B_dR^+ of the filtration of B_dR, for n in ℤ.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

@[expose] public section

noncomputable section

namespace New.Lift.KummerChart

open Period Polynomial FrobGroup ValuationRing NeZero

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] (a : ℕ)

/-! ### The primes p_a = φ^a E and the element δ = zτ -/

/-- The submonoid of ℤ × Γ consisting of the elements (0,g) with g in the subgroup Γ' of the
Kummer chart. -/
def galMonoid : Submonoid (FrobGroup Γ) := MonoidHom.mrange (inr.comp k.subgroup.subtype)

/-- The element δ = zτ of A_inf, where z is the coordinate of the Kummer chart. -/
def zTau : Ainf := tau * k.z

/-- The value of the Frobenius iterate `k.frobE a` is given by `φ ^ a • k.E`. -/
lemma val_frobE : (k.frobE a).val = φ ^ a • k.E := by
  rw [phi_pow_smul]
  exact k.coe_phi_pow a k.E

/-- The prime p does not divide p_a = φ^a E in A_inf. -/
lemma not_p_dvd_val_frobE : ¬↑p ∣ (k.frobE a).val := by
  -- Undoing `φ ^ a` would give `p ∣ E`, and `E` divides `ξ`.
  rintro ⟨y, hy⟩
  have h_E : k.E.val = ↑p * ((φ ^ a)⁻¹ • y) := by
    simpa [val_frobE, ← eq_inv_smul_iff] using hy
  exact not_p_dvd_xi ((Dvd.intro _ h_E.symm).trans k.associated_E_xi.dvd)

/-- The image in W(C^♭) of p_a = φ^a(E), as a unit; it is invertible because p does not divide
p_a in A_inf. -/
def frobEUnit : WittCFlatˣ := (isUnit_algebraMap_wittCFlat_of_not_p_dvd
  (not_p_dvd_val_frobE a)).unit

/-- The image in W(C^♭) of δ = zτ, as a unit; it is invertible because p divides neither z nor τ
in A_inf. -/
def zTauUnit : WittCFlatˣ :=
  (isUnit_algebraMap_wittCFlat_of_not_p_dvd
    (Ainf.prime_p.not_dvd_mul not_p_dvd_tau k.not_p_dvd_z)).unit

variable {a : ℕ} {b : ℕ} (g : k.galMonoid)

/-- The value of the Frobenius iterate `k.frobE a` is nonzero. -/
@[simp high]
lemma frobE_ne_zero : (k.frobE a).val ≠ 0 := fun h ↦ not_p_dvd_val_frobE a (by simp [h])

/-- Bound for the different of a chart: write the Kummer chart as S = Λ⟦z⟧ ⊂ A_inf with
Λ = `WittFq k.f` (Witt vectors of a finite field), let E = `k.E` ∈ S be the image of X^e A + p, and
let e be the ramification index of the chart. Then there is a polynomial P over Λ with E ∣ P(z) in S
such that θ(P'(z)) divides p^d in O_C, where θ : A_inf → O_C is Fontaine's map, where
d = `differentBound` is 0 if e = 1 and v_p(e) + 1 otherwise. -/
lemma exists_derivative_dvd_p_pow :
    ∃ P : (WittFq k.f)[X],
      k.E ∣ aeval k.z P ∧ theta (aeval k.z P.derivative).val ∣ p ^ k.differentBound := by
  have hdiv : ∀ s : k.S, ∃! r : (WittFq k.f)[X]_k.e, k.E ∣ s - aeval k.z r.val := fun s ↦ by
    simpa [Chart.frobE] using k.weierstrass_division 0 (one_mul k.e) s
  obtain ⟨r, hR⟩ := (hdiv (k.z ^ k.e)).exists
  refine ⟨X ^ k.e - r.val, by rw [map_sub, map_pow, aeval_X]; exact hR,
    (theta.comp k.S.val.toRingHom).map_aeval_derivative_X_pow_sub_dvd_pow hdiv r.property p
      (fun _ s hs ↦ ?_) (fun _ h ↦ ?_)⟩
  · obtain ⟨x, hx⟩ := k.exists_frobE_dvd_sub_of_dvd 0 k.coord₀ (p ^ (padicValNat p k.e + 1)) s.val
      (by simpa [thetaPhiInv_zero] using hs)
    exact ⟨x, by simpa [k.coord₀_coe, Chart.frobE] using hx⟩
  · refine pow_succ_multiplicity_not_dvd (p := p) (NeZero.ne k.e) ?_
    rw [← Nat.padicValNat_def]
    exact_mod_cast (Padic.norm_int_le_pow_iff_dvd (k.e : ℤ) _).mp (by
      simpa [← PadicComplex.norm_extends', valRingCp.dvd_iff_norm_le, norm_p_eq_inv,
        ← zpow_natCast, ← zpow_neg] using
        (theta.comp (algebraMap (WittFq k.f) Ainf)).map_dvd h)

/-- The subgroup Γ', with the restriction of j, is a group over G_p: its image is open. -/
@[simps]
instance : OverGp k.subgroup p where
  toGp := toGp.comp k.subgroup.subtype
  isOpen_range :=
    ⟨Subgroup.isOpen_of_mem_nhds _ (nhds_one_le_map_nearOne Γ (nearOne_le fun g ↦ ⟨g, rfl⟩))⟩

/-- The element `(k.frobE a).val` does not divide the prime `p`. -/
lemma not_frobE_dvd_p (a : ℕ) : ¬(k.frobE a).val ∣ p := by simp [frobE_dvd_iff, NeZero.ne]

/-- For `a < b`, the element `φ^a E` divides `φ^b τ` in A_inf. -/
lemma frobE_dvd_phi_pow_tau (h_lt : a < b) : (k.frobE a).val ∣ φ ^ b • tau := by
  -- Write `b` as `a + c + 1`: `thetaPhiInv a` sends `φ ^ (a + c + 1) τ` to `θ (φ ^ c μ) = 0`, as
  -- `φ τ = μ`.
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, b = a + c + 1 := Nat.exists_eq_add_of_lt h_lt
  simp [pow_add, mul_smul, phi_smul_ainf, phi_pow_smul c, frobE_dvd_iff]

/-- For a ≠ b, the element p_a = φ^a E does not divide p_b = φ^b E in A_inf. -/
lemma not_frobE_dvd_frobE_of_ne (h_ne : a ≠ b) : ¬(k.frobE a).val ∣ k.frobE b := by
  -- Both elements are prime, so each would divide the other. The one of smaller index divides
  -- `φ ^ n τ`, with `n` the larger index; the one of index `n` does not.
  intro h_dvd
  have prime (n : ℕ) : Prime (k.frobE n).val := by
    simp [Prime, isUnit_iff_dvd_one, frobE_dvd_iff]
  have not_dvd (n : ℕ) : ¬(k.frobE n).val ∣ φ ^ n • tau := by simp [frobE_dvd_iff]
  obtain hab | hba := h_ne.lt_or_gt
  · exact not_dvd b (((prime a).associated_of_dvd (prime b) h_dvd).dvd'.trans
      (frobE_dvd_phi_pow_tau hab))
  · exact not_dvd a (h_dvd.trans (frobE_dvd_phi_pow_tau hba))

/-- For any action of ℤ × Γ on a type X, an element g of the Galois monoid of the chart commutes
with φ^a. -/
lemma smul_phi_pow_comm {X : Type*} [MulAction (FrobGroup Γ) X] (x : X) :
    g • φ ^ a • x = φ ^ a • g • x := by
  -- the second component of `φ` is `1`, and the first factor `ℤ` is commutative
  have h_comm : Commute (g : FrobGroup Γ) (φ ^ a) :=
    (Commute.prod (.all _ _) (.one_right _)).pow_right a
  simp only [Submonoid.smul_def, smul_smul, h_comm.eq]

/-- The coordinate z is a Teichmüller lift, so φ^a z = z^(p^a). -/
lemma phi_pow_smul_z : φ ^ a • k.z.val = k.z ^ p ^ a := by simp [phi_pow_smul, k.z_eq_teichmuller]

/-- The element `zτ` divides `φ^a (zτ)` in A_inf. -/
lemma zTau_dvd_phi_pow_smul (a : ℕ) : k.zTau ∣ φ ^ a • k.zTau := by
  simp [k.z_eq_teichmuller, phi_pow_smul, mul_dvd_mul, tau, sub_one_dvd_pow_sub_one, zTau,
    NeZero.ne]

/-- The element `φ^a E` does not divide `zτ` in A_inf. -/
lemma not_frobE_dvd_zTau (a : ℕ) : ¬(k.frobE a : Ainf) ∣ k.zTau := by
  -- `zTau` divides `φ ^ a • zTau`, and `φ ^ a • E` does not divide the latter.
  intro h
  simpa [zTau, frobE_dvd_iff, Chart.theta_z_ne_zero] using h.trans (zTau_dvd_phi_pow_smul a)

/-! ### The action of Γ' on the chart -/

/-- Let Γ' be the subgroup of Γ of index prime to p attached to the Kummer chart S = Λ⟦z⟧, and let g
be in the Galois monoid, that is, an element (0, γ) of ℤ × Γ with γ ∈ Γ', acting through γ. Then for
every s ∈ S, the element zτ·E divides gs − s in A_inf, where zτ = `zTau` and z is the coordinate of
the chart. -/
lemma zTau_mul_E_dvd_smul_sub (s : k.S) : k.zTau * k.E ∣ g • s - s := by
  -- As `τ E` is associated to `μ` and `g` fixes the constants, it is enough that `z μ ∣ g z - z`.
  obtain ⟨_, γ, rfl⟩ := g
  obtain ⟨h_const, h_fix⟩ : FixesLambda k.f (toGp (γ : Γ)) ∧
      toGp (γ : Γ) • theta k.z = theta k.z := fixes γ
  grw [zTau, mul_rotate, mul_assoc, k.associated_E_mul_tau_mu.dvd]
  apply k.dvd_smul_sub_of_fixesLambda _ h_const
  -- `z = [ϖ]` and `g z = [ϖ']` with `ϖ' = g ϖ`; `ϖ'` has the same untilt as `ϖ`.
  let a : FrobGal := MonoidHom.inr (Multiplicative ℕ) (Gp p) (toGp (γ : Γ))
  have h_z : k.z.val = WittVector.teichmuller p k.varpiFlat := k.z_eq_teichmuller
  have h_fix' : theta (a • k.z.val) = theta k.z.val :=
    (theta_smul (toGp (γ : Γ)) k.z.val).trans h_fix
  change k.z.val * mu ∣ a • k.z.val - k.z.val
  rw [h_z, smul_teichmuller] at h_fix' ⊢
  rw [theta_teichmuller, theta_teichmuller] at h_fix'
  rw [mu_eq, ← TauCeti.Perfectoid.mu_eq]
  exact @PreTilt.teichmuller_mul_mu_dvd_sub_of_untilt_eq p _ ℂ_[p] _ _ _ _
    (inferInstanceAs (Fact ¬IsUnit (p : OC)))
    (inferInstanceAs (IsAdicComplete (Ideal.span {(p : OC)}) OC))
    epsTilt (frobeniusEquiv_symm_epsTilt ▸ isPrimitiveRoot_untilt_epsRoot) _ _ h_fix'

/-- If `γ` in the Galois group `Γ'` of the chart multiplies `E` by `ω`, then `ω - 1` is divisible
by the product `k.zTau` of the coordinate `z` with the element `τ = [ε^{1/p}] - 1` of `A_inf`. -/
lemma zTau_dvd_sub_one_of_mul_eq_smul_E {γ : k.subgroup} {ω : Ainf}
    (hω : k.E.val * ω = toGp γ.val • k.E.val) : k.zTau ∣ ω - 1 := by
  have h_dvd : k.zTau * k.E.val ∣ toGp γ.val • k.E.val - k.E.val :=
    zTau_mul_E_dvd_smul_sub ⟨inr γ.val, γ, rfl⟩ k.E
  rwa [← hω, ← mul_sub_one, mul_comm, mul_dvd_mul_iff_left k.E_ne_zero] at h_dvd

/-- If `F(z) = E G` for a polynomial `F` over `W(k_f)`, `γ ∈ Γ'` multiplies `E` by `ω`, and
`γ • z - z = E w`, then Taylor expansion of `F` at `z`, division by `E`, and application of `θ`
yield `θ (ω - 1) * θ G = θ (F'(z)) * θ w`. -/
private lemma theta_sub_one_mul_eq_theta_derivative_mul {γ : k.subgroup} {ω w : Ainf}
    {F : (WittFq k.f)[X]} {G : k.S} (hG : aeval k.z F = k.E * G)
    (hω : k.E.val * ω = toGp γ.val • k.E.val)
    (h_diff : toGp γ.val • k.z.val - k.z.val = k.E.val * w) :
    theta (ω - 1) * theta G = theta (aeval k.z F.derivative).val * theta w := by
  have h_aeval : aeval (toGp γ.val • k.z.val) F = toGp γ.val • aeval k.z.val F :=
    aeval_algHom_apply
      ({ toRingHom := MulSemiringAction.toRingHom (Gp p) Ainf (toGp γ.val)
         commutes' := (fixes γ).1 } : Ainf →ₐ[WittFq k.f] Ainf) k.z.val F
  obtain ⟨r, h_taylor⟩ : ∃ r : Ainf, aeval (k.z.val + k.E.val * w) F =
      aeval k.z.val F + aeval k.z.val F.derivative * (k.E.val * w) + r * (k.E.val * w) ^ 2 := by
    obtain ⟨r, hr⟩ := (F.map (algebraMap (WittFq k.f) Ainf)).binom_expansion k.z.val (k.E.val * w)
    exact ⟨r, by simpa only [derivative_map, eval_map_algebraMap] using hr⟩
  have h_div : ω * toGp γ.val • G.val =
      G.val + (aeval k.z F.derivative).val * w + k.E.val * (r * w ^ 2) := by
    rw [add_eq_of_eq_sub' h_diff.symm, h_aeval] at h_taylor
    have hFz : aeval k.z.val F = k.E.val * G.val := by simp [hG]
    simp only [hFz, aeval_subalgebra_coe, smul_mul', ← hω] at h_taylor ⊢
    apply mul_left_cancel₀ k.E_ne_zero
    linear_combination h_taylor
  -- `θ` kills `E`, and `γ` fixes `θ G`
  simpa [k.theta_E, k.smul_theta_of_fixesThetaZ (fixes γ), sub_mul, sub_eq_iff_eq_add'] using
    congrArg theta h_div

/-- Let `γ` in the Galois group `Γ'` of the Kummer chart multiply the coordinate `z` by
`[ε] ^ p ^ a` and `E` by `ω`. Then `θ (ω - 1)` divides `p ^ (d + a) θ(δ)` in `O_C`. Here `θ` is
Fontaine's map `A_inf → O_C`, `δ = k.zTau` is the product of `z` with the element
`τ = [ε^{1/p}] - 1` of `A_inf`, and `d = differentBound` bounds the different of the chart. -/
lemma theta_sub_one_dvd_pow_mul_theta_zTau (a : ℕ) {γ : k.subgroup} {ω : Ainf}
    (hz : toGp γ.val • k.z.val = WittVector.teichmuller p epsTilt ^ p ^ a * k.z.val)
    (hω : k.E.val * ω = toGp γ.val • k.E.val) :
    theta (ω - 1) ∣ p ^ (k.differentBound + a) * theta k.zTau := by
  -- Apply Taylor's formula at `z` to a polynomial `F` with `F(z) = E G` and
  -- `θ F'(z) ∣ p ^ differentBound`, divide by `E` and apply `θ`.
  obtain ⟨F, ⟨G, hG : aeval k.z F = k.E * G⟩, hF'⟩ := k.exists_derivative_dvd_p_pow
  obtain ⟨u, hu⟩ : ∃ u : Ainfˣ, k.E.val * tau * u = mu := k.associated_E_mul_tau_mu
  let w : Ainf :=
    tau * u * (∑ j ∈ Finset.range (p ^ a), WittVector.teichmuller p epsTilt ^ j) * k.z.val
  have h_diff : toGp γ.val • k.z.val - k.z.val = k.E.val * w := by
    rw [hz, ← sub_one_mul, ← mul_geom_sum, ← mu_eq, ← hu]
    ring
  have h_theta_w : theta w = theta tau * theta u * p ^ a * theta k.z := by simp [w]
  have h_theta : theta (ω - 1) * theta G = theta (aeval k.z F.derivative).val * theta w :=
    theta_sub_one_mul_eq_theta_derivative_mul hG hω h_diff
  calc theta (ω - 1) ∣ theta (aeval k.z F.derivative).val * theta w := Dvd.intro _ h_theta
    _ ∣ p ^ k.differentBound * theta w := mul_dvd_mul_right hF' _
    _ = p ^ (k.differentBound + a) * theta k.zTau * theta u := by
      rw [h_theta_w, zTau, map_mul]
      ring
    _ ∣ p ^ (k.differentBound + a) * theta k.zTau := (u.isUnit.map theta).mul_right_dvd.2 dvd_rfl

/-- Let `r` in `A_inf` be divisible by `k.zTau`, the product of the coordinate `z` of the Kummer
chart with the element `τ = [ε^{1/p}] - 1` of `A_inf`. Then `p θ(r) θ(z)` divides `θ(r) ^ p` in
`O_C`, for Fontaine's map `θ : A_inf → O_C`. -/
lemma p_mul_theta_mul_theta_z_dvd_pow {r : Ainf} (hr : k.zTau ∣ r) :
    p * theta r * theta k.z ∣ theta r ^ p := by
  -- For `r = τ z d`: `p θτ ∣ θτ ^ p` as `(θτ + 1) ^ p = 1`, and `θz ^ 2 ∣ θz ^ p`, `θd ∣ θd ^ p`.
  obtain ⟨d, rfl⟩ := hr
  have h_root : (theta tau + 1) ^ p = 1 := by
    simp [tau, ← map_pow, show PreTilt.untilt (epsRoot ^ p) = 1 from untilt_epsTilt]
  obtain ⟨t, ht⟩ := exists_add_pow_prime_eq (Fact.out : Nat.Prime p) (theta tau) 1
  have h_tau : p * theta tau ∣ theta tau ^ p := ⟨-t, by linear_combination h_root - ht⟩
  calc p * theta (k.zTau * d) * theta k.z
      = p * theta tau * theta k.z ^ 2 * theta d := by
        rw [zTau, map_mul, map_mul]
        ring
    _ ∣ theta tau ^ p * theta k.z ^ p * theta d ^ p :=
        mul_dvd_mul (mul_dvd_mul h_tau (pow_dvd_pow _ (Fact.out : Nat.Prime p).two_le))
          (dvd_pow_self _ (Fact.out : Nat.Prime p).ne_zero)
    _ = theta (k.zTau * d) ^ p := by rw [zTau, map_mul, map_mul, mul_pow, mul_pow]

/-- For the product `k.zTau` of the coordinate `z` of the chart with `τ = [ε^{1/p}] - 1` in `A_inf`,
the image under `θ` divides `p ^ (2 a)` times the image under `thetaPhiInv a = θ ∘ φ^{-a}`. -/
lemma theta_zTau_dvd_pow_mul_thetaPhiInv (a : ℕ) :
    theta k.zTau ∣ p ^ (2 * a) * thetaPhiInv a k.zTau := by
  cases a with
  | zero => simp [thetaPhiInv_zero]
  | succ a =>
    have h_sq : theta k.zTau ∣ p ^ 2 := by
      grw [zTau, map_mul, k.theta_z_dvd_p, tau_dvd_xi_sub_p]
      simp [sq]
    exact (h_sq.trans (pow_dvd_pow _ (by lia))).mul_right _

end New.Lift.KummerChart

/-! ## The fields 𝒦_a in B_dR and linearity of coordinate maps over them -/

namespace New.Lift

open Period Algebra IntermediateField algebraAdjoinAdjoin BdRPlus Submodule FrobGroup Finset

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  (a : ℕ) {n : ℤ} {x y : BdR} {r : Ainf}

/-- The ring homomorphism `A_inf → B_dR` that sends `r` to the image of `φ^{-a} r`. -/
def phiInvToBdR : Ainf →+* BdR :=
  (algebraMap Ainf BdR).comp (MulSemiringAction.toRingHom (FrobGroup Γ) Ainf (φ ^ a)⁻¹)

/-- The subfield `𝒦_a` of `B_dR` generated over the fixed field of `Γ'` by the products
`b * φ^{-a} s` with `b` in `S_B` and `s` in `S`. It is the field generated by the images of `S_B`
and of `φ^{-a} S`, see `KummerChart.valueField_eq_adjoin_union`. -/
def KummerChart.valueField [k : KummerChart Γ] : IntermediateField (localFieldOf k.subgroup) BdR :=
  IntermediateField.adjoin (localFieldOf k.subgroup)
    (Set.range fun q : k.bicommutant × k.S ↦
      algebraMap k.bicommutant BdR q.1 * phiInvToBdR a q.2)

variable {a}

/-- The map `r ↦ φ^{-a} r` from A_inf to B_dR sends `r` to `0` if and only if `r = 0`. -/
@[simp] lemma phiInvToBdR_eq_zero_iff : phiInvToBdR a r = 0 ↔ r = 0 := by
  simp [phiInvToBdR, inv_smul_eq_iff]

omit Γ in
/-- The filtration step `Fil^n = t^n B_dR^+` of B_dR is stable under every element `g` of `Gp p`. -/
lemma smul_mem_hodgeFil (g : Gp p) (hx : x ∈ hodgeFil n) : g • x ∈ hodgeFil n := by
  -- `g` multiplies `tUnit ^ n` by a scalar (`smul_tUnit_zpow`)
  obtain ⟨y, rfl⟩ := mem_hodgeFil.mp hx
  -- `↓` rewrites `g • tUnit ^ n` by `smul_tUnit_zpow` before `simp` splits the power
  simp [↓smul_mul', ↓smul_tUnit_zpow, smul_of_tower_mem, mem_hodgeFil]

namespace KummerChart

variable [k : KummerChart Γ] (g : k.galMonoid)

/-- The Galois monoid acts on B_dR through the Galois group G_p. -/
instance : MulSemiringAction k.galMonoid BdR := .compHom _ ((toGp.comp snd).domRestrict _)

/-- The action of the Galois monoid on B_dR is compatible with its action on A_inf. -/
instance : SMulDistribClass k.galMonoid Ainf BdR := ⟨fun ⟨_, γ, rfl⟩ ↦ smul_distrib_smul (toGp γ)⟩

/-- An element g of the Galois monoid commutes with the map `r ↦ φ^{-a} r` from A_inf to
BdR. -/
@[simp] lemma smul_phiInvToBdR : g • phiInvToBdR a r = phiInvToBdR a (g • r) := by
  simp [phiInvToBdR, eq_inv_smul_iff, ← smul_phi_pow_comm]

/-- The filtration step `Fil^n = t^n B_dR^+` of B_dR is stable under every element of the Galois
monoid. -/
lemma galMonoid_smul_mem_hodgeFil (hx : x ∈ hodgeFil n) : g • x ∈ hodgeFil n :=
  smul_mem_hodgeFil _ hx

variable {g} in
/-- An element `g` of `k.galMonoid` (the image of `Γ'` under `inr`) that comes from `γ` in `Γ'`
acts on `B_dR` through the image of `γ` in `G_p`. -/
lemma galMonoid_smul_eq_toGp_smul {γ : k.subgroup} (hγ : inr γ.val = g.val)
    (y : BdR) : g • y = toGp γ.val • y := by
  rw [show g = ⟨inr γ.val, γ, rfl⟩ from Subtype.ext hγ.symm]
  rfl

/-- The Galois group `k.galMonoid` of the chart fixes the image in `B_dR` of its fixed field
`localFieldOf k.subgroup`. -/
lemma galMonoid_smul_localFieldOf (c : localFieldOf k.subgroup) (g : k.galMonoid) :
    g • algebraMap (localFieldOf k.subgroup) BdR c =
      algebraMap (localFieldOf k.subgroup) BdR c := by
  obtain ⟨γ, hγ⟩ : ∃ γ : k.subgroup, FrobGroup.inr γ.val = g.val := g.prop
  have h_fix : toGp γ.val (c : PadicAlgCl p) = c := mem_localFieldOf.1 c.prop γ
  change g • algebraMap (PadicAlgCl p) BdR (c : PadicAlgCl p) =
    algebraMap (PadicAlgCl p) BdR (c : PadicAlgCl p)
  rw [galMonoid_smul_eq_toGp_smul hγ, BdR.smul_algebraMap_padicAlgCl, h_fix]

/-- For r in A_inf, the image of φ^{−a}(r) in B_dR lies in tB_dR^+ if and only if φ^a(E) divides
r in A_inf. -/
lemma phiInvToBdR_mem_hodgeFil_one_iff :
    phiInvToBdR a r ∈ hodgeFil 1 ↔ (k.frobE a : Ainf) ∣ r :=
  algebraMap_mem_hodgeFil_one_iff.trans (by simp [frobE_dvd_iff, ← thetaPhiInv_phi_pow a])

/-- Let `r` in A_inf be prime to `φ^a E`. Then for every integer `m` and every `y` in B_dR, the
product of `(φ^{-a} r)^m` and `y` lies in Fil^n = t^n B_dR^+ exactly when `y` does. -/
lemma mul_mem_hodgeFil_iff_of_not_frobE_dvd (hr : ¬(k.frobE a : Ainf) ∣ r) (m : ℤ) :
    phiInvToBdR a r ^ m * y ∈ hodgeFil n ↔ y ∈ hodgeFil n := by
  -- `phiInvToBdR a r` comes from a unit of `BdRPlus`: a non-unit lies in `hodgeFil 1`, which
  -- forces `k.frobE a ∣ r`.
  have hu : IsUnit (algebraMap Ainf BdRPlus ((φ ^ a)⁻¹ • r)) :=
    isUnit_iff.mpr fun h_fil ↦
      hr (phiInvToBdR_mem_hodgeFil_one_iff.mp (algebraMap_mem_hodgeFil_one_iff.mpr h_fil))
  have h_unit : phiInvToBdR a r = algebraMap BdRPlus BdR hu.unit := rfl
  have h_smul : phiInvToBdR a r ^ m * y = hu.unit ^ m • y := by
    cases m <;> simp [h_unit, Units.smul_def, smul_def']
  rw [h_smul, smul_mem_iff']

/-- For every integer m, let u be the image in B_dR of φ^{−a}(φ^a E), that is, of E. Then u^m lies
in Fil^m = t^m B_dR^+. -/
lemma phiInvToBdR_frobE_zpow_mem_hodgeFil (a : ℕ) (m : ℤ) :
    phiInvToBdR a (k.frobE a) ^ m ∈ hodgeFil m := by
  -- `phiInvToBdR a (k.frobE a)` is the image of `E`, and `E w = t` for a unit `w` of `BdRPlus`.
  obtain ⟨w, hw⟩ : Associated (algebraMap Ainf BdRPlus k.E) tPeriod :=
    (k.associated_E_xi.map _).trans associated_xi_tPeriod
  refine mem_hodgeFil.mpr ⟨↑(w ^ m)⁻¹, ?_⟩
  cases m <;>
    simp [phiInvToBdR, val_frobE, tUnit, ← hw, mul_pow, field, ← IsScalarTower.algebraMap_apply]

/-- The image in B_dR of `φ^{-a} s`, for `s` in `S`, lies in the field `𝒦_a`. -/
lemma phiInvToBdR_mem_valueField (s : k.S) : phiInvToBdR a s ∈ valueField a :=
  subset_adjoin _ _ ⟨(1, s), by simp⟩

/-- The image in B_dR of an element `b` of `S_B` lies in the field `𝒦_a`. -/
lemma algebraMap_bicommutant_mem_valueField (b : k.bicommutant) :
    algebraMap k.bicommutant BdR b ∈ valueField a :=
  subset_adjoin _ _ ⟨(b, 1), by simp⟩

/-- The field `𝒦_a` is generated by the images of `S_B` and of `φ^{-a} S`. -/
lemma valueField_eq_adjoin_union :
    valueField a = IntermediateField.adjoin (localFieldOf k.subgroup)
      (Set.range (algebraMap k.bicommutant BdR) ∪ Set.range fun s : k.S ↦ phiInvToBdR a s) := by
  open scoped Pointwise in
  exact (congrArg (IntermediateField.adjoin _) (Set.ext fun _ ↦ by simp [Set.mem_mul])).trans
    (TauCeti.IntermediateField.adjoin_mul_eq_adjoin_union
      ⟨1, map_one _⟩ ⟨1, ⟨1, map_one _⟩, one_ne_zero⟩)

/-- The field `𝒦_0` is contained in `𝒦_a`. -/
lemma valueField_zero_le : valueField 0 ≤ valueField a := by
  rw [valueField_eq_adjoin_union (a := 0)]
  refine IntermediateField.adjoin_le_iff.mpr (Set.union_subset
    (Set.forall_mem_range.mpr algebraMap_bicommutant_mem_valueField)
    (Set.forall_mem_range.mpr fun s ↦ ?_))
  -- At level `0` the image of `S` lies in the image of `S_B`.
  rw [show phiInvToBdR 0 (s : Ainf) = algebraMap Ainf BdR s by simp [phiInvToBdR]]
  exact algebraMap_bicommutant_mem_valueField ⟨Chart.ainfToBPlus s, k.ainfToBPlus_mem_bicommutant s⟩

/-- An element of `B_dR` fixed by `Γ'` lies in `Fil⁰` and in `𝒦₀`. -/
lemma mem_hodgeFil_zero_and_mem_valueField_zero_of_fixed
    (h_fixed : ∀ g : k.subgroup, x = toGp (g : Γ) • x) :
    x ∈ hodgeFil 0 ∧ x ∈ valueField 0 := by
  -- Tate–Sen: a fixed element of `BdR` is a constant `c` in the fixed field of `toGp Γ'`.
  obtain ⟨c, rfl⟩ := BdR.exists_eq_of_forall_smul_eq k.subgroup fun g ↦ (h_fixed g).symm
  exact ⟨algebraMap_mem_hodgeFil_zero, (valueField 0).algebraMap_mem c⟩

/-- The retraction `k.coord₀ : A_inf → S` sends `1` to `1`. -/
@[simp]
lemma coord₀_one : k.coord₀ 1 = 1 := k.coord₀_coe 1

/-- The monoid homomorphism `(b, s) ↦ b * φ^{-a} s` from `S_B × S` into `B_dR`. -/
private abbrev valueProdHom (a : ℕ) : k.bicommutant × k.S →* BdR :=
  (algebraMap k.bicommutant BdR).toMonoidHom.coprod
    ((phiInvToBdR a).domRestrict k.S).toMonoidHom

/-- The subalgebra of `B_dR` generated over the fixed field of `Γ'` by the products `b * φ^{-a} s`
with `b ∈ S_B` and `s ∈ S`. -/
private abbrev valueSubalgebra (a : ℕ) : Subalgebra (localFieldOf k.subgroup) BdR :=
  Algebra.adjoin (localFieldOf k.subgroup) (Set.range (valueProdHom a))

/-- For `f : A_inf →ₗ[S] S` and coefficients `w l` in `valueSubalgebra a`, applying `f` multiplies
`∑ l, w l * φ^{-a} (r l)` by an element of `B_dR^+`. -/
private lemma exists_sum_mul_phiInvToBdR_map_eq_mul (f : Ainf →ₗ[k.S] k.S) {ι : Type*} [Fintype ι]
    (w : ι → valueSubalgebra a) (r : ι → Ainf) :
    ∃ u : BdRPlus, ∑ l, (w l : BdR) * phiInvToBdR a (f (r l)) =
      u • ∑ l, (w l : BdR) * phiInvToBdR a (r l) := by
  -- The products form a monoid, so they span `valueSubalgebra a` over the constants.
  choose q _ c hc using fun l ↦ (mem_span_image_iff_exists_fun _).mp
    (by simpa using (adjoin_eq_span _ (Set.range (valueProdHom a))).le (w l).property :
      (w l : BdR) ∈ span (localFieldOf k.subgroup) (valueProdHom a '' Set.univ))
  -- The conjugate `f' = φ^{-a} ∘ f ∘ φ^a` is again `S`-linear.
  let f' : Ainf →ₗ[k.S] Ainf :=
    { toFun x := (φ ^ a)⁻¹ • f (φ ^ a • x)
      map_add' := by simp
      map_smul' s x := by
        simpa [smul_def', inv_smul_eq_iff, Subtype.ext_iff] using
          f.map_smul ⟨φ ^ a • s, by simp [phi_pow_smul, ← k.coe_phi_pow]⟩ (φ ^ a • x) }
  -- Applying the extension of `f'` to `BPlus` multiplies the weighted sum by some `u : BdRPlus`.
  let term (i : Σ l, q l) : BPlus :=
    i.2.val.1 * Chart.ainfToBPlus ((φ ^ a)⁻¹ • i.2.val.2 • r i.1)
  obtain ⟨u, hu⟩ := k.isChartOf.dvd_extendToBPlus _
    (fun i : Σ l, q l ↦ (c i.1 i.2).property) f' term
  simp [term, f', k.extendToBPlus_mul, k.extendToBPlus_ainfToBPlus,
    -not_isEmpty_of_nonempty] at hu
  refine ⟨u, ?_⟩
  simpa [← hc, valueProdHom, sum_mul, sum_sigma', smul_def', mul_assoc,
    mul_comm (algebraMap BdRPlus BdR u), -not_isEmpty_of_nonempty] using!
    congr(algebraMap BdRPlus BdR $hu)

/-- Let `f : A_inf → S` be `S`-linear, and let the `v l` lie in `𝒦_a` = `valueField a`, the subfield
of `B_dR` generated over the fixed field of Γ' by the images of `S_B` and of φ^{-a} S. If the sum of
the `φ^{-a} (r l) * v l` lies in a `B_dR^+`-submodule `W` of `B_dR`, then so does the sum of the
`φ^{-a} (f (r l)) * v l`. -/
lemma sum_phiInvToBdR_map_mul_mem_of_mem_valueField (f : Ainf →ₗ[k.S] k.S) {ι : Type*} [Fintype ι]
    (v : ι → BdR) (r : ι → Ainf) (hv : ∀ l : ι, v l ∈ valueField a) {W : Submodule BdRPlus BdR}
    (h_sum : ∑ l : ι, phiInvToBdR a (r l) * v l ∈ W) :
    ∑ l : ι, phiInvToBdR a (f (r l)) * v l ∈ W := by
  exact TauCeti.IntermediateField.sum_map_mul_mem_of_mem_adjoin (K := localFieldOf k.subgroup)
    (S := Set.range (valueProdHom a)) (φ := phiInvToBdR a) (f := fun x ↦ (f x : Ainf))
    (fun l _ ↦ hv l)
    (fun w hw ↦ exists_sum_mul_phiInvToBdR_map_eq_mul f (fun l ↦ ⟨w l, hw l (mem_univ l)⟩) r) h_sum

/-- The retraction `k.coord₀` on the coefficients of a sum with values in `valueField a`
preserves congruence with a specified value `v₀` in that field modulo `W`. -/
lemma sum_phiInvToBdR_coord₀_mul_sub_mem_of_mem_valueField {ι : Type*} [Fintype ι]
    (v : ι → BdR) (r : ι → Ainf) (hv : ∀ i, v i ∈ valueField a) {v₀ : BdR}
    (hv₀ : v₀ ∈ valueField a) {W : Submodule BdRPlus BdR}
    (h : (∑ i, phiInvToBdR a (r i) * v i) - v₀ ∈ W) :
    (∑ i, phiInvToBdR a (k.coord₀ (r i)) * v i) - v₀ ∈ W := by
  -- Both differences are sums over `Option ι` with the values `-v₀`, `v i` in `valueField a`.
  -- The first has coefficients `1`, `r i`, the second their images under `k.coord₀`.
  let coeff : Option ι → Ainf := fun i ↦ i.elim 1 r
  let value : Option ι → BdR := fun i ↦ i.elim (-v₀) v
  have h_value : ∀ i, value i ∈ valueField a := Option.forall.2 ⟨neg_mem hv₀, hv⟩
  have h_sum : ∑ i, phiInvToBdR a (coeff i) * value i ∈ W := by
    simpa [coeff, value, sub_eq_neg_add] using h
  simpa [coeff, value, sub_eq_neg_add] using
    sum_phiInvToBdR_map_mul_mem_of_mem_valueField k.coord₀ value coeff h_value h_sum

/-- Let `g` and `t 0, …, t (m - 1)` be elements of the Galois monoid of the chart, that is, elements
(0, γ) of ℤ × Γ with γ in the subgroup Γ', each acting through γ. Let `x` be an element of `𝒦_a`
(the subfield of `B_dR` generated over the fixed field of Γ' by `S_B` and φ^{-a} S) that lies in
Fil⁰ = B_dR^+. Suppose that for every `s` in `S`, `φ^a E` divides `g (∑ l, t l s) - ∑ l, t l s` in
A_inf; then `g (∑ l, t l x) - ∑ l, t l x` lies in Fil¹ = t B_dR^+. -/
lemma smul_sub_mem_hodgeFil_of_valueField {m : ℕ} (t : Fin m → k.galMonoid)
    (hx : x ∈ valueField a) (hx_int : x ∈ hodgeFil 0)
    (hg : ∀ s : k.S,
      (k.frobE a : Ainf) ∣ g • ∑ l : Fin m, t l • (s : Ainf) - ∑ l : Fin m, t l • (s : Ainf)) :
    g • ∑ l : Fin m, t l • x - ∑ l : Fin m, t l • x ∈ hodgeFil 1 := by
  -- By density, `p ^ e * x ≡ r` modulo `hodgeFil 1` for some `e` and `r ∈ Ainf`.
  obtain ⟨y, hy⟩ := mem_hodgeFil.mp hx_int
  rw [zpow_zero, Units.val_one, mul_one] at hy
  obtain ⟨e, r, hr⟩ := y.exists_Ainf_approx 1
  exact TauCeti.IntermediateField.smul_sum_sub_mem_of_approx (K := localFieldOf k.subgroup)
    (S := Set.range (valueProdHom a)) (φ := (phiInvToBdR a).toAddMonoidHom)
    (f := fun u ↦ (k.coord₀ u : Ainf)) (map_one (phiInvToBdR a)) (congrArg Subtype.val coord₀_one)
    (fun _ _ ↦ (smul_phiInvToBdR _).symm) (fun h _ ↦ galMonoid_smul_mem_hodgeFil h)
    (mul_mem (pow_mem (IntermediateField.natCast_mem _ p) e) hx) (fun _ _ ↦ by simp)
    (fun _ h ↦ (mul_mem_hodgeFil_iff_of_not_frobE_dvd (not_frobE_dvd_p a) e).mp
      (by rwa [map_natCast, zpow_natCast]))
    (fun w hw ↦ exists_sum_mul_phiInvToBdR_map_eq_mul k.coord₀ (fun i ↦ ⟨w i, hw i⟩) _)
    (by simpa [phiInvToBdR, ← hy, IsScalarTower.algebraMap_apply Ainf BdRPlus BdR] using
      algebraMap_mem_hodgeFil_iff_xi_pow_dvd.mpr hr)
    (phiInvToBdR_mem_hodgeFil_one_iff.mpr (hg (k.coord₀ (φ ^ a • r))))

end KummerChart

end New.Lift

end
