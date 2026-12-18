module

import TauCeti.Analysis.Analytic.DilationEquation.Linear
import TauCeti.Analysis.Analytic.DilationEquation.Multiplicative
import TauCeti.Analysis.Complex.AppellHumbert.Nonvanishing
public import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-!
# Existence in Appell–Humbert: projective embeddings are given by theta functions

The existence half of the Appell–Humbert theorem, for a projective embedding N of a uniformised
group A(ℂ) = V/L whose class satisfies the parallelogram law.

* `New.Uniformisation.appell_humbert`: the coordinates of N are theta functions for some
  Appell–Humbert data (L, B, χ) with positive Riemann form.

Idea: the parallelogram law gives a frame on A × A, and its values define a function c. After
multiplying c by exp q(z, z) for a suitable quadratic form q, the doubling equation
σ(2z) = σ(z)⁴c(z) is solved near 0 and continued to V by halving. Then σ trivialises the pullback of
N.

`New.Uniformisation` A V is a surjective homomorphism e = `u.expMap` : V → A(ℂ), holomorphic and
immersive, with kernel the lattice L = `u.lattice`. `New.HasThetaCoords` says that θ(z) gives
homogeneous coordinates of e(z), each θ_i a theta function of type (B, χ): entire, with
θ_i(z + l) = χ(l)·exp(B l z + B l l / 2)·θ_i(z) for l in L.

Notions from other files:
* `New.atGeneric`: For a family s of sections of A over Spec O, O a valuation ring of ℂ, the complex
  point of A given by s(z) at the generic point.
* `New.LineBundle.IsHomogeneousCoords`: v is a vector of homogeneous coordinates of the point t for
  L: t lands in U_j exactly when v_j is a unit, and then g_jk(t) = v_k/v_j.
* `New.IsAppellHumbert`: Re B is symmetric, and on L one has |χ| = 1 and χ(l + m) = χ(l)χ(m)·exp(πi
  E(m, l)), E the Riemann form of B.
* `New.IsPosRiemann`: The Riemann form E of B is positive: E(u, iu) > 0 for every u ≠ 0.
* `New.Pic.ParallelogramLaw`: The parallelogram law for a class c in Pic A:
  (x+y)^*c + (x−y)^*c + 2·0^*c = 2(x^*c + y^*c) in Pic T for all T-points x, y of A and all
  S-schemes T.

## Relation to the literature

Known result: Appell–Humbert theorem, a step in the complex uniformisation of PEL abelian varieties.
For a given uniformisation, this file proves the existence half, for a very ample class obeying the
parallelogram law. Source: J. S. Milne, Introduction to Shimura Varieties (2005/2017), Theorem 8.17
and Lemma 5.12; R. Kottwitz, Points on some Shimura varieties over finite fields, J. AMS 5 (1992)
§8; G. Shimura, On analytic families of polarized abelian varieties and automorphic functions, Ann.
Math. 78 (1963); A. Borel, Some finiteness properties of adele groups over number fields, Publ. IHES
16 (1963); D. Mumford, Abelian Varieties §§1–2; L. Breen, Fonctions thêta et théorème du cube, LNM
980 (1983).
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Complex Over New LineBundle PointFn

namespace New

section PeriodicDoubling

variable {V : Type} [FinComplexSpace V] {L : Submodule ℤ V} [IsFullRankLattice L] {W : V × V → ℂ}
  (W_ne : ∀ u : V × V, W u ≠ 0) (W_an : ∀ u : V × V, AnalyticAt ℂ W u)
  (h_per : ∀ x y : V, ∀ l ∈ L,
    W (x + x, y + l + (y + l)) / W (x, y + l) ^ 4 = W (x + x, y + y) / W (x, y) ^ 4)

include W_ne W_an h_per

/-- Let `W` be entire on `V × V` without zero, and let `y ↦ W (2x, 2y) / W (x, y) ^ 4` be periodic
for the lattice `L`. Then for each `x` this ratio is a constant `C`, that is
`W (2x, 2z) = C * W (x, z) ^ 4` for all `z`. -/
private lemma exists_double_eq_mul_pow_of_periodic (x : V) :
    ∃ C : ℂ, ∀ z : V, W (x + x, z + z) = C * W (x, z) ^ 4 := by
  -- `R` is a theta function for `B = 0` and `χ = 1` without zero, hence constant.
  let R (z : V) : ℂ := W (x + x, z + z) / W (x, z) ^ 4
  have W_diff : Differentiable ℂ W := fun u ↦ (W_an u).differentiableAt
  have R_diff : Differentiable ℂ R := by
    have hR_eq : R = fun w : V ↦ W (x + x, w + w) * (W (x, w) ^ 4)⁻¹ :=
      funext fun _ ↦ div_eq_mul_inv _ _
    rw [hR_eq]
    exact fun z ↦
      (W_diff.differentiableAt.comp z ((differentiableAt_const (x + x)).prodMk
        (differentiableAt_id.add differentiableAt_id))).fun_mul
        (((W_diff.differentiableAt.comp z ((differentiableAt_const x).prodMk
          differentiableAt_id)).fun_pow 4).fun_inv (pow_ne_zero 4 (W_ne (x, z))))
  have R_mem : R ∈ RealComplexForm.thetaSpace (L := L) 1 0 :=
    ⟨R_diff, fun l hl z ↦ by simpa using h_per x z l hl⟩
  have h_data : IsAppellHumbert (L := L) 0 1 := by simp [isAppellHumbert_iff]
  obtain ⟨-, -, R_eq⟩ := h_data.eq_exp_of_ne_zero R_mem
    (fun z ↦ div_ne_zero (W_ne _) (pow_ne_zero 4 (W_ne _)))
  exact ⟨R 0, fun z ↦ (div_eq_iff (pow_ne_zero 4 (W_ne _))).1 (by simpa using R_eq z)⟩

omit [IsFullRankLattice L] W_an h_per in
/-- If `W` has no zero on `V × V`, has second-variable derivative `W (x', y') • P (x', y')`, and
satisfies `W (x + x, z + z) = C * W (x, z) ^ 4` for all `z`, then
`P (x + x, y + y) = P (x, y) + P (x, y)`. -/
private lemma logDeriv_add_self_of_double_eq_mul_pow {P : V × V → V →L[ℂ] ℂ}
    (hP : ∀ x' y' : V, HasFDerivAt (fun z : V ↦ W (x', z)) (W (x', y') • P (x', y')) y')
    {x y : V} {C : ℂ} (h_const : ∀ z : V, W (x + x, z + z) = C * W (x, z) ^ 4) :
    P (x + x, y + y) = P (x, y) + P (x, y) := by
  -- Differentiate both sides of `h_const` at `y`.
  have h_left : HasFDerivAt (fun z : V ↦ W (x + x, z + z))
      ((2 * W (x + x, y + y)) • P (x + x, y + y)) y := by
    have h_add : HasFDerivAt (fun z : V ↦ z + z) (.id ℂ V + .id ℂ V : V →L[ℂ] V) y :=
      (hasFDerivAt_id y).add (hasFDerivAt_id y)
    refine ((hP (x + x) (y + y)).comp y (f := fun z : V ↦ z + z) h_add).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul, map_add]
    ring
  have h_right : HasFDerivAt (fun z : V ↦ W (x + x, z + z))
      ((2 * W (x + x, y + y)) • (P (x, y) + P (x, y))) y := by
    simp only [h_const]
    refine (((hP x y).pow 4).const_mul C).congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, smul_eq_mul]
    ring
  exact smul_right_injective _ (mul_ne_zero two_ne_zero (W_ne _)) (h_left.unique h_right)

/-- Let `W` be entire on `V × V` without zero, and let `y ↦ W (2x, 2y) / W (x, y) ^ 4` be periodic
for the lattice `L`. Then the logarithmic derivative of `W` in the second variable is linear. -/
private lemma exists_linear_logDeriv_of_periodic :
    ∃ T : V × V →L[ℂ] V →L[ℂ] ℂ,
      ∀ x y : V, HasFDerivAt (fun z : V ↦ W (x, z)) (W (x, y) • T (x, y)) y := by
  let P (u : V × V) : V →L[ℂ] ℂ := (W u)⁻¹ • fderiv ℂ W u ∘L .inr ℂ V V
  have hP (x y : V) : HasFDerivAt (fun z : V ↦ W (x, z)) (W (x, y) • P (x, y)) y := by
    rw [smul_inv_smul₀ (W_ne _)]
    exact (W_an _).differentiableAt.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  have P_double : ∀ u : V × V, P (u + u) = P u + P u := fun ⟨x, y⟩ ↦ by
    obtain ⟨C, h_const⟩ := exists_double_eq_mul_pow_of_periodic W_ne W_an h_per x
    exact logDeriv_add_self_of_double_eq_mul_pow W_ne hP h_const
  -- A map that is differentiable at `0` and commutes with doubling is linear.
  have hP_diff : DifferentiableAt ℂ P 0 :=
    ((W_an 0).differentiableAt.inv (W_ne 0)).smul
      ((W_an 0).fderiv.differentiableAt.clm_comp (differentiableAt_const _))
  have P_lin : P = fderiv ℂ P 0 :=
    hP_diff.eq_fderiv_of_comp_smul_eq_smul (a := (2 : ℂ)) (by norm_num)
      fun u ↦ by rw [two_smul, two_smul, P_double]
  exact ⟨fderiv ℂ P 0, fun x y ↦ by rw [← P_lin]; exact hP x y⟩

end PeriodicDoubling

end New

/-- Let `W` have no zero and a linear logarithmic derivative `T` in the second variable. A function
`g` without zero, differentiable at `0`, with
`g (x + y) * g (x - y) * W (l + x, y) = g x ^ 2 * W (x, y)` has constant logarithmic derivative. -/
private lemma New.exists_const_logDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : V × V → ℂ} {T : V × V →L[ℂ] V →L[ℂ] ℂ} {g : V → ℂ} {l : V} (W_ne : ∀ u : V × V, W u ≠ 0)
    (hT : ∀ x y : V, HasFDerivAt (fun z : V ↦ W (x, z)) (W (x, y) • T (x, y)) y)
    (g_ne : ∀ z : V, g z ≠ 0) (g_diff : DifferentiableAt ℂ g 0)
    (h_eq : ∀ x y : V, g (x + y) * g (x - y) * W (l + x, y) = g x ^ 2 * W (x, y)) :
    ∃ a : V →L[ℂ] ℂ, ∀ z : V, HasFDerivAt g (g z • a) z := by
  refine ⟨(g 0)⁻¹ • fderiv ℂ g 0 - T (l, 0), fun z ↦ ?_⟩
  -- Write `z = x + x` and differentiate `y ↦ g (x + y)` at `y = x`: the logarithmic derivative is
  -- `T (x, x) - T (l + x, x) + g' 0 / g 0`.
  obtain ⟨x, rfl⟩ : ∃ x : V, z = x + x :=
    ⟨(2⁻¹ : ℂ) • z, by rw [← two_smul ℂ, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]⟩
  refine (hasFDerivAt_comp_add_left x).1 ?_
  have g_add (y : V) : g (x + y) = g x ^ 2 * (W (x, y) * (W (l + x, y) * g (x - y))⁻¹) := by
    field_simp [W_ne, g_ne]
    linear_combination h_eq x y
  have g_sub : HasFDerivAt (fun y : V ↦ g (x - y)) (-fderiv ℂ g 0) x := by
    have g_zero : HasFDerivAt g (fderiv ℂ g 0) (x - x) := by
      simpa only [sub_self] using g_diff.hasFDerivAt
    exact (g_zero.comp x ((hasFDerivAt_id x).const_sub x)).congr_fderiv
      ((ContinuousLinearMap.comp_neg _ _).trans (by rw [ContinuousLinearMap.comp_id]))
  have T_add : T (l + x, x) = T (l, 0) + T (x, x) := by rw [← map_add, Prod.mk_add_mk, zero_add]
  have h_inv := (hasDerivAt_inv (mul_ne_zero (W_ne _) (g_ne _))).comp_hasFDerivAt x
    ((hT (l + x) x).mul g_sub)
  simp only [g_add]
  refine (((hT x x).mul h_inv).const_mul (g x ^ 2)).congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, sub_apply, neg_apply, Function.comp_apply, Pi.mul_apply,
    smul_eq_mul, T_add, sub_self]
  have := W_ne (l + x, x)
  have := g_ne 0
  field_simp
  ring

/-- Let `V` be a finite-dimensional complex space, `L` a `ℤ`-submodule of `V`, `q` a bilinear form
and `B` a real-complex form on `V`. Let `σ : V → ℂ` have no zero, satisfy
`σ (2l) = σ l ^ 4 * exp (q l l)` for `l ∈ L`, and satisfy
`σ (z + l) = σ z * exp (B l z) * σ l / σ 0` for all `l ∈ L` and `z : V`. Then
`σ l ^ 4 = exp (B l l) ^ 2 * σ 0 ^ 4` for `l ∈ L`. -/
private lemma New.pow_four_eq_mul_of_double_eq {V : Type*} [FinComplexSpace V]
    {L : Submodule ℤ V} {σ : V → ℂ} {q : V →L[ℂ] V →L[ℂ] ℂ} {B : RealComplexForm V}
    (σ_ne : ∀ z : V, σ z ≠ 0) (σ_double : ∀ l ∈ L, σ (l + l) = σ l ^ 4 * exp (q l l))
    (σ_add : ∀ l ∈ L, ∀ z : V, σ (z + l) = σ z * exp (B l z) * σ l / σ 0) {l : V} (hl : l ∈ L) :
    σ l ^ 4 = exp (B l l) ^ 2 * σ 0 ^ 4 := by
  -- Compare the two formulas for `σ (2m)` at `m = 0`, `2l` and `l`, and eliminate `exp (q l l)`.
  have h_sq (m : V) (hm : m ∈ L) : σ m ^ 2 * σ 0 * exp (q m m) = exp (B m m) := by
    have h_two : σ m ^ 4 * exp (q m m) = σ m * exp (B m m) * σ m / σ 0 :=
      (σ_double m hm).symm.trans (σ_add m hm m)
    field_simp [σ_ne] at h_two
    linear_combination h_two
  have h_zero : σ 0 ^ 3 = 1 := by
    have h := h_sq 0 L.zero_mem
    simp only [map_zero, exp_zero, mul_one] at h
    linear_combination h
  have h_double : σ l ^ 8 * σ 0 * exp (q l l) ^ 6 = exp (B l l) ^ 4 := by
    have h_sq_double := h_sq (l + l) (L.add_mem hl hl)
    simp only [σ_double l hl, map_add, _root_.add_apply, exp_add] at h_sq_double
    linear_combination h_sq_double
  refine mul_right_cancel₀ (pow_ne_zero 4 (exp_ne_zero (B l l))) ?_
  calc σ l ^ 4 * exp (B l l) ^ 4
      = σ l ^ 4 * (σ l ^ 8 * σ 0 * exp (q l l) ^ 6) * (σ 0 ^ 3) ^ 3 := by
        rw [h_double, h_zero, one_pow, mul_one]
    _ = (σ l ^ 2 * σ 0 * exp (q l l)) ^ 6 * σ 0 ^ 4 := by ring
    _ = exp (B l l) ^ 2 * σ 0 ^ 4 * exp (B l l) ^ 4 := by
        rw [h_sq l hl]
        ring

/-- Let `σ` have no zero, satisfy `σ (2l) = σ l ^ 4 * exp (q l l)` on `L` for a bilinear form `q`,
and have the factor of automorphy `exp (B l z) * σ l / σ 0`, with `Re B` symmetric. Then `B` and
`l ↦ σ l / σ 0 / exp (B l l / 2)` are Appell–Humbert data. -/
private lemma New.isAppellHumbert_of_double_eq {V : Type*} [FinComplexSpace V] {L : Submodule ℤ V}
    {σ : V → ℂ} {q : V →L[ℂ] V →L[ℂ] ℂ} {B : RealComplexForm V} (σ_ne : ∀ z : V, σ z ≠ 0)
    (σ_double : ∀ l ∈ L, σ (l + l) = σ l ^ 4 * exp (q l l))
    (σ_add : ∀ l ∈ L, ∀ z : V, σ (z + l) = σ z * exp (B l z) * σ l / σ 0)
    (hB_symm : ∀ u v : V, (B u v).re = (B v u).re) :
    IsAppellHumbert (L := L) B fun l : V ↦ σ l / σ 0 / exp (B l l / 2) := by
  have exp_half (z : ℂ) : exp z = exp (z / 2) ^ 2 := by rw [sq, ← exp_add, add_halves]
  refine ⟨hB_symm, fun l hl ↦ ?_, fun l _ m hm ↦ ?_⟩
  · have h_four : σ l ^ 4 = exp (B l l) ^ 2 * σ 0 ^ 4 :=
      New.pow_four_eq_mul_of_double_eq σ_ne σ_double σ_add hl
    refine norm_eq_one_of_pow_eq_one ?_ four_ne_zero
    rw [div_pow, div_pow, h_four, exp_half (B l l)]
    field_simp [σ_ne]
  · have h_form : Real.pi * I * B.riemannForm m l = (B m l - B l m) / 2 := by
      apply Complex.ext
      · simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, zero_mul,
          sub_re, div_ofNat_re, hB_symm m l, zero_div]
      · simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, sub_im,
          div_ofNat_im, riemannForm_def]
        rw [zero_add, mul_comm 2 Real.pi, ← mul_div_assoc, mul_div_mul_left _ _ Real.pi_ne_zero]
    rw [h_form, σ_add m hm l, exp_half (B m l)]
    simp only [map_add, _root_.add_apply, add_div, sub_div, exp_add, exp_sub]
    field_simp [σ_ne]

/-- If theta functions of type (B, χ) are homogeneous coordinates of a projective embedding of a
uniformised group, then the Riemann form of B is positive. -/
private lemma New.Uniformisation.isPosRiemann_of_hasThetaCoords
    {A : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))} [AddObj A] {ι V : Type}
    [FinComplexSpace V] (u : Uniformisation (O := ℂ) A V) {N : LineBundle A.left ι}
    (hN : IsProjEmbedding (ι := ι) N A.hom) {B : ThetaTori.LatticeForm u.lattice} {χ : V → ℂ}
    {θ : V → ι → ℂ} (h_theta : HasThetaCoords u.lattice (atGeneric u.expMap) N B χ θ) :
    IsPosRiemann B := by
  refine ⟨fun v hv ↦ not_le.1 fun h_le ↦ hv ?_⟩
  -- If the Riemann form is not positive at `v`, then `θ (t • v)` is a multiple of `θ 0`. As `N`
  -- separates points, `u.expMap` is constant on the line through `v`, so `v = 0`.
  have h_line (t : ℂ) : u.expMap (t • v) = u.expMap 0 := by
    have h_mult : θ (t • v) = (t * t * B v v / 2).exp • θ 0 := funext fun j ↦
      h_theta.isAppellHumbert.apply_smul_of_nonpos (hf := h_theta.mem_thetaSpace j) v h_le t
    exact OverMorphism.ext (hN.eq_of_isHomogeneousCoords
      ((u.expMap (t • v)).w.trans (u.expMap 0).w.symm)
      (by simpa only [h_mult, atGeneric_eq] using h_theta.hasFieldCoords (t • v))
      ((h_theta.hasFieldCoords 0).smul (exp_ne_zero _).isUnit) (N.exists_landsIn _))
  exact ContinuousLinearMap.toSpanSingleton_inj.1
    (u.linear_ext fun t : ℂ ↦ by
      rw [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_zero]
      exact h_line t)

/-- If `σ` has no zero, `σ * Φ z` is analytic at every `z`, `Φ z z = 1` with `Φ z` nonzero near
`z`, and `C x y * Φ (a - b) (x - y) * Φ (a + b) (x + y) / (Φ a x * Φ b y) ^ 2` is analytic at
`(a, b)`, then `(x, y) ↦ (σ x * σ y) ^ 2 * C x y / σ (x - y) / σ (x + y)` is analytic at
`(a, b)`. -/
private lemma New.analyticAt_parallelogram_div {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Φ C : V → V → ℂ} {σ : V → ℂ} (Φ_self : ∀ z : V, Φ z z = 1)
    (Φ_ne : ∀ z : V, ∀ᶠ w : V in nhds z, Φ z w ≠ 0) (σ_ne : ∀ z : V, σ z ≠ 0)
    (σ_an : ∀ z : V, AnalyticAt ℂ (fun w : V ↦ σ w * Φ z w) z) {a b : V}
    (C_an : AnalyticAt ℂ (fun ((x, y) : V × V) ↦
      C x y * Φ (a - b) (x - y) * Φ (a + b) (x + y) / (Φ a x * Φ b y) ^ 2) (a, b)) :
    AnalyticAt ℂ
      (fun ((x, y) : V × V) ↦ (σ x * σ y) ^ 2 * C x y / σ (x - y) / σ (x + y)) (a, b) := by
  -- The function is that of `C_an` times `(σ * Φ)²` at `x` and `y`, divided by `σ * Φ` at `x - y`
  -- and `x + y`: the factors `Φ`, which are not zero near `(a, b)`, cancel.
  have h_num : AnalyticAt ℂ
      (fun (x, y) ↦ (σ x * Φ a x * (σ y * Φ b y)) ^ 2) (a, b) :=
    (((σ_an a).comp_of_eq analyticAt_fst rfl).mul ((σ_an b).comp_of_eq analyticAt_snd rfl)).pow 2
  have h_den : AnalyticAt ℂ (fun (x, y) ↦ σ (x - y) * Φ (a - b) (x - y) *
      (σ (x + y) * Φ (a + b) (x + y))) (a, b) :=
    ((σ_an (a - b)).comp_of_eq (analyticAt_fst.sub analyticAt_snd) rfl).mul
      ((σ_an (a + b)).comp_of_eq (analyticAt_fst.add analyticAt_snd) rfl)
  refine ((C_an.mul h_num).div h_den (by
    dsimp only; rw [Φ_self, Φ_self, mul_one, mul_one]; exact mul_ne_zero (σ_ne _) (σ_ne _))).congr
    ?_
  filter_upwards [continuous_fst.continuousAt.eventually (Φ_ne a),
    continuous_snd.continuousAt.eventually (Φ_ne b),
    (continuous_fst.sub continuous_snd).continuousAt.eventually (Φ_ne (a - b)),
    (continuous_fst.add continuous_snd).continuousAt.eventually (Φ_ne (a + b))]
    with ⟨x, y⟩ hx hy hsub hadd
  dsimp only [Pi.div_apply, Pi.mul_apply]
  dsimp only [Pi.sub_apply, Pi.add_apply] at hx hy hsub hadd
  rw [show (σ x * Φ a x * (σ y * Φ b y)) ^ 2 =
      (σ x * σ y) ^ 2 * (Φ a x * Φ b y) ^ 2 by ring,
    div_mul_eq_mul_div, ← mul_assoc,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (mul_ne_zero hx hy)),
    show σ (x - y) * Φ (a - b) (x - y) * (σ (x + y) * Φ (a + b) (x + y)) =
      (σ (x - y) * σ (x + y)) * (Φ (a - b) (x - y) * Φ (a + b) (x + y)) by ring,
    show C x y * Φ (a - b) (x - y) * Φ (a + b) (x + y) * (σ x * σ y) ^ 2 =
      ((σ x * σ y) ^ 2 * C x y) *
        (Φ (a - b) (x - y) * Φ (a + b) (x + y)) by ring,
    mul_div_mul_right _ _ (mul_ne_zero hsub hadd), div_div]

/-- Let `e : V → G` be additive and zero on the lattice `L`. Let `Φ x x = 1`, with `Φ (e z) ∘ e`
nonzero near `z`. Let `C` have no zero, and let `C (e x) (e y)`, times `Φ` at `x - y` and `x + y`
over `Φ²` at `x` and `y`, be analytic at each `(a, b)`. If `σ` has no zero, `σ * Φ (e z) ∘ e` is
analytic at each `z`, and `σ (2z) = σ z ^ 4 * (exp (q z z) * C (e z) (e z))` for a continuous
bilinear form `q`, then for every `l ∈ L`, `w ↦ σ (l + w) / σ w` has constant logarithmic
derivative. -/
private lemma New.exists_const_logDeriv_of_double_eq {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} [IsFullRankLattice L] {G : Type*} [AddGroup G] {e : V →+ G}
    (hL : ∀ l ∈ L, e l = 0) {Φ C : G → G → ℂ} (Φ_self : ∀ x : G, Φ x x = 1)
    (Φ_ne : ∀ z : V, ∀ᶠ w : V in nhds z, Φ (e z) (e w) ≠ 0) (C_ne : ∀ x y : G, C x y ≠ 0)
    (C_an : ∀ a b : V, AnalyticAt ℂ (fun ((x, y) : V × V) ↦
      C (e x) (e y) * Φ (e (a - b)) (e (x - y)) * Φ (e (a + b)) (e (x + y)) /
        (Φ (e a) (e x) * Φ (e b) (e y)) ^ 2) (a, b))
    {σ : V → ℂ} {q : V →L[ℂ] V →L[ℂ] ℂ} (σ_ne : ∀ z : V, σ z ≠ 0)
    (σ_an : ∀ z : V, AnalyticAt ℂ (fun w : V ↦ σ w * Φ (e z) (e w)) z)
    (σ_double : ∀ z : V, σ (z + z) = σ z ^ 4 * (exp (q z z) * C (e z) (e z))) :
    ∀ l : L, ∃ a : V →L[ℂ] ℂ, ∀ z : V,
      HasFDerivAt (fun w : V ↦ σ (l + w) / σ w) ((σ (l + z) / σ z) • a) z := by
  -- `W` compares `C` with the trivialisation given by `σ`; it is entire and has no zero.
  let W : V × V → ℂ := fun (x, y) ↦ (σ x * σ y) ^ 2 * C (e x) (e y) / σ (x - y) / σ (x + y)
  have W_ne (u : V × V) : W u ≠ 0 :=
    div_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (σ_ne _) (σ_ne _)))
      (C_ne _ _)) (σ_ne _)) (σ_ne _)
  have W_an : ∀ u : V × V, AnalyticAt ℂ W u := fun ⟨a, b⟩ ↦
    analyticAt_parallelogram_div (Φ := fun z w : V ↦ Φ (e z) (e w))
      (C := fun x y ↦ C (e x) (e y)) (fun _ ↦ Φ_self _) Φ_ne σ_ne σ_an (C_an a b)
  -- By `σ_double` and the parallelogram identity for `q`, the quotient `W (2x, 2y) / W (x, y) ^ 4`
  -- depends only on `e x` and `e y`.
  obtain ⟨T, hT⟩ : ∃ T : V × V →L[ℂ] V →L[ℂ] ℂ,
      ∀ x y : V, HasFDerivAt (fun z : V ↦ W (x, z)) (W (x, y) • T (x, y)) y := by
    have h_ratio (x z : V) :
        W (x + x, z + z) / W (x, z) ^ 4 =
          (C (e x) (e x) * C (e z) (e z)) ^ 2 * C (e (x + x)) (e (z + z)) /
            (C (e x) (e z) ^ 4 * C (e (x - z)) (e (x - z)) * C (e (x + z)) (e (x + z))) := by
      dsimp only [W]
      rw [add_sub_add_comm, add_add_add_comm, σ_double x, σ_double z, σ_double (x - z),
        σ_double (x + z)]
      have hq : exp (q x x) ^ 2 * exp (q z z) ^ 2 =
          exp (q (x - z) (x - z)) * exp (q (x + z) (x + z)) := by
        rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add]
        congr 1
        simp only [map_sub, map_add, sub_apply, add_apply, Nat.cast_ofNat]
        ring
      rw [show (σ x ^ 4 * (exp (q x x) * C (e x) (e x)) *
            (σ z ^ 4 * (exp (q z z) * C (e z) (e z)))) ^ 2 =
          (σ x * σ z) ^ 8 * (C (e x) (e x) * C (e z) (e z)) ^ 2 *
            (exp (q x x) ^ 2 * exp (q z z) ^ 2) by ring, hq]
      have := σ_ne x; have := σ_ne z; have := σ_ne (x - z); have := σ_ne (x + z)
      have := C_ne (e x) (e z); have := C_ne (e (x - z)) (e (x - z))
      have := C_ne (e (x + z)) (e (x + z))
      have := exp_ne_zero (q (x - z) (x - z)); have := exp_ne_zero (q (x + z) (x + z))
      field_simp
    refine exists_linear_logDeriv_of_periodic (L := L) W_ne W_an fun x y l hl ↦ ?_
    rw [h_ratio x (y + l), h_ratio x y]
    simp only [map_add, map_sub, hL l hl, add_zero]
  intro l
  obtain ⟨l, hl⟩ := l
  -- The factors `Φ` cancel in the quotient, so it is analytic.
  have h_an : AnalyticAt ℂ (fun w : V ↦ σ (l + w) / σ w) 0 :=
    (((σ_an (l + 0)).comp (analyticAt_const.add analyticAt_id)).div (σ_an 0)
      (by rw [Φ_self, mul_one]; exact σ_ne 0)).congr
      ((Φ_ne 0).mono fun w hw ↦ by
        dsimp only [Function.comp_def, Pi.div_apply]
        rw [map_add e l 0, map_add e l w, hL l hl, zero_add, zero_add]
        exact mul_div_mul_right _ _ hw)
  refine exists_const_logDeriv (l := l) W_ne hT (fun z ↦ div_ne_zero (σ_ne _) (σ_ne _))
    h_an.differentiableAt fun x y ↦ ?_
  dsimp only [W]
  rw [add_assoc l x y, add_sub_assoc l x y, map_add e l x, hL l hl, zero_add]
  have := σ_ne x; have := σ_ne (x + y); have := σ_ne (x - y)
  have := σ_ne (l + (x + y)); have := σ_ne (l + (x - y))
  field_simp

/-- Let `e : V → G` be additive and zero on the lattice `L`. Let `Φ x x = 1`, with `Φ (e z) ∘ e` not
zero near `z` and `(Φ (e 0) / Φ (e z)) ∘ e` analytic at `z`. Let `C` have no zero, with `C 0 0 = 1`,
and let `C (e x) (e y)`, times `Φ` at `x - y` and `x + y` over `Φ²` at `x` and `y`, be analytic at
each `(a, b)`. Then some `σ` without zero, with `σ * Φ (e z) ∘ e` analytic at `z`, has a factor
of automorphy given by Appell–Humbert data. -/
private lemma New.exists_isAppellHumbert_of_analyticAt {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} [IsFullRankLattice L] {G : Type*} [AddGroup G] {e : V →+ G}
    (hL : ∀ l ∈ L, e l = 0) {Φ C : G → G → ℂ} (Φ_self : ∀ x : G, Φ x x = 1)
    (Φ_ne : ∀ z : V, ∀ᶠ w : V in nhds z, Φ (e z) (e w) ≠ 0)
    (Φ_an : ∀ z : V, AnalyticAt ℂ (fun w : V ↦ Φ (e 0) (e w) / Φ (e z) (e w)) z)
    (C_zero : C 0 0 = 1) (C_ne : ∀ x y : G, C x y ≠ 0)
    (C_an : ∀ a b : V, AnalyticAt ℂ (fun ((x, y) : V × V) ↦
      C (e x) (e y) * Φ (e (a - b)) (e (x - y)) * Φ (e (a + b)) (e (x + y)) /
        (Φ (e a) (e x) * Φ (e b) (e y)) ^ 2) (a, b)) :
    ∃ (σ : V → ℂ) (B : RealComplexForm V),
      (∀ z : V, σ z ≠ 0) ∧
      (∀ z : V, AnalyticAt ℂ (fun w : V ↦ σ w * Φ (e z) (e w)) z) ∧
      (∀ l ∈ L, ∀ z : V, σ (z + l) = σ z * exp (B l z) * σ l / σ 0) ∧
      IsAppellHumbert (L := L) B fun l : V ↦ σ l / σ 0 / exp (B l l / 2) := by
  -- The diagonal of `C_an` gives `σ`, a solution of the doubling equation.
  obtain ⟨σ, q, σ_ne, σ_an, σ_double⟩ : ∃ (σ : V → ℂ) (q : V →L[ℂ] V →L[ℂ] ℂ),
      (∀ z : V, σ z ≠ 0) ∧ (∀ z : V, AnalyticAt ℂ (fun w : V ↦ σ w * Φ (e z) (e w)) z) ∧
      ∀ z : V, σ (z + z) = σ z ^ 4 * (exp (q z z) * C (e z) (e z)) := by
    obtain ⟨σ, q, σ_an, σ_ne, σ_double⟩ :=
      TauCeti.exists_forall_analyticAt_mul_comp_smul_eq_pow_mul
        (Φ := fun z w : V ↦ Φ (e z) (e w)) (c := fun z ↦ C (e z) (e z))
        (a := 2) (k := 2) (d := 4) Φ_ne Φ_an (fun _ ↦ C_ne _ _) (fun a ↦ by
          refine ((C_an a a).comp₂ analyticAt_id analyticAt_id).congr (.of_forall fun x ↦ ?_)
          simp only [id, sub_self, map_zero, Φ_self, two_smul]
          ring) (by norm_num) (by norm_num)
    -- Curry the degree-2 multilinear form `q` into a continuous bilinear form `b`.
    let b : V →L[ℂ] V →L[ℂ] ℂ := continuousMultilinearCurryFin1 ℂ V _ q.curryRight
    have hb (z : V) : b z z = q fun _ ↦ z := by
      rw [continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryRight_apply]
      congr 1
      ext i
      fin_cases i <;> rfl
    refine ⟨σ, b, σ_ne, σ_an, fun z ↦ ?_⟩
    rw [hb, mul_comm (exp _), ← two_smul ℂ z]
    exact σ_double z
  -- The factor of automorphy `σ (l + ·) / σ` has constant logarithmic derivative.
  have h_log (l : L) : ∃ a : V →L[ℂ] ℂ, ∀ z : V,
      HasFDerivAt (fun w : V ↦ σ (l + w) / σ w) ((σ (l + z) / σ z) • a) z :=
    exists_const_logDeriv_of_double_eq hL Φ_self Φ_ne C_ne C_an σ_ne σ_an σ_double l
  obtain ⟨B, σ_add, hB_symm⟩ :=
    TauCeti.exists_factor_of_automorphy (L := L) σ_ne h_log
  have σ_double_mem (l : V) (hl : l ∈ L) : σ (l + l) = σ l ^ 4 * exp (q l l) := by
    rw [σ_double, hL l hl, C_zero, mul_one]
  exact ⟨σ, B, σ_ne, σ_an, σ_add, isAppellHumbert_of_double_eq σ_ne σ_double_mem σ_add hB_symm⟩

/-- Change of chart from `J y` to `J x` for a line bundle `N` at a complex point `y`. -/
private abbrev New.chartTransition {A : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    {ι : Type} (N : LineBundle A.left ι) (J : ComplexPoint A → ι) (x y : ComplexPoint A) : ℂ :=
  N.transition (J y) (J x) (.of ℂ) y.1

/-- Given a line bundle `N` embedding a complex group scheme `A` whose Picard class satisfies the
parallelogram law, a holomorphic homomorphism `e : V →+ ComplexPoint A`, and a choice of charts
`J x` of `N` at each point `x`, trivialising the parallelogram bundle on `A × A` produces a
nowhere-vanishing factor `C` with `C 0 0 = 1` whose ratio against the transition functions
`New.chartTransition N J` is analytic at every `(a, b) : V × V`. -/
private lemma New.exists_analyticAt_parallelogram_of_parallelogramLaw
    {A : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))} [AddObj A] {ι V : Type} [Finite ι]
    [FinComplexSpace V] {e : V →+ ComplexPoint A}
    (h_hol : ∀ z : V, HolomorphicAt (fun x : V ↦ (e x).1) z)
    {N : LineBundle A.left ι} (hN : IsProjEmbedding (ι := ι) N A.hom)
    (h_par : N.picClass.ParallelogramLaw)
    {J : ComplexPoint A → ι} (hJ : ∀ x : ComplexPoint A, LandsIn x.1 (N.opens (J x))) :
    ∃ C : ComplexPoint A → ComplexPoint A → ℂ,
      C 0 0 = 1 ∧ (∀ x y : ComplexPoint A, C x y ≠ 0) ∧
      ∀ a b : V, AnalyticAt ℂ (fun ((x, y) : V × V) ↦
        C (e x) (e y) * chartTransition N J (e (a - b)) (e (x - y)) *
          chartTransition N J (e (a + b)) (e (x + y)) /
          (chartTransition N J (e a) (e x) * chartTransition N J (e b) (e y)) ^ 2) (a, b) := by
  -- `X = (p^* N ⊗ s^* N)² ⊗ ((p + s)^* N ⊗ (p - s)^* N)⁻¹` for the two projections `p`, `s`; by the
  -- parallelogram law it has a frame `w`, a section without zero.
  let p := fst A A
  let s := snd A A
  let X := (((N.pull p.1).mul (N.pull s.1)).pow 2).mul
    ((N.pull (p + s).1).mul (N.pull (p - s).1)).inv
  obtain ⟨w, hw⟩ : ∃ w, X.IsFrame w := picClass_eq_iff.1 (by simpa using! (h_par p s).symm)
  have hp_comp (x y : ComplexPoint A) : (lift x y).1 ≫ p.1 = x.1 := by rw [← comp_left, lift_fst]
  have hs_comp (x y : ComplexPoint A) : (lift x y).1 ≫ s.1 = y.1 := by rw [← comp_left, lift_snd]
  have hadd_comp (x y : ComplexPoint A) : (lift x y).1 ≫ (p + s).1 = (x + y).1 := by
    rw [← comp_left, AddMonObj.comp_add, lift_fst, lift_snd]
  have hsub_comp (x y : ComplexPoint A) : (lift x y).1 ≫ (p - s).1 = (x - y).1 := by
    rw [← comp_left, AddGrpObj.comp_sub, lift_fst, lift_snd]
  have h_in {x y : ComplexPoint A} :
      LandsIn (lift x y).1 (X.opens (fun _ ↦ (J x, J y), J (x + y), J (x - y))) :=
    landsIn_inf.2 ⟨(landsIn_iInf _).2 fun _ ↦ landsIn_inf.2
      ⟨landsIn_preimage.2 (hp_comp x y ▸ hJ x), landsIn_preimage.2 (hs_comp x y ▸ hJ y)⟩,
      landsIn_inf.2 ⟨landsIn_preimage.2 (hadd_comp x y ▸ hJ (x + y)),
        landsIn_preimage.2 (hsub_comp x y ▸ hJ (x - y))⟩⟩
  let Φ := chartTransition N J
  -- `C x y` is the value of the frame at `(x, y)`; in the fixed charts at `(a, b)` it is analytic.
  choose C hC using fun x y : ComplexPoint A ↦ hw.2 _ _ _ (h_in (x := x) (y := y))
  have h_inv {u v : ComplexPoint A} (hv : LandsIn v.1 (N.opens (J u))) :
      N.transition (J u) (J v) (.of ℂ) v.1 = (Φ u v)⁻¹ :=
    eq_inv_of_mul_eq_one_right
      ((N.transition_trans (J v) (J u) (J v) (.of ℂ) v.1 (hJ v) hv (hJ v)).trans
        (N.transition_self (J v) (.of ℂ) v.1 (hJ v)))
  refine ⟨fun x y ↦ C x y / C 0 0, div_self (C 0 0).ne_zero,
    fun x y ↦ div_ne_zero (C x y).ne_zero (C 0 0).ne_zero, fun a b ↦ ?_⟩
  have h_pair : HolomorphicAt (fun u : V × V ↦ (lift (e u.1) (e u.2)).1) (a, b) :=
    ((h_hol _).comp analyticAt_fst).lift hN ((h_hol _).comp analyticAt_snd)
  obtain ⟨h_near, h_an⟩ := h_pair (hw.1.1 _) h_in
  refine (h_an.div_const (c := C 0 0)).congr (h_near.mono fun z hz ↦ ?_)
  refine (congrArg (· / (C 0 0 : ℂ)) (hw.1.2 _ _ _ _ hz h_in)).trans ?_
  -- the change of charts for `X` is the stated quotient of the changes of charts `Φ` for `N`
  have hz1 : LandsIn (e z.1).1 (N.opens (J (e a))) :=
    hp_comp _ _ ▸ landsIn_preimage.1 (landsIn_inf.1 ((landsIn_iInf _).1 (landsIn_inf.1 hz).1 0)).1
  have hz2 : LandsIn (e z.2).1 (N.opens (J (e b))) :=
    hs_comp _ _ ▸ landsIn_preimage.1 (landsIn_inf.1 ((landsIn_iInf _).1 (landsIn_inf.1 hz).1 0)).2
  simp only [X, mul_transition, pow, pi_transition, Fin.prod_univ_two]
  change (((N.transition (J (e a)) (J (e z.1)) (.of ℂ) ((lift (e z.1) (e z.2)).1 ≫ p.1) *
      N.transition (J (e b)) (J (e z.2)) (.of ℂ) ((lift (e z.1) (e z.2)).1 ≫ s.1)) *
      (N.transition (J (e a)) (J (e z.1)) (.of ℂ) ((lift (e z.1) (e z.2)).1 ≫ p.1) *
      N.transition (J (e b)) (J (e z.2)) (.of ℂ) ((lift (e z.1) (e z.2)).1 ≫ s.1)) *
      (N.transition (J (e z.1 + e z.2)) (J (e a + e b)) (.of ℂ)
        ((lift (e z.1) (e z.2)).1 ≫ (p + s).1) *
      N.transition (J (e z.1 - e z.2)) (J (e a - e b)) (.of ℂ)
        ((lift (e z.1) (e z.2)).1 ≫ (p - s).1))) *
      w (fun _ ↦ (J (e z.1), J (e z.2)), J (e z.1 + e z.2), J (e z.1 - e z.2)) (.of ℂ)
        (lift (e z.1) (e z.2)).1) / C 0 0 = _
  rw [hp_comp, hs_comp, hadd_comp, hsub_comp, h_inv hz1, h_inv hz2, ← hC]
  change (((Φ (e a) (e z.1))⁻¹ * (Φ (e b) (e z.2))⁻¹) *
      ((Φ (e a) (e z.1))⁻¹ * (Φ (e b) (e z.2))⁻¹) *
      (Φ (e a + e b) (e z.1 + e z.2) * Φ (e a - e b) (e z.1 - e z.2)) *
      (C (e z.1) (e z.2) : ℂ)) / C 0 0 = _
  rw [← map_add e a b, ← map_add e z.1 z.2, ← map_sub e a b, ← map_sub e z.1 z.2]
  simp only [div_eq_mul_inv]
  ring

/-- The existence half of the Appell–Humbert theorem. Let e : V → A(ℂ) be a uniformisation with
kernel L, and N a linear system that embeds A, whose class satisfies the parallelogram law
`New.Pic.ParallelogramLaw`. Then there are Appell–Humbert data (L, B, χ) with positive Riemann form
and theta functions θ_i of type (B, χ) such that θ(z) is a vector of homogeneous coordinates of e(z)
for N, for all z in V.

This is a special case of [Milne, *Complex Multiplication*
(Chapter II, §6, proof of Proposition 6.1 (Theorem of Appell-Humbert), p. 47)][milne2020]. -/
lemma New.Uniformisation.appell_humbert {A : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    [AddObj A] {ι V : Type} [Finite ι] [FinComplexSpace V] (u : Uniformisation (O := ℂ) A V)
    {N : LineBundle A.left ι} (hN : IsProjEmbedding (ι := ι) N A.hom)
    (h_par : N.picClass.ParallelogramLaw) :
    ∃ (B : ThetaTori.LatticeForm u.lattice) (χ : V → ℂ) (θ : V → ι → ℂ),
      HasThetaCoords u.lattice (atGeneric u.expMap) N B χ θ ∧ IsPosRiemann B := by
  -- The parallelogram law trivialises a bundle `X` on `A × A`, with values `C`. From it we build
  -- a trivialisation `σ` of the pullback of `N` to `V` whose factor of automorphy is given by
  -- Appell–Humbert data, and let `θ z` be `σ z` times the homogeneous coordinates of `e z` in the
  -- chart `J (e z)`. Positivity of the Riemann form follows for any theta coordinates.
  suffices h_coords : ∃ (B : ThetaTori.LatticeForm u.lattice) (χ : V → ℂ) (θ : V → ι → ℂ),
      HasThetaCoords u.lattice (atGeneric u.expMap) N B χ θ by
    obtain ⟨B, χ, θ, h_theta⟩ := h_coords
    exact ⟨B, χ, θ, h_theta, u.isPosRiemann_of_hasThetaCoords hN h_theta⟩
  obtain ⟨e, L, -, hL, h_imm, -⟩ := u
  dsimp at h_imm ⊢
  replace hL : ∀ l ∈ L, e l = 0 := fun l ↦ (hL l).1
  have h_hol (z : V) : HolomorphicAt (fun x : V ↦ (e x).1) z := (h_imm z).1
  -- A chart `J x` of `N` at each point; `Φ x y` changes from the chart at `y` to the chart at `x`.
  have h_cover (x : ComplexPoint A) : ∃ i : ι, LandsIn x.1 (N.opens i) := N.exists_landsIn x.1
  choose J hJ using h_cover
  have h_lifts {x : ComplexPoint A} :
      N.IsHomogeneousCoords x.1 fun j ↦ N.transition (J x) j (.of ℂ) x.1 :=
    hN.isLinearSystem.isHomogeneousCoords_transition (hJ x)
  let Φ := chartTransition N J
  have Φ_self (x : ComplexPoint A) : Φ x x = 1 := N.transition_self _ _ _ (hJ _)
  have Φ_ne (z : V) : ∀ᶠ w : V in nhds z, Φ (e z) (e w) ≠ 0 :=
    (h_hol z (isRegularOn_ofSection 0) (hJ _)).1.mono (by simp [Φ, h_lifts _])
  have h_coord (j : ι) (z : V) :
      AnalyticAt ℂ (fun w : V ↦ N.transition (J (e w)) j (.of ℂ) (e w).1 / Φ (e z) (e w)) z :=
    (h_hol z (hN.isLinearSystem.isRegularOn_transition ..) (hJ _)).2.congr
      ((Φ_ne z).mono fun _ h ↦ ((h_lifts _).2 j h.isUnit).trans
        (by dsimp only [Φ, chartTransition]; rw [Ring.inverse_eq_inv', div_eq_mul_inv]))
  -- A normalised frame of the parallelogram bundle on `A × A` gives an analytic factor `C`.
  obtain ⟨C, C_zero, C_ne, C_an⟩ :=
    exists_analyticAt_parallelogram_of_parallelogramLaw h_hol hN h_par hJ
  -- This gives a trivialisation `σ` whose factor of automorphy comes from Appell–Humbert data.
  obtain ⟨σ, B, σ_ne, σ_an, σ_add, h_data⟩ :=
    exists_isAppellHumbert_of_analyticAt hL Φ_self Φ_ne (h_coord (J (e 0))) C_zero C_ne C_an
  let χ (l : V) : ℂ := σ l / σ 0 / exp (B l l / 2)
  let θ (z : V) : ι → ℂ := σ z • fun j ↦ N.transition (J (e z)) j (.of ℂ) (e z).1
  have θ_mem (j : ι) : (θ · j) ∈ RealComplexForm.thetaSpace (L := L) χ B := by
    refine ⟨fun z ↦
        (((σ_an z).mul (h_coord j z)).congr ((Φ_ne z).mono fun w hw ↦ ?_)).differentiableAt,
      fun l hl z ↦ ?_⟩
    · dsimp only [θ, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_div_assoc', mul_right_comm, mul_div_cancel_right₀ _ hw]
    · dsimp only [θ, χ, Pi.smul_apply, smul_eq_mul]
      rw [σ_add l hl z, map_add e z l, hL l hl, add_zero, exp_add, mul_comm (exp (B l z)),
        ← mul_assoc (σ l / σ 0 / _), div_mul_cancel₀ _ (exp_ne_zero (B l l / 2))]
      ring
  exact ⟨B, χ, θ, hN.isLinearSystem, h_data, θ_mem, fun z ↦ h_lifts.smul (σ_ne z).isUnit⟩
