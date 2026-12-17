module

public import New.OneLift.ComparisonOperator.ExchangeData
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Lib.General.Analysis.PackingAndSobolev
import TauCeti.Analysis.HeisenbergModel.Fock.Decay
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Decay of Fock matrix coefficients and sparse theta sums

This file holds the Fock and theta-sum estimates behind the theorem that products span. The
Heisenberg matrix coefficients of a homogeneous Fock vector decay faster than any power. So in a
theta sum over a sparse lattice the term of `0` dominates, and a mean over additive characters
produces such a sum. Bounds for integrals of matrix coefficients of holomorphic discrete series and
the isolation estimate `New.Data.norm_apply_one_le_of_forall_isPeak` are in
`New.OneLift.ComparisonOperator.HolomorphicIsolation`.

## Main definitions and results

* `New.Fock.norm_fockInner_realHeisenbergOp_le`: the decay of the coefficient `⟨v, ϱ(y) ω(σ) v⟩` in
  `y`.
* `New.Rows.firstMinimum_mul_le_hom`: the first minimum of `Hom (S, T)` is bounded below by the
  product of the first minima of `S` and `T`, up to an explicit constant.
* `New.Rows.exists_norm_modKernel_sub_fockInner_le`: for a suitable finite datum `Ψ` modulo `𝔪`, the
  theta kernel at real translates of `(g, h)` differs from a Fock matrix coefficient by a small
  error if the lattice of `Hom (S, T)` has no short vectors.

Notions from other files:
* `New.Fock.fockSpace`: The Fock space: integrable functions c on ℂ^ι with c(x) = ∫ c(y)β(y,x)e(x−y)
  dy, β the Heisenberg bicharacter, e the Gaussian exp(−|x|²/2), under the L¹ norm.
* `New.Fock.fockInner`: The bounded sesquilinear form on the Fock space, conjugate-linear in the
  first variable, (c, c′) ↦ ∫ c̄ c′.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.GInf`: The archimedean unitary group G_∞ for signs s: one copy of the complex unitary group
  U(diag s) for each infinite place of E.
* `New.Space.vecAtPoint`: the adelic vector x⁻¹y of a rational vector y at the point x of a space;
  the lattice `New.Space.baseLattice` consists of the y for which it has integral finite part.
* `New.realCoord`: the Fock coordinates of an adelic vector: its components at the infinite places
  τ, times √(2π Im τ(j)), with j the element fixed by the Weil data.

## Relation to the literature

See `New.OneLift.ComparisonOperator.ProductsSpan` for related work. See
`Lib.Weil.DualPair.ThetaLiftConvergence` and `Lib.Adelic.Reduction.FiniteVolume` for sources.
-/

@[expose] public section

/-!
## Decay of Heisenberg matrix coefficients of homogeneous Fock vectors

One estimate, `New.Fock.norm_fockInner_realHeisenbergOp_le`: for a homogeneous polynomial P and v =
v_P in the Fock space, the coefficient ⟨v, ϱ(y)ω(σ)v⟩ decays faster than any power of |y|, with
explicit constants and polynomial growth in ‖σ‖. Here ϱ = `New.Fock.realHeisenbergOp` is the
Heisenberg action, ω = `New.Fock.realWeil` the Weil representation of U(ε), and v_P =
`New.Fock.polyVector` ε P.
-/

section FockCoeffDecay

open Fintype MvPolynomial Matrix.Norms.L2Operator New.Heisenberg IsVacuum Rep WithLp
open TauCeti.ReproducingModel (innerSL heisenbergRep innerSL_self innerSL_heisenbergRep_weilOp
  weilRep_apply_eq)

/-- Let P be a complex polynomial with P(cx) = c^d P(x) for real c, v = v_P its Fock vector
(`polyVector`), σ in U(ε), and y ≠ 0 in ℂ^ι. For natural numbers A ≥ d + |ι| and n,
|⟨v, ϱ(y)ω(σ)v⟩| ≤ (4(A + n))^n |y|^{−2n} ‖σ‖^{|ι| + 2n} ⟨v, v⟩.
Here ϱ = `realHeisenbergOp` is the Heisenberg action on the Fock space and ω = `realWeil` the Weil
representation of U(ε), |y| = `‖toLp 2 y‖` is the Euclidean norm, ‖σ‖ the ℓ² operator norm of the
matrix of σ, and ⟨v, v⟩ is real. -/
theorem New.Fock.norm_fockInner_realHeisenbergOp_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} {P : MvPolynomial ι ℂ} {v : fockSpace ε} {y : ι → ℂ} (σ : USign (n := ι) ε)
    (hv : v = polyVector ε P) {d A n : ℕ}
    (hP : ∀ (c : ℝ) (x : ι → ℂ), eval (c • x) P = c ^ d * eval x P) (hA : d + card ι ≤ A)
    (hy : 0 < ‖toLp 2 y‖) :
    ‖fockInner v (realHeisenbergOp y (realWeil σ v))‖ ≤
      ‖(σ : Matrix ι ι ℂ)‖ ^ (card ι + 2 * n) * (fockInner v v).re * (4 * (A + n)) ^ n *
        ‖toLp 2 y‖⁻¹ ^ (2 * n) := by
  subst hv
  -- Scaling by `2` separates the homogeneous components of `P`.
  have hP_hom : P.IsHomogeneous d :=
    isWeightedHomogeneous_of_aeval_C_pow_mul_X_eq (t := (2 : ℂ))
      (fun a b h ↦ Nat.pow_right_injective le_rfl
        (by exact_mod_cast show (2 : ℂ) ^ a = (2 : ℂ) ^ b from h))
      (MvPolynomial.funext fun x ↦ by
        rw [aeval_def, hom_eval₂, show (eval x).comp (algebraMap ℂ _) = RingHom.id ℂ from
          RingHom.ext eval_C, show (fun i ↦ eval x (C ((2 : ℂ) ^ (1 : ι → ℕ) i) * X i)) =
          (2 : ℝ) • x by funext i; simp, map_mul, eval_C]
        exact (hP 2 x).trans (by rw [Complex.ofReal_ofNat]))
  -- Identify our polynomial vector, inner product, and Weil matrix coefficient with Tau Ceti's.
  let w := TauCeti.Fock.polyVector ε P
  let σ' := toTauCetiUnitary σ
  have hw (z : ι → ℂ) : w z = polyVector ε P z := by
    rw [TauCeti.Fock.polyVector_apply, polyVector_apply, tauCeti_holomorphicCoord,
      gaussian_eq_realVac]
  have h_mult : TauCeti.Fock.multiplier ε σ' = realMultiplier σ := by
    rw [TauCeti.Fock.multiplier_apply, realMultiplier]
    exact congrArg (starRingEnd ℂ) <| congrArg Matrix.det <|
      Matrix.ext fun i j ↦ TauCeti.Fock.negBlock_apply _ i j
  have h_coeff :
      fockInner (polyVector ε P) (realHeisenbergOp y (realWeil σ (polyVector ε P))) =
        innerSL w (heisenbergRep y (TauCeti.Fock.weilRep ε σ' w)) := by
    rw [weilRep_apply_eq, innerSL_heisenbergRep_weilOp, h_mult, ← modelInner_heisenbergOp (-y),
      mul, neg_add_cancel, Rep.rho_zero_apply, beta_neg_left, self_eq_one, one_smul]
    simp only [hw, TauCeti.Fock.heisenbergDatum_apply, TauCeti.Fock.signMatrix_eq_diagonal,
      measure_eq_normalizedVolume, realWeil, weilRep, MonoidHom.coe_mk, OneHom.coe_mk, weilOp,
      _root_.smul_apply, ContinuousLinearMap.flip_apply, map_smul, smul_eq_mul,
      map_integrated_moveBy]
    refine congrArg (realMultiplier σ * ·)
      (MeasureTheory.integral_congr_ae (.of_forall fun z ↦ ?_))
    dsimp only
    rw [← conj_modelInner, modelInner_heisenbergOp_vacElem, heisenbergOp_apply, map_mul,
      conj_beta, beta_neg_right, sub_neg_eq_add, add_comm z y]
    rfl
  have h_self : fockInner (polyVector ε P) (polyVector ε P) = innerSL w w := by
    simp only [modelInner_self, innerSL_self, measure_eq_normalizedVolume, hw]
  -- Apply Tau Ceti's matrix-coefficient decay bound and divide by `‖toLp 2 y‖ ^ (2 * n)`.
  have h_decay :=
    TauCeti.Fock.norm_toLp_pow_mul_norm_innerSL_heisenbergRep_weilRep_le hP_hom σ' y hA n
  rw [← h_coeff, ← h_self] at h_decay
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hy _), mul_comm]
  exact h_decay.trans_eq (by dsimp only [σ', toTauCetiUnitary]; ring)

end FockCoeffDecay

/-!
## First minimum of Hom(S, T) and sparse theta sums

`New.Space.firstMinimum V` is the length of a shortest nonzero vector of the lattice of `V`, cut off
at `1`. A point `g` enters by moving the space, as in `V.move g`. `New.modKernel S T a b 𝔪 Ψ Q` is
the theta kernel of `(S, T)` for the characters `a`, `b`, the function `Ψ` on matrices modulo `𝔪`
and the polynomial `Q`.
-/

namespace New.Rows

open NumberField Matrix ComplexConjugate Fock WeilData Norms.L2Operator Fintype Space G
  EuclideanSpace Complex BigOperators Modulus Finset Prod Set AddChar Circle

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}
  {S : Space E n s} (T : Space E n' s')

/-- For a space `V` let `λ(V) = V.firstMinimum` be the minimum of `1` and the length of a shortest
nonzero vector of the lattice of `V`. If the natural number `N ≠ 0` lies in the different of `E`,
then `λ(S) λ(T) / (C |n'| |n|) ≤ λ(Hom (S, T))`, where `C = shortBasisConst E n N = 6 N (f |n|)²`
and `f` is the number of infinite places of `E`. -/
theorem firstMinimum_mul_le_hom [Nonempty n] [Nonempty n']
    {S : Space E n s} (T : Space E n' s') {N : ℕ} [NeZero N]
    (hN_mem : ↑N ∈ differentIdeal ℤ (𝓞 E)) :
    S.firstMinimum * T.firstMinimum / (shortBasisConst E n N * Fintype.card n' * Fintype.card n) ≤
      (S.hom T).firstMinimum := by
  -- Read a nonzero lattice vector `z` of `Hom (S, T)` as a matrix and apply it to a short basis `Y`
  -- of the lattice of `S`. Some image is a nonzero lattice vector of `T`, so it has length at least
  -- `T.firstMinimum`; and its length is at most `card n' * card n * ‖z‖` times that of the basis
  -- vector.
  refine le_firstMinimum_iff.2 ⟨?_, fun z hz z_ne ↦ ?_⟩
  · -- both minima are at most `1` and the denominator is a natural number
    grw [firstMinimum_le_one, firstMinimum_le_one]
    · simp [Nat.cast_inv_le_one, ← Nat.cast_mul]
    simp [firstMinimum_pos, le_of_lt]
  choose Y Y_mem Y_short using S.exists_short_basis hN_mem
  -- `k`, the matrix of `z` in adelic coordinates, takes the coordinates of `y` to those of `z y`
  let k : Matrix n' n (𝔸 E) := vecToMatrix ((S.hom T).vecAtPoint z)
  have vec_eq (y : n → E) : T.vecAtPoint (vecToMatrix z *ᵥ y) = k *ᵥ S.vecAtPoint y := by
    -- `z` is `matrixToVec (vecToMatrix z)` by definition.
    simp [k, show (S.hom T).vecAtPoint z = matrixToVec (T.ratMap S (vecToMatrix z)) from
      vecAtPoint_hom _ _ (vecToMatrix z), ratMap_mulVec_vecAtPoint]
  have norm_k (w : InfinitePlace E) :
      ‖k.map (·.1 w)‖ ≤ card n' * card n * ‖(S.hom T).archCoords z‖ :=
    l2_opNorm_le_of_apply fun i j ↦ ((S.hom T).archCoords z).norm_apply_le (w, i, j)
  have k_int (i : n') (j : n) : (k i j).2 ∈ Ô E := hz (i, j)
  -- As `Y` is invertible and `z ≠ 0`, some basis vector has a nonzero image.
  obtain ⟨j, hj⟩ : ∃ j : n, vecToMatrix z *ᵥ Y.val.col j ≠ 0 := by
    by_contra! h_all
    have hzY : vecToMatrix z * Y.val = 0 := Matrix.ext fun i j ↦ congrFun (h_all j) i
    exact z_ne (by simpa [Matrix.mul_assoc] using congrArg (fun M ↦ matrixToVec (M * Y⁻¹.1)) hzY :)
  -- That image lies in the lattice of `T`, and its length is bounded by means of `norm_k`.
  obtain ⟨image_mem, norm_image⟩ :=
    T.mem_and_norm_le_of_vecAtPoint _ S (Y.val.col j) k 1 norm_k (by rw [one_smul, vec_eq])
  grw [firstMinimum_le (image_mem (by simpa using k_int) (Y_mem j)) hj, norm_image, Y_short]
  · have h_pos : 0 < S.firstMinimum := S.firstMinimum_pos
    simp [field]
  all_goals simp [firstMinimum_pos, le_of_lt]

/-- Let `u` and `u'` be families of matrices `u τ` in `U(diag s)` and `u' τ` in `U(diag s')`, one
for each infinite place `τ` of `E` (`GInf`). The block diagonal matrix `pairHomInf (u, u')`, which
acts on `n' × n` matrices by `x ↦ (u' τ) x (u τ)⁻¹` at `τ`, has ℓ² operator norm at most
`maxOpNorm u * maxOpNorm u'`, where `maxOpNorm u` is the largest of the norms `‖u τ‖`. -/
lemma norm_pairHomInf_le_mul (u : GInf E s) (u' : GInf E s') :
    ‖(pairHomInf (u, u') :
        Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖ ≤
      maxOpNorm u * maxOpNorm u' := by
  -- The block diagonal map is a star homomorphism, so it does not increase norms, and each block
  -- is a Kronecker product.
  let B : (InfinitePlace E → Matrix (n' × n) (n' × n) ℂ) →⋆ₙₐ[ℂ]
      Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ :=
    { blockMatrix with map_smul' := by simp [submatrix_smul], map_star' := by simp [star] }
  refine (NonUnitalStarAlgHom.norm_apply_le B _).trans ((pi_norm_le_iff_of_nonempty _).2 fun τ ↦ ?_)
  refine (norm_pairHom_le ..).trans ?_
  change ‖(u τ : Matrix n n ℂ)‖ * ‖(u' τ : Matrix n' n' ℂ)‖ ≤ maxOpNorm u * maxOpNorm u'
  gcongr
  exacts [norm_le_pi_norm (fun w ↦ (u w : Matrix n n ℂ)) τ,
    norm_le_pi_norm (fun w ↦ (u' w : Matrix n' n' ℂ)) τ]

variable [WeilData E]

/-- Let `S`, `T` be hermitian spaces over `E` with signs `s`, `s'` at the infinite places, and
`S.hom T = Hom (S, T)`. Let `t` be a matrix modulo the ideal `𝔪` and `Ψ_t(y) = ψ(tr(y t))` its
additive character (`traceChar t`), with `ψ` the chosen primitive character of the residue ring. Let
`v`, `w` be vectors of the Fock space in the variables `(τ, (i, k))`, `τ` an infinite place, with
signs `s' i * s k`, and `z` an adelic vector of `Hom (S, T)`. The datum `v ⊗ Ψ_t ⊗ vac` (`modDatum`)
is the function on adelic vectors made of `v` at the infinite places, `Ψ_t` at the places dividing
`𝔪` and the vacuum elsewhere; `dataInner` is the pairing `∫ c̄ c'` of such functions and `ϱ` the
Heisenberg action on them.

Then `⟨v ⊗ Ψ_t ⊗ vac, ϱ(z)(w ⊗ Ψ_t ⊗ vac)⟩` is a product of three factors. Write `z_f` for the
finite part of `z`, and `α`, `j` for the finite idele and the imaginary element of `E` fixed by
`WeilData E`. The first factor is `Ψ_t` read (by `liftFn`) at `finCoord z = α⁻¹ z_f`. The second is
the Fock coefficient `⟨v, ϱ(x) w⟩` at `x = realCoord z`, the components of `z` at the places `τ`
times `√(2π Im τ(j))`. The third is `vacuumFn` at `finVec (finCoord z) = (0, z_f)`: a complex number
of modulus `1` if `α⁻¹ z_f` is integral, and `0` otherwise. -/
lemma dataInner_traceChar {𝔪 : Modulus E} (t : Matrix n n' 𝔪.ResidueRing)
    (v w : fockSpace (realSigns E (homSigns s s'))) (z : n' × n → 𝔸 E) :
    (S.hom T).dataInner (modDatum S T 𝔪 (traceChar t) v)
        ((S.hom T).ϱ z (modDatum S T 𝔪 (traceChar t) w)) =
      𝔪.liftFn (traceChar t ∘ vecToMatrix) (finCoord z) *
        (fockInner v (realHeisenbergOp (realCoord z) w) * vacuumFn (finVec (finCoord z))) := by
  -- The finite part of the datum of `traceChar t` is the vacuum translated by a finite vector `y`.
  -- Moving `ϱ z_f` past `ϱ y` costs the phase `β(z_f, y) ^ 2`; if `α⁻¹ z_f` is integral, this is
  -- the lift of `traceChar t` at it.
  choose lift hlift using fun i j ↦ 𝔪.reduction_surjective (t i j)
  -- `tLift` is an integral lift of the transpose of `t`, so the trace of `x * t` is a dot product
  let tLift (p : n' × n) : Ô E := lift p.2 p.1
  have h_char :
      traceChar t ∘ vecToMatrix = fun x ↦ 𝔪.primAddChar (x ⬝ᵥ 𝔪.reduction ∘ tLift) := by
    simp [funext_iff, tLift, hlift, trace, Matrix.mul_apply, dotProduct, sum_prod_type, traceChar,
      vecToMatrix]
  let y : n' × n → 𝔸 E := finVec (star (idem 𝔪.places • 𝔪.generator⁻¹.val • Subtype.val ∘ tLift))
  let zf : n' × n → 𝔸 E := fun i ↦ (0, (z i).2)
  have h_zf : finVec (finCoord z) = zf := finVec_finCoord z
  rw [h_zf]
  -- the pairing splits into a real and a finite part; `ϱ y` is unitary and cancels after `rho_swap`
  trans fockInner v (realHeisenbergOp (realCoord z) w) *
    ((adelicHeisenberg E (homSigns s s')).β zf y ^ 2 * vacuumFn zf)
  · rw [modDatum, modDatum, rho_integrated_realCoord, dataInner_integrated, h_char,
      𝔪.schrodingerOp_char_eq_translate_projOn, rho_swap, map_smul]
    -- ↓ rewrites operators on integrated vectors before their arguments are simplified.
    simp [y, zf, finVec, ↓← rho_integrated]
  by_cases hz : ∀ i, finCoord z i ∈ Ô E
  · -- The phase of `ϱ zf` past `ϱ y` is the lift of `traceChar t` at `α⁻¹ z_f`.
    have h_beta : ((adelicHeisenberg E (homSigns s s')).β zf y : ℂ) ^ 2 =
      (ψf E (algebraMap E (𝔸f E) j * ∑ x, star α.val *
        (idem 𝔪.places * (𝔪.generator⁻¹.val * (tLift x).val)) * (z x).2) : Circle) := by
      simp [y, zf, finVec, adelicHeisenberg, stdForm, stdAddChar, dotProduct, fst_sum, snd_sum,
        mulVec_diagonal, ← Circle.coe_pow, ← map_nsmul_eq_pow, two_mul, ← map_add, ← add_mul]
    rw [h_char, 𝔪.liftFn_apply, dite_eq_left fun i ↦ mul_mem (idem_mem_Ô _) (hz i), h_beta,
      mul_left_comm]
    simp [zf, finCoord, stdLattice.selfDualAddChar_apply, dotProduct, ← map_mul, ← map_sum, mul_sum,
      mul_assoc,
      mul_left_comm, mul_comm (tLift _).val]
  · -- Otherwise `z_f` lies outside the support of the vacuum.
    have h_vac : vacuumFn zf = 0 := by simpa [zf, vacuumFn, finCoord] using hz
    simp [h_vac]

/-- Let `V` be a hermitian space over `E` with adelic point `x` (`Space`). Its lattice
`V.baseLattice` consists of the rational vectors `y` whose adelic vector `V.vecAtPoint y = x⁻¹ y`
has integral finite part, and `λ = V.firstMinimum` is the minimum of `1` and the length of a
shortest nonzero lattice vector. Let `Φ w` be the chosen complex embedding at the infinite place `w`
and `j` the element of `E` with `Im (Φ w j) > 0` fixed by `WeilData E`. Let `c ≠ 0` and `m ≥ 0`
satisfy `m |Φ w c| ≤ √(2π Im (Φ w j)) λ` for all `w`. If `y ≠ 0` and `c y` lies in the lattice, then
the Fock coordinates of `x⁻¹ y` have Euclidean norm at least `m`. -/
lemma le_norm_realCoord {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (V : Space E ι ε)
    {c : E} (hc_ne : c ≠ 0) {m : ℝ} (hm_nonneg : 0 ≤ m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤ √(2 * Real.pi * (Φ w j).im) * V.firstMinimum)
    {y : ι → E} (hy_mem : c • y ∈ V.baseLattice) (hy_ne : y ≠ 0) :
    m ≤ ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖ := by
  -- The vector `c • y` is a nonzero lattice vector, so its length is at least the first minimum.
  refine le_of_mul_le_mul_right ?_ V.firstMinimum_pos
  calc m * V.firstMinimum ≤ ‖m • V.archCoords (c • y)‖ := by
        grw [norm_smul_of_nonneg hm_nonneg, firstMinimum_le hy_mem (smul_ne_zero hc_ne hy_ne)]
    _ ≤ ‖V.firstMinimum • WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖ := by
      -- Compare coordinate by coordinate, using `hm`.
      simp only [norm_eq]
      gcongr with ⟨w, i⟩
      calc _ = m * ‖Φ w c‖ * ‖(V.vecAtPoint y i).1 w‖ := by
            simp [abs_of_nonneg, hm_nonneg, archCoords, mul_assoc]
        _ ≤ √(2 * Real.pi * (Φ w j).im) * V.firstMinimum * ‖(V.vecAtPoint y i).1 w‖ := by grw [hm]
        _ = _ := by simp [abs_of_nonneg, realCoord, V.firstMinimum_pos.le, val_scaleIdele_fst,
          field]
    _ = _ := by simp [norm_smul, V.firstMinimum_pos.le, mul_comm]

/-- Let `c ≠ 0` and `m ≥ 0` satisfy `m ‖Φ w c‖ ≤ √(2π Im (Φ w j)) · V.firstMinimum` at every
infinite place `w`. If `y ≠ z` and both `c • y` and `c • z` lie in `V.baseLattice`, then the Fock
coordinates `realCoord (V.vecAtPoint y)` and `realCoord (V.vecAtPoint z)` are at distance at least
`m`. -/
lemma le_norm_realCoord_sub {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (V : Space E ι ε)
    {c : E} (hc_ne : c ≠ 0) {m : ℝ} (hm_nonneg : 0 ≤ m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤ √(2 * Real.pi * (Φ w j).im) * V.firstMinimum)
    {y z : ι → E} (hy_mem : c • y ∈ V.baseLattice) (hz_mem : c • z ∈ V.baseLattice) (hyz : y ≠ z) :
    m ≤ ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y)) -
      WithLp.toLp 2 (realCoord (V.vecAtPoint z))‖ := by
  have diff_far : m ≤ ‖WithLp.toLp 2 (realCoord (V.vecAtPoint (y - z)))‖ :=
    le_norm_realCoord V hc_ne hm_nonneg hm (by simpa [smul_sub] using sub_mem hy_mem hz_mem)
      (sub_ne_zero.2 hyz)
  -- The Fock coordinates of `y - z` are the differences of those of `y` and `z`.
  simpa [← sub_div, realCoord, norm_eq] using diff_far

/-- Let `V` be a hermitian space over `E` with adelic point `x` (`Space`). Its lattice
`V.baseLattice` consists of the rational vectors `y` whose adelic vector `V.vecAtPoint y = x⁻¹ y`
has integral finite part, and `λ = V.firstMinimum` is the minimum of `1` and the length of a
shortest nonzero lattice vector. Let `Φ w` be the chosen complex embedding at the infinite place `w`
and `j` the element of `E` with `Im (Φ w j) > 0` fixed by `WeilData E`. Let `c ≠ 0` and `m > 0`
satisfy `m |Φ w c| ≤ √(2π Im (Φ w j)) λ` for all `w`. Let `y` run over the nonzero vectors with
`c y` in the lattice, and let `|y|` be the Euclidean norm of the Fock coordinates of `x⁻¹ y`. If `q`
exceeds the number of these coordinates, then `m ≤ |y|` for all such `y`, and `∑ |y| ^ (-2q)`
converges and is at most `(5 / m) ^ (2q)`. -/
lemma tsum_inv_norm_realCoord_pow_le {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
    (V : Space E ι ε) {c : E} (hc_ne : c ≠ 0) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤ √(2 * Real.pi * (Φ w j).im) * V.firstMinimum)
    {q : ℕ} (hq : Fintype.card (InfinitePlace E × ι) < q) :
    (∀ y : {y : ι → E | c • y ∈ V.baseLattice ∧ y ≠ 0},
      m ≤ ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖) ∧
    Summable (fun y : {y : ι → E | c • y ∈ V.baseLattice ∧ y ≠ 0} ↦
      ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖⁻¹ ^ (2 * q)) ∧
    ∑' y : {y : ι → E | c • y ∈ V.baseLattice ∧ y ≠ 0},
      ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖⁻¹ ^ (2 * q) ≤ (5 / m) ^ (2 * q) := by
  -- The points are `m`-separated and at distance at least `m` from `0`, so the packing bound
  -- applies; by `hq`, the exponent `2 * q` exceeds the real dimension by at least `2`.
  let L : Set (ι → E) := {y | c • y ∈ V.baseLattice ∧ y ≠ 0}
  let f (y : L) : EuclideanSpace ℂ (InfinitePlace E × ι) :=
    WithLp.toLp 2 (realCoord (V.vecAtPoint y))
  have h_far : ∀ y : L, m ≤ ‖f y‖ := fun ⟨_, hy, hy_ne⟩ ↦
    le_norm_realCoord V hc_ne hm_pos.le hm hy hy_ne
  have h_sep : Pairwise fun y z : L ↦ m ≤ ‖f y - f z‖ := fun ⟨_, hy, _⟩ ⟨_, hz, _⟩ hyz ↦
    le_norm_realCoord_sub V hc_ne hm_pos.le hm hy hz (Subtype.coe_ne_coe.2 hyz)
  have h_dim : Module.finrank ℝ (EuclideanSpace ℂ (InfinitePlace E × ι)) + 2 ≤ 2 * q := by
    simpa [finrank_real_of_complex, ← mul_add_one, le_of_lt] using hq
  exact ⟨h_far, tsum_inv_pow_le_of_separated hm_pos h_sep h_far h_dim⟩

open scoped Classical in
/-- Let `S`, `T` be hermitian spaces with signs `s`, `s'`, let `p` be an adelic point of the unitary
group of `S.hom T = Hom (S, T)`, whose signs are `homSigns s s' (i, k) = s' i * s k`, let `v`, `w`
be Fock vectors and let `y` be a rational vector. For a matrix `t` modulo the modulus `𝔪` with
additive character `Ψ_t = traceChar t`, the datum `v ⊗ Ψ_t ⊗ vac` (`modDatum`) is made of `v` at the
infinite places, `Ψ_t` at the places dividing `𝔪` and the vacuum vector elsewhere. Average over `t`
the pairing (`dataInner`) of `ω(p)(v ⊗ Ψ_t ⊗ vac)` with the Heisenberg translate `ϱ`, by the adelic
vector of `y` (`vecAtPoint`), of `ω(p)(w ⊗ Ψ_t ⊗ vac)`, where `ω` is the Weil action.

Let `x` be the adelic vector of `y` at the point of `Hom (S, T)` moved by `p`, with finite parts
`(x i).2`, and let `finCoord x` be these finite parts divided by the finite idele `α`. If
`finCoord x` is integral and vanishes modulo `𝔪`, the average is `fockInner v (realHeisenbergOp ξ
w) * ψf (traceOne * j / 2 * ∑ i, conj (x i).2 * (x i).2)`; otherwise it is `0`. Here
`realHeisenbergOp` is the Heisenberg action on the Fock space, `ξ = realCoord x` lists the
components of `x` at the infinite places `τ` times `√(2π Im τ(j))`, and `ψf` is the finite part of
the standard additive character. The idele `α` and the imaginary `j` in `E` are fixed by
`WeilData E`, and `traceOne = (1 - j⁻¹) / 2`. -/
lemma sum_dataInner_traceChar_div_card {𝔪 : Modulus E} (p : G E (homSigns s s'))
    (v w : fockSpace (realSigns E (homSigns s s'))) (y : n' × n → E) :
    let x : n' × n → 𝔸 E := ((S.hom T).move p).vecAtPoint y
    (∑ t : Matrix n n' 𝔪.ResidueRing,
        (S.hom T).dataInner ((S.hom T).ω p (modDatum S T 𝔪 (traceChar t) v))
          ((S.hom T).ϱ ((S.hom T).vecAtPoint y)
            ((S.hom T).ω p (modDatum S T 𝔪 (traceChar t) w)))) /
        Fintype.card (Matrix n n' 𝔪.ResidueRing) =
      if ∃ hx : ∀ i : n' × n, finCoord x i ∈ Ô E,
          ∀ i : n' × n, 𝔪.reduction ⟨finCoord x i, hx i⟩ = 0 then
        fockInner v (realHeisenbergOp (realCoord x) w) *
          ψf E ((traceOne * j / 2 : E) * ∑ i : n' × n, star (x i).2 * (x i).2)
      else 0 := by
  intro x
  -- Move `ω p` across the inner product, unfold the data and sum the characters over `t`. The
  -- idempotent of the places dividing `𝔪` does not change the class of an integral vector.
  have h_red (r : 𝔸f E) (hr : r ∈ Ô E) (hr' : idem 𝔪.places * r ∈ Ô E) :
      𝔪.reduction ⟨idem 𝔪.places * r, hr'⟩ = 𝔪.reduction ⟨r, hr⟩ := 𝔪.reduction_idem_mul ⟨r, hr⟩
  have h_term (t : Matrix n n' 𝔪.ResidueRing) :
      (S.hom T).dataInner ((S.hom T).ω p (modDatum S T 𝔪 (traceChar t) v))
          ((S.hom T).ϱ ((S.hom T).vecAtPoint y)
            ((S.hom T).ω p (modDatum S T 𝔪 (traceChar t) w))) =
        𝔪.liftFn (traceChar t ∘ vecToMatrix) (finCoord x) *
          (fockInner v (realHeisenbergOp (realCoord x) w) * vacuumFn (finVec (finCoord x))) := by
    simp [x, dataInner_omega_left, omega_rho, rep_apply_apply, dataInner_traceChar, vecAtPoint_move]
  simp only [h_term, ← sum_mul, finVec_finCoord]
  by_cases hx : ∀ (i : n') (k : n), α⁻¹.val * (x (i, k)).2 ∈ Ô E
  · -- The sum of the characters `traceChar t` at a matrix vanishes unless the matrix is `0`.
    simp [finCoord, sum_addChar_trace_mul, isPrimitive_primAddChar, ← ext_iff, div_eq_inv_mul,
      liftFn_apply, traceChar, vecToMatrix, vacuumFn, hx, h_red, mul_mem, idem_mem_Ô]
  · -- Off the integral vectors the vacuum vanishes.
    simp [finCoord, vacuumFn, hx]

/-- Let the characters `a`, `b` of the unitary adeles of `E` (`AutChar`) have weights `γ`, `γ'` at
the infinite places and tame parts `ψ`, `ψ'` at the finite ones, and let `Ψ` be the average of the
characters `Ψ_t = traceChar t`, weighted by the conjugates of their theta kernels at `(g, h)`. Then
the kernel of `Ψ` at `(g u, h u')`, for real points `u`, `u'`, is the average over `t` of
`θ(ω(p)(w ⊗ Ψ_t ⊗ vac)) conj θ(ω(p)(v ⊗ Ψ_t ⊗ vac))`. Here `p = onHom (g, h)` is the point of
`Hom (S, T)` given by `(g, h)`, `ω` the untwisted adelic Weil action, `θ` the theta functional, `v`
the Fock vector of `Q` and `w = Ω(u, u') v`, with `Ω = realPairWeil γ γ'` the real Weil
representation of the pair twisted by powers of the determinants with exponents from `γ`, `γ'`. -/
lemma modKernel_expect_traceChar {a b : AutChar E} {γ γ' : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {𝔪 : Modulus E}
    (ha : a.HasWeight γ ψ) (hb : b.HasWeight γ' ψ') (g : G E s) (h : G E s')
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) {v : fockSpace (realSigns E (homSigns s s'))}
    (hv : v = polyVector (realSigns E (homSigns s s')) Q) (u : GInf E s) (u' : GInf E s') :
    modKernel S T a b 𝔪 (𝔼 t : Matrix n n' 𝔪.ResidueRing,
        conj (modKernel S T a b 𝔪 (traceChar t) Q g h) • traceChar t) Q
        (g * (u, 1)) (h * (u', 1)) =
      (∑ t : Matrix n n' 𝔪.ResidueRing, (S.hom T).θ ((S.hom T).ω (G.onHom (g, h))
          (modDatum S T 𝔪 (traceChar t) (realPairWeil γ γ' (u, u') v))) *
        conj ((S.hom T).θ ((S.hom T).ω (G.onHom (g, h)) (modDatum S T 𝔪 (traceChar t) v)))) /
        Fintype.card (Matrix n n' 𝔪.ResidueRing) := by
  -- The unit scalar that `a`, `b` contribute at `(g, h)` cancels against its conjugate.
  have phase_cancel (f f' : 𝒮 (S.hom T)) :
      pairWeil S T a b (g, h) f 0 * conj (pairWeil S T a b (g, h) f' 0) =
        (S.hom T).ω (G.onHom (g, h)) f 0 * conj ((S.hom T).ω (G.onHom (g, h)) f' 0) := by
    calc _ = (pairChar a b (g, h) : ℂ) * conj (pairChar a b (g, h) : ℂ) *
          ((S.hom T).ω (G.onHom (g, h)) f 0 * conj ((S.hom T).ω (G.onHom (g, h)) f' 0)) := by
          simp [pairWeil]
          ring
      _ = _ := by rw [Complex.mul_conj', show ‖pairChar a b (g, h)‖ = 1 from norm_coe _, ofReal_one,
          one_pow, one_mul]
  -- By `pairWeil_integrated`, which uses the weights `ha` and `hb`, the real points act on `v` by
  -- `realPairWeil γ γ'`.
  have h_real (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) :
      pairWeil S T a b (g * (u, 1), h * (u', 1)) (modDatum S T 𝔪 Ψ v) =
        pairWeil S T a b (g, h) (modDatum S T 𝔪 Ψ (realPairWeil γ γ' (u, u') v)) := by
    simp [← Prod.mk_mul_mk, modDatum, pairWeil_integrated (γ := γ) (γ' := γ')]
  rw [← modKernelBilin_apply]
  -- By linearity the kernel of the average is the average of the kernels.
  simp [modKernel, pairTheta, mul_comm (conj _), h_real, expect, NNRat.smul_def, ← hv,
    div_eq_inv_mul, phase_cancel]

/-- Let `S` and `T` be hermitian spaces over `E` with signs `s : n → ℤˣ` and `s' : n' → ℤˣ`, let
`𝔪` be a modulus of `E`, let `p : G E (homSigns s s')`, and set `V = (S.hom T).move p`. Let `c : E`
satisfy `c α z ∈ Ô E` for every `z : Ô E` with `𝔪.reduction z = 0` (`hc`), where `α` is the finite
idele fixed by `WeilData E`. Let `m > 0` (`hm_pos`), let `q : ℕ`, let
`L = {y : n' × n → E | c • y ∈ V.baseLattice ∧ y ≠ 0}`, and set
`len y = ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖` for `y : n' × n → E`. Suppose `m ≤ len y`
for all `y : L` (`h_far`) and `y ↦ (len y)⁻¹ ^ (2 * q)` is summable on `L` (`h_summable`). Let `Q`
be a polynomial in `InfinitePlace E × n' × n` homogeneous of degree `d` under real scalings (`hQ`)
with Fock vector `v` (`hv`), and let `γ γ' : InfinitePlace E → ℤ`, `u : GInf E s`, and
`u' : GInf E s'`. Then the average over `t : Matrix n n' 𝔪.ResidueRing` of
`θ(ω(p)(w ⊗ Ψ_t ⊗ vac)) * conj (θ(ω(p)(v ⊗ Ψ_t ⊗ vac)))`, where `θ = (S.hom T).θ`,
`ω = (S.hom T).ω`, `Ψ_t = traceChar t`, and `w = realPairWeil γ γ' (u, u') v`, differs from
`fockInner v w` in norm by at most
`‖σ‖ ^ (dim + 2 * q) * (fockInner v v).re * (4 * (d + dim + q)) ^ q *`
`∑' y : L, (len y)⁻¹ ^ (2 * q)`, where `dim = Fintype.card (InfinitePlace E × n' × n)` and
`σ = pairHomInf (u, u')`. -/
private lemma norm_mean_theta_sub_fockInner_le {𝔪 : Modulus E}
    (p : G E (homSigns s s')) {c : E}
    (hc : ∀ z : Ô E, 𝔪.reduction z = 0 → (c : 𝔸f E) * (α.val * z.val) ∈ Ô E) {m : ℝ}
    (hm_pos : 0 < m) {q : ℕ}
    (h_far : ∀ y : {y : n' × n → E | c • y ∈ ((S.hom T).move p).baseLattice ∧ y ≠ 0},
      m ≤ ‖WithLp.toLp 2 (realCoord (((S.hom T).move p).vecAtPoint y))‖)
    (h_summable :
      Summable (fun y : {y : n' × n → E | c • y ∈ ((S.hom T).move p).baseLattice ∧ y ≠ 0} ↦
        ‖WithLp.toLp 2 (realCoord (((S.hom T).move p).vecAtPoint y))‖⁻¹ ^ (2 * q)))
    {Q : MvPolynomial (InfinitePlace E × n' × n) ℂ} {v : fockSpace (realSigns E (homSigns s s'))}
    (hv : v = polyVector (realSigns E (homSigns s s')) Q) {d : ℕ}
    (hQ : ∀ (r : ℝ) (x : InfinitePlace E × n' × n → ℂ), Q.eval (r • x) = r ^ d * Q.eval x)
    {γ γ' : InfinitePlace E → ℤ} (u : GInf E s) (u' : GInf E s') :
    ‖(∑ t : Matrix n n' 𝔪.ResidueRing,
          (S.hom T).θ ((S.hom T).ω p (modDatum S T 𝔪 (traceChar t) (realPairWeil γ γ' (u, u') v))) *
          conj ((S.hom T).θ ((S.hom T).ω p (modDatum S T 𝔪 (traceChar t) v)))) /
          card (Matrix n n' 𝔪.ResidueRing) -
        fockInner v (realPairWeil γ γ' (u, u') v)‖ ≤
      ‖(pairHomInf (u, u') :
          Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖ ^
          (card (InfinitePlace E × n' × n) + 2 * q) *
        (fockInner v v).re * (4 * ((d + card (InfinitePlace E × n' × n) : ℕ) + q)) ^ q *
        ∑' y : {y : n' × n → E | c • y ∈ ((S.hom T).move p).baseLattice ∧ y ≠ 0},
          ‖WithLp.toLp 2 (realCoord (((S.hom T).move p).vecAtPoint y))‖⁻¹ ^ (2 * q) := by
  classical
  -- The mean over `t` of the products of thetas is a sum over rational vectors.
  let V : Space E (n' × n) (homSigns s s') := (S.hom T).move p
  let L : Set (n' × n → E) := {y | c • y ∈ V.baseLattice ∧ y ≠ 0}
  let len (y : n' × n → E) : ℝ := ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖
  let w : fockSpace (realSigns E (homSigns s s')) := realPairWeil γ γ' (u, u') v
  let φ (t : Matrix n n' 𝔪.ResidueRing) (f : fockSpace (realSigns E (homSigns s s'))) :
    𝒮 (S.hom T) :=
    (S.hom T).ω p (modDatum S T 𝔪 (traceChar t) f)
  let mean : ℂ := (∑ t, (S.hom T).θ (φ t w) * conj ((S.hom T).θ (φ t v))) /
    card (Matrix n n' 𝔪.ResidueRing)
  let term (y : n' × n → E) : ℂ :=
    (∑ t, (S.hom T).dataInner (φ t v) ((S.hom T).ϱ ((S.hom T).vecAtPoint y) (φ t w))) /
      card (Matrix n n' 𝔪.ResidueRing)
  have h_sum : HasSum term mean :=
    (hasSum_sum fun t _ ↦ hasSum_dataInner _ (φ t w) (φ t v)).div_const _
  let x (y : n' × n → E) : n' × n → 𝔸 E := V.vecAtPoint y
  let χ (y : n' × n → E) : Circle :=
    ψf E ((traceOne * j / 2 : E) * ∑ i, star (x y i).2 * (x y i).2)
  have term_eq (y : n' × n → E) : term y =
      if ∃ hx : ∀ i, finCoord (x y) i ∈ Ô E, ∀ i, 𝔪.reduction ⟨finCoord (x y) i, hx i⟩ = 0 then
        fockInner v (realHeisenbergOp (realCoord (x y)) w) * χ y
      else 0 :=
    sum_dataInner_traceChar_div_card T p v w y
  -- By `hc`, the condition in `term_eq` puts `c • y` in the lattice.
  have h_supp : Function.support (fun y ↦ if y = 0 then 0 else term y) ⊆ L := by
    intro y hy
    obtain ⟨y_ne, term_ne⟩ := ite_ne_left_iff.1 hy
    obtain ⟨⟨_, hz_zero⟩, -⟩ := ite_ne_right_iff.1 ((term_eq y).symm.trans_ne term_ne.symm)
    exact ⟨fun i ↦ by simpa [x, finCoord] using hc _ (hz_zero i), y_ne⟩
  -- Removing the term `y = 0` leaves the difference to be bounded, as a sum over `L`.
  have h_rest : HasSum (fun y : L ↦ if y.val = 0 then 0 else term y) (mean - term 0) :=
    (hasSum_subtype_iff_of_support_subset h_supp).2 (hasSum_ite_sub_hasSum h_sum 0)
  -- Each term decays like a Heisenberg matrix coefficient of the Fock vector `v`.
  set dim : ℕ := card (InfinitePlace E × n' × n)
  let σ : USign (realSigns E (homSigns s s')) := pairHomInf (u, u')
  let normσ : ℝ := ‖(σ : Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖
  have term_le (y : L) :
      ‖if y.val = 0 then 0 else term y‖ ≤
        normσ ^ (dim + 2 * q) * (fockInner v v).re * (4 * ((d + dim : ℕ) + q)) ^ q *
          (len y)⁻¹ ^ (2 * q) := by
    calc _ ≤ ‖fockInner v (realHeisenbergOp (realCoord (x y)) (realWeil σ v))‖ := by
          rw [term_eq]
          split_ifs <;> simp [w, σ, realPairWeil, prod_mul_distrib, norm_coe]
      _ ≤ _ := norm_fockInner_realHeisenbergOp_le σ hv hQ le_rfl (hm_pos.trans_le (h_far y))
  have h_zero : term 0 = fockInner v w := by
    simp [term_eq, x, χ, finCoord, ← ZeroMemClass.zero_def, realCoord.eq_unfold, ← Pi.zero_def]
  rw [← h_zero]
  exact h_rest.norm_le_of_bounded (h_summable.hasSum.mul_left _) term_le

/-- Let `S`, `T` be hermitian spaces over `E` with signs `s`, `s'`, let `g`, `h` be points of their
adelic unitary groups, and let `a`, `b` be characters of the unitary adeles of `E` with weights `γ`,
`γ'` and tame parts `ψ`, `ψ'` (`HasWeight`). The class `WeilData E` fixes an imaginary element `j`
of `E` and a finite idele `α` that makes `Ô E` self-dual for the pairing `ψ_f(j α ᾱ z z')`. Let
`c ≠ 0` be such that `c α z` is integral for every `z` in `Ô E` that vanishes modulo `𝔪`. Let `λ` be
the first minimum of `Hom (S, T)` with the points moved by `g` and `h`, let `m > 0` satisfy
`m |Φ w c| ≤ √(2π Im (Φ w j)) λ` at all infinite places `w`, and let `q` exceed the number of
complex variables. Let `Q` be homogeneous of degree `d` under real scalings, with Fock vector `v`.

For a function `Ψ` on matrices modulo `𝔪`, the theta kernel `modKernel S T a b 𝔪 Ψ Q` sends a pair
of points `p` to `θ(ω_{a,b}(p)(v ⊗ Ψ ⊗ vac))`: the theta functional of the datum made of `v` at the
infinite places, `Ψ` at the places dividing `𝔪` and the vacuum elsewhere, moved by the Weil action
twisted by `a` and `b`. Then some `Ψ` has the property that, for all real points `u`, `u'`, this
kernel at `(g u, h u')` is within `(100 (d + 2q) / m²) ^ q (‖u‖ ‖u'‖) ^ (3q) |⟨v, v⟩|` of
`⟨v, Ω(u, u') v⟩`. Here `Ω` is the real Weil representation `realPairWeil γ γ'`, on the Fock space
for the signs `(τ, (i, k)) ↦ s' i * s k`, and `‖u‖ = maxOpNorm u` is the largest operator norm of
`u` at a place. -/
theorem exists_norm_modKernel_sub_fockInner_le [Nonempty n] [Nonempty n']
    {a b : AutChar E} {γ γ' : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {𝔪 : Modulus E} {g : G E s}
    (ha : a.HasWeight γ ψ) (hb : b.HasWeight γ' ψ') {c : E} (hc_ne : c ≠ 0)
    (hc : ∀ z : Ô E, 𝔪.reduction z = 0 → (c : 𝔸f E) * (α.val * z.val) ∈ Ô E) (h : G E s') (m : ℝ)
    (q : ℕ) (hm_pos : 0 < m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤
      √(2 * Real.pi * (Φ w j).im) * ((S.move g).hom (T.move h)).firstMinimum)
    (hq : Fintype.card (InfinitePlace E × n' × n) < q)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) {v : fockSpace (realSigns E (homSigns s s'))}
    (hv : v = polyVector (realSigns E (homSigns s s')) Q) (d : ℕ)
    (hQ : ∀ (r : ℝ) (x : InfinitePlace E × n' × n → ℂ), Q.eval (r • x) = r ^ d * Q.eval x) :
    ∃ Ψ : Matrix n' n 𝔪.ResidueRing → ℂ, ∀ (u : GInf E s) (u' : GInf E s'),
      ‖modKernel S T a b 𝔪 Ψ Q (g * (u, 1)) (h * (u', 1)) -
          fockInner v (realPairWeil γ γ' (u, u') v)‖ ≤
        maxOpNorm u' ^ (3 * q) * (100 * (d + 2 * q) / m ^ 2) ^ q * ‖fockInner v v‖ *
          maxOpNorm u ^ (3 * q) := by
  classical
  -- Take for `Ψ` the mean of the characters `traceChar t`, weighted by the conjugates of their
  -- kernels at `(g, h)`. Its kernel is a mean of products of thetas;
  -- `norm_mean_theta_sub_fockInner_le` bounds its distance from the Fock coefficient by a sum over
  -- an `m`-separated lattice.
  refine ⟨𝔼 t, conj (modKernel S T a b 𝔪 (traceChar t) Q g h) • traceChar t, fun u u' ↦ ?_⟩
  let p : G E (homSigns s s') := G.onHom (g, h)
  let V : Space E (n' × n) (homSigns s s') := (S.hom T).move p
  rw [Space.hom_move] at hm
  let L : Set (n' × n → E) := {y | c • y ∈ V.baseLattice ∧ y ≠ 0}
  let len (y : n' × n → E) : ℝ := ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖
  obtain ⟨h_far, h_summable, h_tsum⟩ : (∀ y : L, m ≤ len y) ∧
      Summable (fun y : L ↦ (len y)⁻¹ ^ (2 * q)) ∧
      ∑' y : L, (len y)⁻¹ ^ (2 * q) ≤ (5 / m) ^ (2 * q) :=
    tsum_inv_norm_realCoord_pow_le V hc_ne hm_pos hm hq
  set dim : ℕ := card (InfinitePlace E × n' × n)
  let σ : USign (realSigns E (homSigns s s')) := pairHomInf (u, u')
  let normσ : ℝ := ‖(σ : Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖
  rw [modKernel_expect_traceChar T ha hb g h Q hv u u']
  -- Sum the bounds of the terms, use `dim ≤ q`, and collect the constants: `100 = 4 * 5 ^ 2`.
  calc _
      ≤ normσ ^ (dim + 2 * q) * (fockInner v v).re * (4 * ((d + dim : ℕ) + q)) ^ q *
          ∑' y : L, (len y)⁻¹ ^ (2 * q) :=
        norm_mean_theta_sub_fockInner_le T p hc hm_pos h_far h_summable hv hQ u u'
    _ ≤ (maxOpNorm u * maxOpNorm u') ^ (q + 2 * q) * ‖fockInner v v‖ * (4 * ((d + q : ℕ) + q)) ^ q *
        (5 / m) ^ (2 * q) := by
      have one_le : 1 ≤ normσ := U.one_le_norm σ
      have normσ_le : normσ ≤ maxOpNorm u * maxOpNorm u' := norm_pairHomInf_le_mul u u'
      grw [re_le_norm, h_tsum, hq, hq, normσ_le]
    _ = _ := by
      rw [mul_assoc _ _ ((5 / m) ^ _), pow_mul (5 / m), ← mul_pow]
      push_cast
      ring

end New.Rows
