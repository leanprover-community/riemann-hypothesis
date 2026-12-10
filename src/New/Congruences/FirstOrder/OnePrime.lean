module

public import Mathlib.GroupTheory.Transfer
import Lib.General.Groups.ProfiniteCharacters
public import Lib.Weil.Unramified.HeckeGL
public import TauCeti.Algebra.Group.Units.UnitOrOne
public import Lib.LocalGL.Iwahori.ParahoricStructure
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import TauCeti.RepresentationTheory.NormDeformation.Logarithm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LineHyperplane.Transfer

/-!
# Norms, logarithms and first-order deformations of the norm

The algebra behind the family of operators at the auxiliary places. A finite group maps to a ring
`R`, and a congruence `a ≡ b` is an equality `σ a = σ b` after a ring map `σ`. The file treats the
norm `Nm` (the sum of the group elements), the coefficients of a product of first-order deformations
`Nm j + α j ∂ j` of the norms `Nm j` of the factors of a product group (the `α j` are variables
and `∂ j ∈ R`), the first entry on the stabiliser of a line in `GL_N`, and logarithms, that is,
norms weighted by a homomorphism to `ℤ/m`.

## Main definitions and results

* `New.Patching.map_top_coeff_mul_C_sub_X_mul_C_eq_zero`: the product `∏ (Nm j + α j ∂ j)` times
  any multiple of `t - α j r` has top coefficient `≡ 0` when `Nm j t = 0` and `∂ j t ≡ Nm j r`.
  The coefficients of this product and the factorisation of their multiples through the norm are
  `TauCeti.exists_empty_eq_sum_and_insert_eq_mul` and
  `TauCeti.exists_map_pow_mul_family_eq_mul_norm`.
* `New.Patching.transfer_firstEntry`: over a finite field, the transfer to `GL_N` of the first entry
  on the stabiliser of a line is the determinant.
* `New.Patching.map_cosetNorm_mul_weightedSum_mul_cosetNormInv`,
  `New.Patching.map_sub_one_mul_weightedSum_valMinAbs`: congruences for logarithms.
* `New.Patching.map_valMinAbs_eq_zero_of_shift`: a map on weights that kills all differences
  `f (· - k) - f` kills the logarithm modulo `m / (2 k)`.
* `New.Patching.cosetDerivative`, `New.Patching.exists_map_nsmul_mul_sub_one_eq_sum_mul`: the
  operator `∂` built from a logarithm on a subgroup; `n ∂ (g - 1)` is congruent to a multiple of the
  norm.

Notions from other files:
* `New.LocField w`, `New.LocInt w`, `New.ResField w`: for a finite place `w` of a number field, the
  completion `E_w`, its ring of integers `O_w` and its residue field, which has `w.q` elements.
* `New.localIntGL n w`: the subgroup `GL_n(O_w)` of `GL_n(E_w)`.
-/

@[expose] public section

/-!
## Congruences, norms and the family
-/

section NormsAndFamily

open Finset Subgroup IsComplement MulAction leftTransversals ZMod

namespace New.Patching

universe u

section Congruence

variable {R S : Type*} [Ring R] [Ring S] {σ : R →+* S} {m k : ℕ}

/-- A ring map `σ` is a reduction modulo `m / k` if it kills every `x` with `k x ∈ m R`. Then a
congruence `a ≡ b` modulo `m / k` implies `σ a = σ b`; `exists_isReductionMod` gives a `σ` for which
the converse holds. -/
def IsReductionMod (σ : R →+* S) (m k : ℕ) : Prop := ∀ x y : R, k • x = m • y → σ x = 0

/-- If `σ` is a reduction modulo `m / k` (`IsReductionMod σ m k`), then `σ` kills `m`:
`(m : S) = 0`. -/
lemma IsReductionMod.natCast_eq_zero (hσ : IsReductionMod σ m k) : (m : S) = 0 :=
  TauCeti.IsReductionMod.natCast_eq_zero (TauCeti.isReductionMod_iff.mpr hσ)

/-- Let `R` be an `O`-algebra that has no `k`-torsion, and let `μ ∈ O` satisfy `k μ = m`. There is a
ring map `σ` on `R` that is a reduction modulo `m / k` (it kills `x` if `k x ∈ m R`) and whose
kernel lies in `μ R`. -/
lemma exists_isReductionMod {O : Type*} {R : Type u} [CommRing O] [Ring R] [Algebra O R] {μ : O}
    (hμ : (k : O) * μ = (m : O)) (hk : IsSMulRegular R k) :
    ∃ (S : Type u) (_ : Ring S) (σ : R →+* S),
      IsReductionMod σ m k ∧ ∀ a b : R, σ a = σ b → ∃ y : R, a - b = μ • y := by
  obtain ⟨S, hS, σ, h_reduction, h_ker⟩ := TauCeti.exists_isReductionMod hμ hk
  exact ⟨S, hS, σ, TauCeti.isReductionMod_iff.mp h_reduction, h_ker⟩

end Congruence

section Family

variable {J R R' : Type*} [Fintype J] [DecidableEq J] [Ring R] [Ring R'] {σ : R →+* R'}
  {Γ : J → Type*} [∀ j : J, Group (Γ j)] [∀ j : J, Fintype (Γ j)]

/-- Let `σ : R → R'` be a ring map, write `a ≡ b` for `σ a = σ b` and `∂ j = der j`, and let the
commutative ring `T` map to `R` by `ac`. Let `𝒩 = ∑_S N S ∏_{i ∈ S} X i` be the polynomial over `R`
with coefficients `N S`, of degree at most one in each of the variables `X i`, which commute with
each other and with `R`. For a polynomial `P` over `T`, the coefficient of `∏_{i ∈ J} X i` in
`𝒩 P` is then the sum over `S` of `N Sᶜ` times the coefficient of `∏_{i ∈ S} X i` in `P`. Suppose
that for `j ∉ S` there is `N'` with `N S = N' Nm j` and `N (insert j S) = N' ∂ j`. If `Nm j t = 0`
and `∂ j t ≡ Nm j r`, then this coefficient is `≡ 0` for every multiple `P = G (t - X j r)`. -/
lemma map_top_coeff_mul_C_sub_X_mul_C_eq_zero {N : Finset J → R} {der : J → R} {T : Type*}
    [CommRing T] (ac : T →+* R) {Nm : J → R}
    (h_factor : ∀ (j : J) (S : Finset J), j ∉ S →
      ∃ N' : R, N S = N' * Nm j ∧ N (insert j S) = N' * der j)
    {j : J} {t r : T} (h_norm : Nm j * ac t = 0) (h_tie : σ (der j * ac t) = σ (Nm j * ac r))
    (G : MvPolynomial J T) :
    σ (∑ S : Finset J,
      N Sᶜ * ac ((G * (.C t - .X j * .C r)).coeff (∑ i ∈ S, .single i 1))) = 0 := by
  -- Pair each `S` without `j` with `insert j S`; the coefficients of `N` at the two complements
  -- differ only in the factor at `j`.
  rw [← powerset_univ, ← insert_erase (mem_univ j), sum_powerset_insert (notMem_erase j _),
    ← sum_add_distrib, map_sum]
  refine sum_eq_zero fun S hS ↦ ?_
  have hj : j ∉ S := fun h ↦ notMem_erase j _ (mem_powerset.1 hS h)
  obtain ⟨N', h_insert, h_S⟩ : ∃ N' : R, N (insert j S)ᶜ = N' * Nm j ∧ N Sᶜ = N' * der j := by
    simpa only [insert_compl_insert hj] using h_factor j (insert j S)ᶜ (by simp)
  have kill (b : T) : N' * Nm j * ac (t * b) = 0 := by
    simp [mul_assoc, ← mul_assoc (Nm j), h_norm]
  have tie (b : T) : σ (N' * der j * ac (t * b)) = σ (N' * Nm j * ac (r * b)) := by
    simpa only [map_mul, mul_assoc] using congrArg (σ N' * · * σ (ac b)) h_tie
  let b : T := G.coeff (∑ i ∈ S, .single i 1)
  let b' : T := G.coeff (∑ i ∈ insert j S, .single i 1)
  rw [map_add, coeff_mul_C_sub_X_mul_C_of_notMem G t r hj, coeff_mul_C_sub_X_mul_C_insert G t r hj,
    h_S, h_insert]
  calc σ (N' * der j * ac (t * b)) + σ (N' * Nm j * ac (t * b' - r * b))
      = σ (N' * Nm j * ac (r * b)) + σ (-(N' * Nm j * ac (r * b))) := by
        rw [tie, map_sub, mul_sub, kill, zero_sub]
    _ = 0 := by simp

/-- Let `ρ` map the product of finite groups `Γ j` to `R`, `σ : R → R'` be a ring map (writing
`a ≡ b` for `σ a = σ b`), `Nm = ∑ k, ρ k`, and `Nm j` be the sum over `Γ j`. Suppose `δ'`
commutes with `d * N (S.erase j)` and `Nm`; for `T = S.erase j`, `N T = N' Nm j` and
`N (insert j T) = N' der` for some `N'`; there is `Z` with
`n der (ρ (Pi.mulSingle j g) - 1) ≡ Nm j Z` and `δ' Nm Z = 0`; and if `j ∈ S` there is `Y` with
`d N (S.erase j) ≡ Y Nm`. Then `n (δ' d N S) (ρ (Pi.mulSingle j g) - 1) ≡ 0`. -/
private lemma map_nsmul_mul_family_mul_sub_one_eq_zero {ρ : (∀ j : J, Γ j) →* R}
    {N : Finset J → R} {der δ' d : R} {n : ℕ} (S : Finset J) {j : J} {g : Γ j}
    (hδ'dN : Commute δ' (d * N (S.erase j))) (hδ'_norm : Commute δ' (∑ k : (j : J) → Γ j, ρ k))
    (h_factor : ∃ N' : R, N (S.erase j) = N' * ∑ k : Γ j, ρ (Pi.mulSingle j k) ∧
      N (insert j (S.erase j)) = N' * der)
    (h_der : ∃ Z : R,
      σ (n • (der * (ρ (Pi.mulSingle j g) - 1))) =
        σ ((∑ k : Γ j, ρ (Pi.mulSingle j k)) * Z) ∧
        δ' * (∑ k : (j : J) → Γ j, ρ k) * Z = 0)
    (h_sub : j ∈ S →
      ∃ Y : R, σ (d * N (S.erase j)) = σ (Y * ∑ k : (j : J) → Γ j, ρ k)) :
    σ (n • (δ' * d * N S) * (ρ (Pi.mulSingle j g) - 1)) = 0 := by
  by_cases hj : j ∈ S
  · -- Write `N S = N' ∂ j`, so that `N' Nm j = N (S.erase j)`, to which the induction applies.
    obtain ⟨N', h_erase, h_S⟩ : ∃ N' : R,
        N (S.erase j) = N' * ∑ k : Γ j, ρ (Pi.mulSingle j k) ∧ N S = N' * der := by
      simpa only [insert_erase hj] using h_factor
    obtain ⟨Z, hZ, hZ_zero⟩ := h_der
    obtain ⟨Y, hY⟩ := h_sub hj
    -- `δ'` moves to the right of `N (S.erase j)` first: `Y` need not commute with it.
    have h_move : δ' * d * N (S.erase j) = d * N (S.erase j) * δ' := by
      rw [mul_assoc, hδ'dN.eq]
    calc σ (n • (δ' * d * N S) * (ρ (Pi.mulSingle j g) - 1))
        = σ (δ' * d * N') * σ (n • (der * (ρ (Pi.mulSingle j g) - 1))) := by
          simp only [h_S, ← map_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = σ (δ' * d * N (S.erase j)) * σ Z := by
          simp only [hZ, h_erase, map_mul, mul_assoc]
      _ = σ (Y * (δ' * (∑ k, ρ k) * Z)) := by
          rw [h_move, map_mul, hY, ← map_mul, ← map_mul, mul_assoc Y, ← hδ'_norm.eq]
          simp only [mul_assoc]
      _ = 0 := by rw [hZ_zero, mul_zero, map_zero]
  · -- The norm at `j` is a factor of `N S`.
    obtain ⟨N', h_erase, -⟩ := h_factor
    have h_S : N S = N' * ∑ k : Γ j, ρ (Pi.mulSingle j k) := by
      simpa only [erase_eq_of_notMem hj] using h_erase
    have norm_inv : (∑ k : Γ j, ρ (Pi.mulSingle j k)) * ρ (Pi.mulSingle j g) =
        ∑ k : Γ j, ρ (Pi.mulSingle j k) :=
      sum_monoidHom_mul (ρ.comp (MonoidHom.mulSingle Γ j)) g
    simp only [h_S, smul_mul_assoc, mul_assoc, mul_sub_one, norm_inv, sub_self, map_zero]

/-- Let `ρ` map the product of the finite groups `Γ j` to the ring `R`, and let `σ : R → R'` be a
ring map. Write `g` for `ρ g`, `Nm = ∑ g` for the norm, `Nm j` for the sum over `Γ j`,
`∂ j = der j`, and `a ≡ b` for `σ a = σ b`. Let `N S ∈ R` be indexed by the subsets `S` of `J`, with
`N ∅ = Nm`, and for `j ∉ S` let `N S = N' Nm j` and `N (insert j S) = N' ∂ j` for some `N'`, as for
the coefficients of `∏ (Nm j + α j ∂ j)` in variables `α j`. Let `∑ g⁻¹ Ψ g = n` and `δ = n² δ'`,
where `δ'` commutes with all `N S`. Suppose that each `g ∈ Γ j` has a `Z` with
`n ∂ j (g - 1) ≡ Nm j Z` and `δ' Nm Z = 0`. Then for `i ≥ #S` there is a `Y` with
`δ ^ i N S ≡ Y Nm`, and `Y = δ ^ i` if `S` is empty. -/
lemma exists_map_pow_mul_family_eq_mul_norm {ρ : (∀ j : J, Γ j) →* R} {N : Finset J → R}
    {der : J → R} {Ψ δ' : R} {n : ℕ} (hΨ : ∑ g : (j : J) → Γ j, ρ g⁻¹ * Ψ * ρ g = n)
    (hδ'N : ∀ S : Finset J, Commute δ' (N S))
    (h_empty : N ∅ = ∑ g : (j : J) → Γ j, ρ g)
    (h_factor : ∀ (j : J) (S : Finset J), j ∉ S → ∃ N' : R,
      N S = N' * ∑ g : Γ j, ρ (Pi.mulSingle j g) ∧ N (insert j S) = N' * der j)
    (h_der : ∀ (j : J) (g : Γ j), ∃ Z : R,
      σ (n • (der j * (ρ (Pi.mulSingle j g) - 1))) = σ ((∑ k : Γ j, ρ (Pi.mulSingle j k)) * Z) ∧
        δ' * (∑ k : (j : J) → Γ j, ρ k) * Z = 0)
    (S : Finset J) {i : ℕ} (hi : #S ≤ i) :
    ∃ Y : R,
      σ ((n ^ 2 • δ') ^ i * N S) = σ (Y * ∑ g : (j : J) → Γ j, ρ g) ∧
      (S = ∅ → Y = (n ^ 2 • δ') ^ i) := by
  -- Induction on `S`. For nonempty `S` write `i = e + 1`; the operator `A = n δ' δ ^ e N S` has
  -- `A (g - 1) ≡ 0`, and `n A = δ ^ (e + 1) N S` factors through the norm.
  set δ : R := n ^ 2 • δ'
  have hδ'δ : Commute δ' δ := (Commute.refl δ').smul_right (n ^ 2)
  have hδ'_norm : Commute δ' (∑ g, ρ g) := h_empty ▸ hδ'N ∅
  induction S using Finset.strongInduction generalizing i with | _ S ih
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp_all
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, i = e + 1 := ⟨i - 1, by grind⟩
  set A : R := n • (δ' * δ ^ e * N S) with hA
  have invariant (j : J) (g : Γ j) : σ (A * (ρ (Pi.mulSingle j g) - 1)) = 0 :=
    map_nsmul_mul_family_mul_sub_one_eq_zero S
      ((hδ'δ.pow_right e).mul_right (hδ'N (S.erase j)))
      hδ'_norm (h_factor j (S.erase j) (notMem_erase j S)) (h_der j g) fun hj ↦ by
        obtain ⟨Y, hY, -⟩ := ih (S.erase j) (erase_ssubset hj) (i := e)
          (by grind [card_erase_of_mem])
        exact ⟨Y, hY⟩
  have pow_mul_eq : δ ^ (e + 1) * N S = n • A := by
    rw [hA, smul_smul, ← sq, pow_succ', ← smul_mul_assoc, ← smul_mul_assoc]
  refine ⟨A * Ψ, ?_, fun h ↦ absurd h hS.ne_empty⟩
  rw [pow_mul_eq, map_nsmul_eq_mul_norm ρ hΨ invariant]

end Family

end New.Patching

end NormsAndFamily

/-!
## The first entry on the stabiliser of a line

The transfer of the first entry over a finite field; then the first entry and the determinant of
the reduction of an integral matrix, and the logarithm on the residue units.
-/

section LineStabiliserLog

open Valued Finset IsLocalRing Matrix GeneralLinearGroup SpecialLinearGroup

namespace New.Patching

section FiniteField

variable (F : Type) [Field F] (N : ℕ) [NeZero N]

/-- The stabiliser in `GL_N(F)` of the line of the first basis vector. -/
def residueLineStabilizer : Subgroup (GL (Fin N) F) := parabolic fun i : Fin N ↦ min 1 i.val

variable {F N}

/-- A matrix stabilises the line of the first basis vector if and only if its first column
vanishes below the first entry. -/
lemma mem_residueLineStabilizer {g : GL (Fin N) F} :
    g ∈ residueLineStabilizer F N ↔ ∀ i ≠ 0, g i 0 = 0 := by
  change (∀ i j : Fin N, min 1 j.val < min 1 i.val → g i j = 0) ↔ ∀ i ≠ 0, g i 0 = 0
  refine ⟨fun hg i hi ↦ hg i 0 (by grind), fun hg i j hij ↦ ?_⟩
  obtain ⟨rfl, hi⟩ : j = 0 ∧ i ≠ 0 := by grind
  simp_all

/-- If `p` stabilises the line of the first basis vector, then the first column of `h p` is the
first column of `h` times the first entry of `p`. -/
lemma mul_apply_zero_of_mem_residueLineStabilizer (h : GL (Fin N) F) {p : GL (Fin N) F}
    (hp : p ∈ residueLineStabilizer F N) (i : Fin N) : (h * p) i 0 = h i 0 * p 0 0 :=
  calc (h * p) i 0 = ∑ j : Fin N, h i j * p j 0 := Matrix.mul_apply
    _ = h i 0 * p 0 0 := Fintype.sum_eq_single 0 fun j hj ↦ by
        rw [mem_residueLineStabilizer.1 hp j hj, mul_zero]

/-- The first entry `g ↦ g 0 0`, a character of the stabiliser of the line of the first basis
vector: the scalar by which `g` acts on that line. -/
noncomputable def firstEntry : residueLineStabilizer F N →* Fˣ :=
  MonoidHom.toHomUnits
    { toFun g := (g : GL (Fin N) F) 0 0
      map_one' := by simp
      map_mul' g h := mul_apply_zero_of_mem_residueLineStabilizer (g : GL (Fin N) F) h.property 0 }

variable [Finite F]

/-- Over a finite field the transfer of the first-entry character on the stabiliser of the
first coordinate line is the determinant. -/
lemma transfer_firstEntry (g : GL (Fin N) F) :
    (firstEntry (F := F) (N := N)).transfer g = GeneralLinearGroup.det g := by
  have h_stabilizer : residueLineStabilizer F N = TauCeti.lineStabilizer F (0 : Fin N) := by
    ext h
    rw [mem_residueLineStabilizer, TauCeti.mem_lineStabilizer_iff]
  have h_transfer (P : Subgroup (GL (Fin N) F)) (χ : P →* Fˣ)
      (hP : P = TauCeti.lineStabilizer F (0 : Fin N))
      (hχ : ∀ h : P, (χ h : F) = (h : GL (Fin N) F) 0 0) :
      χ.transfer g = GeneralLinearGroup.det g := by
    subst P
    have h_char : χ = TauCeti.lineStabilizerChar F (0 : Fin N) := by
      ext h
      exact (hχ h).trans (TauCeti.coe_lineStabilizerChar_apply h).symm
    rw [h_char]
    exact DFunLike.congr_fun (TauCeti.transfer_lineStabilizerChar (0 : Fin N)) g
  exact h_transfer _ firstEntry h_stabilizer fun _ ↦ rfl

/-- Let `F` be a finite field, `l` a homomorphism from `Fˣ` to a commutative group, and `firstEntry`
the character `g ↦ g 0 0` of the stabiliser in `GL_N(F)` of the line of the first basis vector. The
transfer of `l ∘ firstEntry` to `GL_N(F)` is `l ∘ det`. -/
lemma transfer_comp_firstEntry {A : Type*} [CommGroup A] (l : Fˣ →* A) :
    (l.comp (firstEntry (N := N))).transfer = l.comp GeneralLinearGroup.det := by
  -- The transfer is a product over the cosets, and `l` commutes with products.
  ext g
  rw [MonoidHom.comp_apply, ← transfer_firstEntry, MonoidHom.transfer_def _ default,
    MonoidHom.transfer_def _ default]
  simp [Subgroup.leftTransversals.diff, map_prod]

end FiniteField

section Residue

variable {E : Type} [Field E] [NumberField E] {w : FinPlace E}

/-- The reduction of a unit of `O_w` as a unit of the residue field, and `1` for the other elements
of `E_w`. -/
noncomputable def residueUnit (x : LocField w) : (ResField w)ˣ :=
  Units.unitOrOne (residueOrZero x)

/-- A unit `x` of the residue field `ResField w` that is the reduction of a local integer
`y : LocInt w` equals `residueUnit z`, where `z : LocField w` is `y` seen in `E_w`. -/
lemma eq_residueUnit {x : (ResField w)ˣ} {y : LocInt w} {z : LocField w}
    (hx : x = residue (LocInt w) y) (hy : (y : LocField w) = z) : x = residueUnit z := by
  have x_eq : (x : ResField w) = residueOrZero z := by rw [hx, ← hy, residueOrZero_coe]
  rw [residueUnit, ← x_eq, Units.unitOrOne_val]

/-- The reduction of `g ∈ GL_N(O_w)` lies in a subgroup `H` if and only if `g` lies in the open
subgroup `residuePreimage P H hP`, for any property `P` that describes the preimage of `H`. -/
lemma reduceGL_mem_iff_mem_residuePreimage {N : ℕ} {P : GL (Fin N) (LocField w) → Prop}
    {H : Subgroup (GL (Fin N) (ResField w))}
    {hP : ∀ k : localIntGL (Fin N) w, reduceGL k ∈ H ↔ P k} {g : localIntGL (Fin N) w} :
    reduceGL g ∈ H ↔ (g : GL (Fin N) (LocField w)) ∈ residuePreimage P H hP :=
  (hP g).trans (and_iff_right g.property).symm

/-- The reduction of `g ∈ GL_N(O_w)` belongs to the residue line stabiliser if and only if
`g` belongs to the corresponding block parahoric. For positive `N`, the blocks have sizes
`1` and `N - 1`. -/
lemma reduceGL_mem_residueLineStabilizer_iff {N : ℕ} {g : localIntGL (Fin N) w} :
    reduceGL g ∈ residueLineStabilizer (ResField w) N ↔
      (g : GL (Fin N) (LocField w)) ∈ blockParahoric (min 1) := by
  unfold residueLineStabilizer blockParahoric
  exact reduceGL_mem_iff_mem_residuePreimage

/-- If the reduction of `g ∈ GL_N(O_w)` stabilises the line of the first basis vector, then its
first entry is the reduction of the first entry of `g`. -/
lemma firstEntry_reduceGL {N : ℕ} [NeZero N] {g : localIntGL (Fin N) w}
    (hg : reduceGL g ∈ residueLineStabilizer (ResField w) N) :
    firstEntry ⟨reduceGL g, hg⟩ = residueUnit ((g : GL (Fin N) (LocField w)) 0 0) :=
  eq_residueUnit rfl rfl

/-- The determinant of the reduction of `g ∈ GL_N(O_w)` is the reduction `residueUnit` of the
determinant of `g`, a unit of `O_w`. -/
lemma det_reduceGL {N : ℕ} (g : localIntGL (Fin N) w) :
    GeneralLinearGroup.det (reduceGL g) = residueUnit (g : GL (Fin N) (LocField w)).val.det :=
  eq_residueUnit (RingHom.map_det ..).symm (𝒪[LocField w].subtype.map_det _)

/-- If `g ∈ GL_N(O_w)` lies in the pro-`p` Iwahori subgroup (its reduction is upper triangular with
ones on the diagonal), then the reduction has determinant `1` and first entry `1`. -/
lemma det_firstEntry_reduceGL_eq_one_of_mem_proIwahori {N : ℕ} [NeZero N] {g : localIntGL (Fin N) w}
    (hg : (g : GL (Fin N) (LocField w)) ∈ proIwahori) :
    GeneralLinearGroup.det (reduceGL g) = 1 ∧
      ∀ h_mem : reduceGL g ∈ residueLineStabilizer (ResField w) N,
        firstEntry ⟨reduceGL g, h_mem⟩ = 1 := by
  have entries : ∀ i j : Fin N, j ≤ i →
      reduceGL g i j = (1 : Matrix (Fin N) (Fin N) (ResField w)) i j :=
    (reduceGL_mem_iff_mem_residuePreimage.2 hg : reduceGL g ∈ unitriangular id (ResField w))
  exact ⟨Units.ext (det_eq_one_of_unitriangular entries),
    fun _ ↦ Units.ext ((entries 0 0 le_rfl).trans (one_apply_eq 0))⟩

/-- Let `q = w.q` be the order of the residue field at `w`, let `m ∣ q - 1`, and let `z` generate
the residue units. There is a logarithm modulo `m` to the base `z`: a homomorphism from the residue
units to `ℤ/m` that sends `z` to `1`. -/
lemma exists_residue_log {m : ℕ} (hm : m ∣ w.q - 1) {z : (ResField w)ˣ}
    (hz : ∀ x : (ResField w)ˣ, x ∈ Subgroup.zpowers z) :
    ∃ ind : (ResField w)ˣ →* Multiplicative (ZMod m), ind z = .ofAdd 1 := by
  apply exists_zmod_log_of_dvd_orderOf hz
  rwa [orderOf_eq_card_of_forall_mem_zpowers hz, Nat.card_units, card_ResField]

end Residue

end New.Patching

end LineStabiliserLog

/-!
## Logarithms
-/

section Logarithms

open Finset Subgroup IsComplement MulAction leftTransversals ZMod

namespace New.Patching

variable {Γ R S : Type*} [Group Γ] [Fintype Γ] [Ring R] [Ring S]
variable {m : ℕ} (ρ : Γ →* R) {σ : R →+* S}

/-- The weighted norm `∑ f (c g) ρ g` for a homomorphism `c : Γ → ℤ/m`, as an additive function of
the weight `f : ℤ/m → ℤ`. The weight `1` gives the norm; the weight `valMinAbs`, which lifts
`ℤ/m` to `ℤ`, gives the logarithm of `c`. -/
def weightedSum (c : Γ →* Multiplicative (ZMod m)) : (ZMod m → ℤ) →+ R :=
  .mk' (fun f ↦ ∑ g : Γ, f (c g).toAdd • ρ g) (by simp [add_smul, sum_add_distrib])

/-- The weighted sum operator evaluates to `∑ g : Γ, f (c g).toAdd • ρ g`. -/
lemma weightedSum_apply (c : Γ →* Multiplicative (ZMod m)) (f : ZMod m → ℤ) :
    weightedSum ρ c f = ∑ g : Γ, f (c g).toAdd • ρ g := rfl

private lemma weightedSum_eq_weightedNorm (c : Γ →* Multiplicative (ZMod m)) :
    weightedSum ρ c = TauCeti.weightedNorm ρ c := by
  ext f
  rw [weightedSum_apply, TauCeti.weightedNorm_apply]

/-- The weighted sum at the trivial weight `1` is the plain sum `∑ g : Γ, ρ g`. -/
lemma weightedSum_one (c : Γ →* Multiplicative (ZMod m)) : weightedSum ρ c 1 = ∑ g : Γ, ρ g := by
  rw [weightedSum_eq_weightedNorm, TauCeti.weightedNorm_one]

/-- Left multiplication by `ρ g` shifts the weight of the weighted norm `∑ f (c h) ρ h` by
`c g`. -/
lemma mul_weightedSum (c : Γ →* Multiplicative (ZMod m)) (f : ZMod m → ℤ) (g : Γ) :
    ρ g * weightedSum ρ c f = weightedSum ρ c (fun x : ZMod m ↦ f (x - (c g).toAdd)) := by
  simpa only [weightedSum_eq_weightedNorm] using TauCeti.mul_weightedNorm ρ c f g

/-- Right multiplication by `ρ g` shifts the weight of the weighted norm `∑ f (c h) ρ h` by
`c g`. -/
lemma weightedSum_mul (c : Γ →* Multiplicative (ZMod m)) (f : ZMod m → ℤ) (g : Γ) :
    weightedSum ρ c f * ρ g = weightedSum ρ c (fun x : ZMod m ↦ f (x - (c g).toAdd)) := by
  simpa only [weightedSum_eq_weightedNorm] using TauCeti.weightedNorm_mul ρ c f g

open scoped Classical in
/-- The sum `∑ ρ h` over the fixed representatives `h` of `Γ / H`, namely the elements `η.out` that
`Quotient.out` chooses in the cosets `η`. -/
noncomputable def cosetNorm (H : Subgroup Γ) : R := ∑ η : Γ ⧸ H, ρ η.out

open scoped Classical in
/-- The sum `∑ ρ h⁻¹` over the fixed representatives `h` of `Γ / H`. A sum `∑ f p ρ p` over `H`,
times this sum, is the sum over `Γ` in which `ρ (p h⁻¹)` has the weight `f p`. -/
noncomputable def cosetNormInv (H : Subgroup Γ) : R := ∑ η : Γ ⧸ H, ρ η.out⁻¹

/-- The derivative `∂ = -(∑ ρ h) B(valMinAbs) (∑ ρ h⁻¹)` attached to an additive map `B` on weights
`ℤ/m → ℤ`, where `h` runs over the fixed representatives of `Γ / H`. For the weighted norm `B` of a
homomorphism `a : H → ℤ/m`, the middle factor is the logarithm of `a`. -/
noncomputable def cosetDerivative (H : Subgroup Γ) (B : (ZMod m → ℤ) →+ R) : R :=
  -(cosetNorm ρ H * B valMinAbs * cosetNormInv ρ H)

private lemma cosetNorm_eq_tau (H : Subgroup Γ) : cosetNorm ρ H = TauCeti.cosetNorm ρ H := by
  rw [cosetNorm, TauCeti.cosetNorm_def]

private lemma cosetNormInv_eq_tau (H : Subgroup Γ) :
    cosetNormInv ρ H = TauCeti.cosetNormInv ρ H := by
  rw [cosetNormInv, TauCeti.cosetNormInv_def]

private lemma cosetDerivative_eq_tau {H : Subgroup Γ} (B : (ZMod m → ℤ) →+ R) :
    cosetDerivative ρ H B = TauCeti.cosetDerivative ρ H B := by
  rw [cosetDerivative, TauCeti.cosetDerivative_def, cosetNorm_eq_tau, cosetNormInv_eq_tau]

variable {H : Subgroup Γ} [Fintype H]

/-- Let `ρ` map the finite group `Γ` to the ring `R`, and let `σ : R → S` be a ring map with `m = 0`
in `S`. For a homomorphism `c` to `ℤ/m` let `L c = ∑ valMinAbs (c g) ρ g` be its logarithm, the
`weightedSum` for the lift `valMinAbs : ℤ/m → ℤ`. For `a : H → ℤ/m` on a subgroup `H`, the elements
`(∑ ρ h) (L a) (∑ ρ h⁻¹)` and `L a.transfer` have the same image under `σ`, where `h` runs over the
fixed representatives of `Γ / H` and `a.transfer` is the transfer of `a` from `H` to `Γ`. -/
lemma map_cosetNorm_mul_weightedSum_mul_cosetNormInv (hm : (m : S) = 0)
    (a : H →* Multiplicative (ZMod m)) :
    σ (cosetNorm ρ H * weightedSum (ρ.comp H.subtype) a valMinAbs * cosetNormInv ρ H) =
      σ (weightedSum ρ a.transfer valMinAbs) := by
  simpa only [cosetNorm_eq_tau, cosetNormInv_eq_tau, weightedSum_eq_weightedNorm] using
    TauCeti.map_cosetNorm_mul_weightedNorm_mul_cosetNormInv ρ hm a

/-- Let `ρ` map the finite group `Γ` to the ring `R`, and let `σ : R → S` be a ring map with `m = 0`
in `S`. Let `L = ∑ valMinAbs (c g) ρ g` be the logarithm of a homomorphism `c : Γ → ℤ/m` that sends
`γ` to the generator `1`. Then `(ρ γ - 1) L` and `-∑ ρ g` have the same image under `σ`. -/
lemma map_sub_one_mul_weightedSum_valMinAbs (hm : (m : S) = 0) (c : Γ →* Multiplicative (ZMod m))
    {γ : Γ} (hγ : c γ = .ofAdd 1) :
    σ ((ρ γ - 1) * weightedSum ρ c valMinAbs) = -σ (∑ g : Γ, ρ g) := by
  simpa only [weightedSum_eq_weightedNorm] using
    TauCeti.map_sub_one_mul_weightedNorm_valMinAbs ρ hm c hγ

/-- Let `σ` be a reduction modulo `m / (2 k)`, that is, let it kill every `x` with `2 k x ∈ m R`.
If an additive map `C` on weights `ℤ/m → ℤ` kills every `f (· - k) - f`, then `σ` kills its value
at the weight `valMinAbs`. -/
lemma map_valMinAbs_eq_zero_of_shift {k : ℕ} (hσ : IsReductionMod σ m (2 * k))
    (C : (ZMod m → ℤ) →+ R) (hC : ∀ f : ZMod m → ℤ, C ((fun x : ZMod m ↦ f (x - k)) - f) = 0) :
    σ (C valMinAbs) = 0 :=
  TauCeti.map_valMinAbs_eq_zero_of_shift (TauCeti.isReductionMod_iff.mpr hσ) C hC

/-- Let `ρ` map the finite group `Γ` to the ring `R`, and let `σ : R → S` be a ring map with `m = 0`
in `S`. Let `a : H → ℤ/m` be a homomorphism on a subgroup `H`, let `B` be an additive map on weights
`ℤ/m → ℤ` such that right multiplication by `p ∈ H` shifts the weight by `a p`, and let
`∂ = cosetDerivative ρ H B` be `-(∑ h) B(valMinAbs) (∑ h⁻¹)`, with `h` running over the fixed
representatives of `Γ / H`. Let `H` fix `B 1` from the left, let `∑ p⁻¹ Ψ p = n` over `H`, and let
`L g = L` for all `g` and `L (B 1) = 0`. If `R` has no `#H`-torsion, then `n ∂ (g - 1) ≡ Nm Z` for
some `Z` with `L Z = 0`. -/
lemma exists_map_nsmul_mul_sub_one_eq_sum_mul (hm : (m : S) = 0) (a : H →* Multiplicative (ZMod m))
    (B : (ZMod m → ℤ) →+ R)
    (hB : ∀ (f : ZMod m → ℤ) (p : H), B f * ρ p = B fun x : ZMod m ↦ f (x - (a p).toAdd))
    (hB_fixed : ∀ p : H, ρ p * B 1 = B 1) {Ψ L : R} {n : ℕ}
    (hΨ : ∑ p : H, ρ ↑p⁻¹ * Ψ * ρ p = n) (hL : ∀ g : Γ, L * ρ g = L) (hLB : L * B 1 = 0)
    (h_regular : IsSMulRegular R (Fintype.card H)) (g : Γ) :
    ∃ Z : R,
      σ (n • (cosetDerivative ρ H B * (ρ g - 1))) = σ ((∑ k : Γ, ρ k) * Z) ∧
      L * Z = 0 := by
  simpa only [cosetDerivative_eq_tau] using
    TauCeti.exists_map_nsmul_mul_sub_one_eq_sum_mul ρ hm a B hB hB_fixed hΨ hL hLB h_regular g

end New.Patching

end Logarithms
