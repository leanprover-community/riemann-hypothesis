module

import Mathlib.Algebra.Order.Star.Int
import TauCeti.NumberTheory.ThetaLift.UpOperator
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift -- shake: keep (needed public by an exposed definition)
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.General.LinearAlgebra.TensorChains

/-!
# Direct and mirror data modulo `N`, and the operator `Up`

Let `P` contain one place of each conjugate pair above the split prime `N` of the CM field `E`. A
marked lattice at `P` is a lattice `L` with a vector `ε` of `L / N L` that is non-zero at every
place. Everything here is written in a basis of `L` whose last vector lifts `ε`, at all places of
`P` at once:
* the stabiliser of `(L, ε)` is `mirabolic`, and `diagNInv` takes `L` to `L⁺ = L + 𝒪 ε / N`;
* the direct datum `1[S L ⊆ L', S ε = ε']` is `directDatum`; in bases of `L⁺` and `L'⁺` it is
  `lastRowDatum`;
* the mirror datum `1[S L ⊆ L'⁺] ψ_N (u' (S ε))`, where `u'` is the linear form on `L'⁺` with kernel
  `L'` and `u' (ε' / N) = 1`, is `mirrorDatum` in bases of `L` and `L'⁺`;
* the operator `Up`, which replaces `L` by `L⁺` and sums against `ψ_N` over the primitive vectors
  with unit last entry, is `upOperator`.

A `LiftLaw` records how a lift depends on its datum. On ramified vectors the following hold. A
mirror lift, moved by `diagNInv`, is `Up` after a direct lift, and `Up` moves through a direct lift
up to the factor `γ` of its law. A glued double lift is the number of primitive vectors times a
mirror lift after a direct lift; hence, moved by `diagNInv`, it is a scalar times two direct lifts
after `Up`. So a chain of glued double lifts is a scalar times a chain of direct lifts after a power
of `Up`.

Notions from other files:
* `FinPlace E` is the set of finite places of `E`, `star w` the conjugate place, `LocField w` the
  completion `E_w` with valuation `v` (integral means `v x ≤ 1`) and `ResField w` its residue field.
* `LocProd P` is the product of the `E_w` over `w ∈ P`, and `O` is its ring of integers.
* `stdLattice.selfDualAddChar E` is the additive character of the finite adeles `𝔸f E` fixed by the
  Weil data.
* `liftIntegralFn r f` is `S ↦ f (r S)` on integral matrices `S` and zero elsewhere.
* `compUpTo f j` is the composite `f (j - 1) ∘ ⋯ ∘ f 0` of a chain of linear maps.
-/

@[expose] public section

noncomputable section

namespace New

open Matrix Finset Function MulAction GeneralLinearGroup Exchange SemilocalField Valued WithZero

section

variable {E n n' n'' : Type} [Field E] [CMType E]
  {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] [Fintype n'']

/-- `P` consists of one place of each pair `w, w̄` above `N`; these places are unramified of degree
one. -/
class IsSplitLevel (P : Finset (FinPlace E)) (N : outParam ℕ) : Prop where
  /-- The conjugate of a place in `P` is not in `P`; in particular the places in `P` are split. -/
  star_notMem : ∀ w ∈ P, star w ∉ P
  /-- The residue field at each place in `P` has `N` elements. -/
  q_eq : ∀ w ∈ P, w.q = N
  /-- `N` is a uniformiser at each place in `P`. -/
  protected v_natCast : ∀ w ∈ P, v (N : LocField w) = exp (-1)
  /-- The places above `N` are those in `P` and their conjugates. -/
  natCast_mem_iff (w : FinPlace E) : ↑N ∈ w.asIdeal ↔ w ∈ P ∨ star w ∈ P

/-- The finite adele that is `y w / N` at `w ∈ P`, with `y w` read in `[0, N)`, and `0`
elsewhere. -/
def residueOverN {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)}
    (y : P → ZMod N) : 𝔸f E := adeleOfLocal P fun w : P ↦ (y w).val / N

open scoped Classical in
omit [Fact N.Prime] in
@[simp] lemma residueOverN_apply {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)}
    (y : P → ZMod N) (w : FinPlace E) :
    residueOverN y w = if h : w ∈ P then ((y ⟨w, h⟩).val / N : LocField w) else 0 := rfl

omit [Fact N.Prime] in
/-- The adele `residueOverN y` is supported on `P`, so the idempotent `idem P` (which is `1` at the
places of `P` and `0` elsewhere) fixes it. -/
lemma idem_mul_residueOverN {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)}
    (y : P → ZMod N) : idem P * residueOverN y = residueOverN y := by
  refine DFunLike.ext _ _ fun w ↦ ?_
  by_cases hw : w ∈ P <;> simp [hw]

namespace IsSplitLevel

open scoped Classical in
variable (n S) in
/-- The matrix `diag (1, …, 1, N)` at the places of `P` that lie in `S`, and `1` at the others. -/
def diagN : GL (n ⊕ Unit) (LocProd P) :=
  diagGL fun i : n ⊕ Unit ↦ if i.isLeft then 1 else
    MulEquiv.piUnits.symm fun w : P ↦ if ↑w ∈ S then .mk0 N NeZero.out else 1

variable [Λ : IsSplitLevel P N] (π : Rep ℂ (GL (n ⊕ Unit) (LocProd P)))
  (π' : Rep ℂ (GL (n' ⊕ Unit) (LocProd P)))

/-- The residue field at a place of `P` is `ℤ / N`. -/
def residueEquiv (w : P) : ResField w.val ≃+* ZMod N :=
  letI : Fintype (ResField w.val) := Fintype.ofFinite (ResField w.val)
  (ZMod.ringEquivOfPrime (ResField w.val) Fact.out (by simp [← card_ResField, ← Λ.q_eq w])).symm

/-- Reduction modulo `N` of the integers at `P`. -/
def reduction : O (F := LocProd P) →+* (P → ZMod N) :=
  RingHom.pi fun w : P ↦ (Λ.residueEquiv w).toRingHom.comp (residueAt w)

/-- An integer `x` at `P` reduces to `c` modulo `N` exactly if `(x - c) / N` is integral at each
place `w` of `P`, where `c w` is read in `[0, N)`. -/
lemma reduction_eq_iff {x : O (F := LocProd P)} {c : P → ZMod N} :
    Λ.reduction x = c ↔ ∀ w : P, v (((x : LocProd P) w - (c w).val) / N) ≤ 1 := by
  -- At each place, `x - c` has residue `0` exactly if its valuation is below `1`, that is, at most
  -- the valuation of the uniformiser `N`.
  refine funext_iff.trans (forall_congr' fun w ↦ ?_)
  calc Λ.reduction x w = c w
      ↔ Λ.residueEquiv w (residueAt w (x - (c w).val)) = 0 := by
        rw [(residueAt w).map_sub, (residueEquiv w).map_sub, map_natCast (residueAt w),
          map_natCast (residueEquiv w), ZMod.natCast_zmod_val, sub_eq_zero]
        rfl
    _ ↔ v ((x : LocProd P) w - (c w).val) < 1 :=
        (residueEquiv w).map_eq_zero_iff.trans (residueAt_eq_zero w)
    _ ↔ v (((x : LocProd P) w - (c w).val) / N) ≤ 1 := by
        simp [Λ.v_natCast, div_le_iff₀, ← lt_mul_exp_iff_le, ← exp_add]

instance : IsLocalHom Λ.reduction := ⟨by simp [reduction, Pi.isUnit_iff]⟩

/-- The reduction homomorphism `Λ.reduction` modulo `N` is surjective. -/
lemma reduction_surjective : Surjective Λ.reduction := by
  intro y
  have h_int : (fun w : P ↦ ((y w).val : LocField w.val)) ∈ O (F := LocProd P) :=
    mem_O_locProd.2 fun w ↦ (v.mem_integer_iff _).1 (natCast_mem v.integer (y w).val)
  exact ⟨⟨_, h_int⟩, by simp [reduction_eq_iff]⟩

/-- The inclusion of the integral invertible matrices into all invertible matrices at `P`. -/
abbrev inclGL {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} :
    GL n (O (F := LocProd P)) →* GL n (LocProd P) :=
  GeneralLinearGroup.map (O (F := LocProd P)).subtype

/-- Reduction modulo `N` of integral invertible matrices. -/
abbrev reductionGL : GL n (O (F := LocProd P)) →* GL n (P → ZMod N) :=
  GeneralLinearGroup.map Λ.reduction

/-- A section of `reductionGL`. -/
abbrev liftGL : GL n (P → ZMod N) → GL n (O (F := LocProd P)) :=
  surjInv (Matrix.GeneralLinearGroup.map_surjective Λ.reduction reduction_surjective)

/-- The matrix reduction `reductionGL` retracts the section `Λ.liftGL`:
`reductionGL (Λ.liftGL k) = k`. -/
lemma reductionGL_liftGL (k : GL n (P → ZMod N)) : reductionGL (Λ.liftGL k) = k := surjInv_eq _ k

/-- The matrix `diag (1, …, 1, N⁻¹)` at all places of `P`. -/
abbrev diagNInv : GL (n ⊕ Unit) (LocProd P) := (diagN (N := N) n P)⁻¹

variable [WeilData E] in
/-- The character `ψ_N (y) = ψ (-y / N)` of the residues at `P`, where `ψ` is the additive character
`stdLattice.selfDualAddChar E` of the finite adeles and `y / N` is the adele `residueOverN y`. -/
def psiN (y : P → ZMod N) : ℂ := stdLattice.selfDualAddChar E (-residueOverN y)

/-- The last basis vector modulo `N`. -/
abbrev lastBasisVector : n ⊕ Unit → P → ZMod N := Pi.single (.inr ()) 1

/-- A vector whose last entry is a unit is both the last column and the last row of an invertible
matrix. -/
lemma exists_GL_last_col_and_row {R : Type*} [CommRing R] :
    ∃ k : (n ⊕ Unit → R) → GL (n ⊕ Unit) R, ∀ y : n ⊕ Unit → R, IsUnit (y (.inr ())) →
      (k y).val.col (.inr ()) = y ∧ (k y).val.row (.inr ()) = y := by
  classical
  -- For `y` with unit last entry `u`, multiply the identity with last column `y` by the identity
  -- with last row `u⁻¹ • y`; the determinants are `u` and `1`.
  have det_unit (y : n ⊕ Unit → R) (h : IsUnit (y (.inr ()))) :
      IsUnit (updateCol 1 (Sum.inr ()) y * updateRow 1 (Sum.inr ()) (h.unit⁻¹.val • y)).det := by
    simp [← cramer_apply, ← cramer_transpose_apply, h]
  refine ⟨fun y ↦ if h : IsUnit (y (.inr ())) then mk'' _ (det_unit y h) else 1, fun y h ↦ ?_⟩
  -- The second factor has the last basis vector as its last column, and the last row of the first
  -- factor is `u` times that vector.
  constructor <;> ext a <;> simp [h, Matrix.mul_apply, ← mul_assoc]

/-- For `y` with unit last entry, an integral invertible matrix whose last column and last row are
both `y` modulo `N`. -/
def lastRowColGL (y : n ⊕ Unit → P → ZMod N) : GL (n ⊕ Unit) (O (F := LocProd P)) :=
  Λ.liftGL (exists_GL_last_col_and_row.choose y)

/-- If the last entry of `y` is a unit, then `y` is both the last column and the last row of
`lastRowColGL y` modulo `N`. -/
lemma lastRowColGL_col_and_row {y : n ⊕ Unit → P → ZMod N} (hy : IsUnit (y (.inr ()))) :
    (reductionGL (Λ.lastRowColGL y)).val.col (.inr ()) = y ∧
      (reductionGL (Λ.lastRowColGL y)).val.row (.inr ()) = y := by
  simpa only [lastRowColGL, reductionGL_liftGL] using exists_GL_last_col_and_row.choose_spec y hy

/-- If the last entry of `y` is a unit, then `lastRowColGL y` takes the last basis vector to `y`
modulo `N`. -/
lemma lastRowColGL_smul_lastBasisVector {y : n ⊕ Unit → P → ZMod N} (hy : IsUnit (y (.inr ()))) :
    reductionGL (Λ.lastRowColGL y) • lastBasisVector = y := by
  simpa [Units.smul_def] using (lastRowColGL_col_and_row hy).left

/-- If the last entry of `y` is a unit, then `lastRowColGL y`, acting on row vectors, takes the last
basis vector to `y` modulo `N`. -/
lemma lastBasisVector_vecMul_lastRowColGL {y : n ⊕ Unit → P → ZMod N} (hy : IsUnit (y (.inr ()))) :
    lastBasisVector ᵥ* (reductionGL (Λ.lastRowColGL y)).val = y := by
  simpa using (lastRowColGL_col_and_row hy).right

open scoped Classical in
variable [WeilData E] in
/-- The operator `Up = π (D) ∑ y, ψ_N (y_last) π (lastRowColGL y)`, where `D = diagNInv` and `y`
runs over the vectors modulo `N` whose last entry `y_last` is a unit. The matrix `D` replaces the
standard lattice by the lattice enlarged by the last basis vector divided by `N`. -/
def upOperator : Module.End ℂ π :=
  π.ρ (diagNInv (P := P) (N := N)) * ∑ y : n ⊕ Unit → P → ZMod N with IsUnit (y (.inr ())),
    psiN (y (.inr ())) • π.ρ (inclGL (lastRowColGL y))

/-- The integral invertible matrices whose last column is the last basis vector modulo `N`: the
stabiliser of the standard lattice marked with that vector. -/
def mirabolic : Subgroup (GL (n ⊕ Unit) (LocProd P)) :=
  ((stabilizer (GL (n ⊕ Unit) (P → ZMod N)) (lastBasisVector : n ⊕ Unit → P → ZMod N)).comap
    Λ.reductionGL).map inclGL

/-- An integral invertible matrix that fixes the last basis vector modulo `N` lies in `mirabolic`,
and every element of `mirabolic` has this form. -/
lemma mem_mirabolic {g : GL (n ⊕ Unit) (LocProd P)} :
    g ∈ Λ.mirabolic ↔ ∃ k : GL (n ⊕ Unit) (O (F := LocProd P)),
      Λ.reductionGL k • (lastBasisVector : n ⊕ Unit → P → ZMod N) = lastBasisVector ∧
      inclGL k = g :=
  Iff.rfl

/-- A vector is ramified if at each place `w` of `P` it has the form `ψ - x ψ` for an integral unit
scalar `x` that is `1` modulo `N` at the other places. A vector that is fixed by the scalars
congruent to `1` modulo `N` has this form if its mean over the unit scalars at each `w` is zero.
The lift laws use only this form. -/
def ramified : Set π :=
  {φ : π | ∀ w : P, ∃ x : (O (F := LocProd P))ˣ, (∀ w' : P, w' ≠ w → Λ.reduction x w' = 1) ∧
    φ ∈ (1 - π.ρ (inclGL (scalar (n ⊕ Unit) x))).range}

/-- A function of matrices modulo `N`, as a function of integral matrices at `P`, extended by
zero. -/
@[simps! -isSimp] abbrev liftFn :
    (Matrix n' n (P → ZMod N) → ℂ) →ₗ[ℂ] Matrix n' n (LocProd P) → ℂ :=
  liftIntegralFn Λ.reduction

/-- Applying `liftFn` to `T ↦ f (reductionGL b * T * reductionGL a)` gives
`T ↦ liftFn f (inclGL b * T * inclGL a)`, for integral invertible matrices `a`, `b`. -/
lemma liftFn_comp_mul (f : Matrix n' n (P → ZMod N) → ℂ) (a : GL n (O (F := LocProd P)))
    (b : GL n' (O (F := LocProd P))) :
    (Λ.liftFn fun T : Matrix n' n (P → ZMod N) ↦
        f ((reductionGL b).val * T * (reductionGL a).val)) =
      fun T : Matrix n' n (LocProd P) ↦ Λ.liftFn f ((inclGL b).val * T * (inclGL a).val) :=
  funext fun _ ↦ (liftIntegralFn_mul Λ.reduction f a b).symm

/-- At an integral invertible matrix `k`, `liftFn f` (the function `f` of matrices modulo `N`, read
on matrices at `P`) takes the value of `f` at `reductionGL k`, i.e. `k` modulo `N`. -/
lemma liftFn_inclGL (f : Matrix n n (P → ZMod N) → ℂ) (k : GL n (O (F := LocProd P))) :
    Λ.liftFn f (inclGL k).val = f (reductionGL k).val :=
  dite_eq_left fun i j ↦ (k.val i j).property

/-- The indicator of the integral matrices whose last row is the last basis vector modulo `N`. -/
def lastRowDatum : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
    if T (.inr ()) = lastBasisVector then 1 else 0

/-- The indicator of the integral matrices whose last column is `y` modulo `N`. -/
def lastColDatum (y : n' → P → ZMod N) : Matrix n' (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.liftFn fun T : Matrix n' (n ⊕ Unit) (P → ZMod N) ↦ if Tᵀ (.inr ()) = y then 1 else 0

section

variable [WeilData E]

/-- On integral matrices, `ψ_N` of the last row paired with `y`. -/
def charDatum (y : n → P → ZMod N) : Matrix (n' ⊕ Unit) n (LocProd P) → ℂ :=
  Λ.liftFn fun T : Matrix (n' ⊕ Unit) n (P → ZMod N) ↦ psiN (T (.inr ()) ⬝ᵥ y)

/-- The direct datum: the indicator of the integral matrices whose last column is the last basis
vector modulo `N`. For marked lattices `(L, ε)`, `(L', ε')` it is `1[S L ⊆ L', S ε = ε']`. -/
abbrev directDatum : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.lastColDatum lastBasisVector

/-- The mirror datum: `ψ_N` of the corner entry modulo `N` on integral matrices, zero elsewhere. For
marked lattices `(L, ε)`, `(L', ε')` it is `1[S L ⊆ L'⁺] ψ_N (u' (S ε))` in bases of `L` and
`L'⁺ = L' + 𝒪 ε' / N`, where `u'` is the last coordinate on `L'⁺` modulo `N`. -/
abbrev mirrorDatum : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.charDatum lastBasisVector

/-- The glued datum of a double lift: on pairs of integral matrices, `ψ_N` of the corner entry of
the product `R T`. -/
def gluedDatum (T : Matrix n' (n ⊕ Unit) (LocProd P))
    (R : Matrix (n'' ⊕ Unit) n' (LocProd P)) : ℂ :=
  Λ.liftFn (fun T' : Matrix n' (n ⊕ Unit) (P → ZMod N) ↦ Λ.charDatum (T'ᵀ (.inr ())) R) T

open scoped Classical in
omit [DecidableEq n] in
/-- The glued datum, sorted by the last column `y` of the first matrix modulo `N`: it is the sum of
the indicator `lastColDatum y` at `T` times the character `charDatum y` at `R`. -/
lemma gluedDatum_eq_sum (T : Matrix n' (n ⊕ Unit) (LocProd P))
    (R : Matrix (n'' ⊕ Unit) n' (LocProd P)) :
    Λ.gluedDatum T R = ∑ y : n' → P → ZMod N, Λ.lastColDatum y T * Λ.charDatum y R := by
  simp only [gluedDatum, lastColDatum, liftFn_apply]
  split_ifs <;> simp [-transpose_of]

end

open scoped Classical in
/-- The vectors modulo `N` that are non-zero at every place of `P`. -/
abbrev primitiveVectors (n : Type) [Fintype n] [DecidableEq n] : Finset (n → P → ZMod N) :=
  {y : n → P → ZMod N | ∀ w : P, ∃ a : n, IsUnit (y a w)}

/-- The rules for a lift `L Ψ` from `π` to `π'` that is linear in its datum `Ψ`, a function on
matrices at `P`; the constant `γ` is the cost of the change of lattices `diagNInv`. -/
structure LiftLaw (L : (Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π →ₗ[ℂ] π') (γ : ℂ) :
    Prop where
  /-- Integral invertible matrices move between the datum and the two representations with no
  factor. -/
  integral_equivariant (a : GL (n ⊕ Unit) (O (F := LocProd P)))
    (b : GL (n' ⊕ Unit) (O (F := LocProd P)))
    (f : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ℂ) (φ : π) :
    π'.ρ (inclGL b) (L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
      f ((reductionGL b).val * T * (reductionGL a).val)) (π.ρ (inclGL a) φ)) = L (liftFn f) φ
  /-- Passing in the direct datum from bases of the enlarged lattices (`lastRowDatum`) to bases of
  the original lattices (`directDatum`) costs the factor `γ`. -/
  diagNInv_lastRowDatum (φ : π) :
    π'.ρ (diagNInv (P := P) (N := N)) (L lastRowDatum φ) =
        γ • L directDatum (π.ρ (diagNInv (P := P) (N := N)) φ)

variable {π π'} {φ : π}
  {L : (Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π →ₗ[ℂ] π'} {γ : ℂ}

/-! ## Passing to the residue-ring lift law

Composing a lift with `liftFn` lets the generic identities over the residue ring apply to
the local matrix data. -/

private lemma lastRowColGL_isUpFamily :
    TauCeti.ThetaLift.IsUpFamily Λ.reduction (.inr () : n ⊕ Unit) Λ.lastRowColGL where
  col_eq _ hy := (lastRowColGL_col_and_row hy).1
  row_eq _ hy := (lastRowColGL_col_and_row hy).2

private lemma isRamified_iff_mem_ramified :
    TauCeti.ThetaLift.IsRamified Λ.reduction π.ρ φ ↔ φ ∈ ramified π := by
  rw [TauCeti.ThetaLift.isRamified_iff]
  constructor <;> intro h w
  · obtain ⟨u, ψ, hu, hψ⟩ := h w
    exact ⟨u, hu, ψ, hψ.symm⟩
  · obtain ⟨u, hu, ψ, hψ⟩ := h w
    exact ⟨u, ψ, hu, hψ.symm⟩

omit [DecidableEq n] [DecidableEq n'] in
private lemma liftFn_lastColDatum (y : n' ⊕ Unit → P → ZMod N) :
    Λ.liftFn (TauCeti.ThetaLift.lastColDatum ℂ (.inr ()) y) = Λ.lastColDatum (n := n) y := by
  congr 1
  funext T
  rw [TauCeti.ThetaLift.lastColDatum_apply]
  rfl

omit [DecidableEq n] in
private lemma liftFn_directDatum :
    Λ.liftFn (TauCeti.ThetaLift.directDatum ℂ (.inr () : n ⊕ Unit) (.inr () : n' ⊕ Unit)) =
      Λ.directDatum := by
  rw [TauCeti.ThetaLift.directDatum_def, liftFn_lastColDatum]

omit [DecidableEq n'] in
private lemma liftFn_lastRowDatum :
    Λ.liftFn (TauCeti.ThetaLift.lastRowDatum ℂ (.inr () : n' ⊕ Unit)
      (lastBasisVector : n ⊕ Unit → P → ZMod N)) = Λ.lastRowDatum := by
  congr 1
  funext T
  rw [TauCeti.ThetaLift.lastRowDatum_apply]
  rfl

omit [DecidableEq n] [DecidableEq n'] in
private lemma liftFn_charDatum [WeilData E] (y : n → P → ZMod N) :
    Λ.liftFn (TauCeti.ThetaLift.charDatum psiN (.inr ()) y) = Λ.charDatum (n' := n') y := by
  congr 1
  funext T
  rw [TauCeti.ThetaLift.charDatum_apply]
  rfl

private lemma LiftLaw.toTauCeti (H : LiftLaw π π' L γ) :
    TauCeti.ThetaLift.LiftLaw Λ.reduction π.ρ π'.ρ
      (diagNInv (P := P) (N := N)) (diagNInv (P := P) (N := N)) (.inr ()) (.inr ())
      (L.comp Λ.liftFn) γ := by
  refine ⟨H.integral_equivariant, fun φ ↦ ?_⟩
  simpa only [LinearMap.comp_apply, liftFn_lastRowDatum, liftFn_directDatum] using
    H.diagNInv_lastRowDatum φ

open scoped Classical in
omit [CMType E] Λ in
private lemma primitiveVectors_eq (m : Type) [Fintype m] [DecidableEq m] :
    primitiveVectors (P := P) (N := N) m = TauCeti.piNonzeroVectors m P (ZMod N) := by
  classical
  ext y
  simp [primitiveVectors, isUnit_iff_ne_zero]

open scoped Classical in
private lemma upOperator_eq [WeilData E] :
    TauCeti.ThetaLift.upOperator π.ρ (diagNInv (P := P) (N := N)) (.inr ())
        Λ.lastRowColGL psiN = upOperator π := by
  ext x
  rw [TauCeti.ThetaLift.upOperator_apply]
  simp only [upOperator, mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

/-! ## The direct datum in terms of valuations -/

/-- An integer at `P` reduces to zero modulo `N` exactly if `N` divides it at every place. -/
lemma reduction_eq_zero_iff {x : O (F := LocProd P)} :
    Λ.reduction x = 0 ↔ ∀ w : P, v ((x : LocProd P) w) ≤ exp (-1) := by
  simp only [reduction_eq_iff, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, sub_zero, map_div₀,
    SetLike.coe_mem, Λ.v_natCast, Int.reduceNeg, exp_pos, div_le_one₀, Subtype.forall]

/-- An integer `x` at `P` reduces to one modulo `N` exactly if `N` divides `x - 1` at every
place. -/
lemma reduction_eq_one_iff {x : O (F := LocProd P)} :
    Λ.reduction x = 1 ↔ ∀ w : P, v ((x : LocProd P) w - 1) ≤ exp (-1) := by
  simp only [reduction_eq_iff, Pi.one_apply, ZMod.val_one, Nat.cast_one, map_div₀, SetLike.coe_mem,
    Λ.v_natCast, Int.reduceNeg, exp_pos, div_le_one₀, Subtype.forall]

omit [Fintype n] in
/-- An integral vector is the last basis vector modulo `N` exactly if, at every place of `P`, `N`
divides its entries other than the last and the last entry minus one. -/
lemma reduction_comp_eq_lastBasisVector_iff {x : n ⊕ Unit → O (F := LocProd P)} :
    (fun j : n ⊕ Unit ↦ Λ.reduction (x j)) = lastBasisVector ↔
      (∀ (j : n) (w : P), v ((x (.inl j) : LocProd P) w) ≤ exp (-1)) ∧
        ∀ w : P, v ((x (.inr ()) : LocProd P) w - 1) ≤ exp (-1) := by
  simp only [funext_iff (α := n ⊕ Unit), Sum.forall, ne_eq, reduceCtorEq, not_false_eq_true,
    Pi.single_eq_of_ne, reduction_eq_zero_iff, Int.reduceNeg, Subtype.forall, Pi.single_eq_same,
    reduction_eq_one_iff, Unique.forall_iff, PUnit.default_eq_unit]

omit [DecidableEq n] [DecidableEq n'] in
/-- Let `p` be a condition on matrices modulo `N`, and let `Q` be equivalent, when `T` is integral,
to `p` for the reduction of `T`. Then the lift of the indicator of `p` is `1` at `T` if `T` is
integral and `Q` holds, and `0` otherwise. -/
lemma liftFn_indicator_apply {p : Matrix n' n (P → ZMod N) → Prop} [DecidablePred p] {Q : Prop}
    [Decidable Q] (T : Matrix n' n (LocProd P))
    (hQ : ∀ hT : ∀ (i : n') (j : n), T i j ∈ O (F := LocProd P),
      p (of fun (i : n') (j : n) ↦ Λ.reduction ⟨T i j, hT i j⟩) ↔ Q) :
    Λ.liftFn (fun T' : Matrix n' n (P → ZMod N) ↦ if p T' then 1 else 0) T =
      if (∀ (i : n') (j : n) (w : P), v (T i j w) ≤ 1) ∧ Q then 1 else 0 := by
  simp only [liftFn_apply]
  by_cases h_int : ∀ (i : n') (j : n), T i j ∈ O (F := LocProd P)
  · simp [h_int, hQ h_int, fun i j ↦ mem_O_locProd.1 (h_int i j)]
  · rw [dite_eq_right h_int, ite_eq_right fun h ↦ h_int fun i j ↦ mem_O_locProd.2 (h.1 i j)]

open scoped Classical in
omit [DecidableEq n'] in
/-- `lastRowDatum` in terms of valuations: it is the indicator of the matrices `T` with integral
entries whose last row is congruent to the last basis vector modulo the uniformiser `N`. -/
lemma lastRowDatum_apply (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    Λ.lastRowDatum T =
      if (∀ (i : n' ⊕ Unit) (j : n ⊕ Unit) (w : P), v (T i j w) ≤ 1) ∧
        (∀ (j : n) (w : P), v (T (.inr ()) (.inl j) w) ≤ exp (-1)) ∧
        ∀ w : P, v (T (.inr ()) (.inr ()) w - 1) ≤ exp (-1) then 1 else 0 :=
  liftFn_indicator_apply T fun _ ↦ reduction_comp_eq_lastBasisVector_iff

open scoped Classical in
omit [DecidableEq n] in
/-- `directDatum` in terms of valuations: it is the indicator of the matrices `T` with integral
entries whose last column is congruent to the last basis vector modulo the uniformiser `N`. -/
lemma directDatum_apply (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    Λ.directDatum T =
      if (∀ (i : n' ⊕ Unit) (j : n ⊕ Unit) (w : P), v (T i j w) ≤ 1) ∧
        (∀ (i : n') (w : P), v (T (.inl i) (.inr ()) w) ≤ exp (-1)) ∧
        ∀ w : P, v (T (.inr ()) (.inr ()) w - 1) ≤ exp (-1) then 1 else 0 :=
  liftFn_indicator_apply T fun _ ↦ reduction_comp_eq_lastBasisVector_iff

/-- Conjugation of a block matrix `T` by `diagNInv = diag (1, …, 1, N⁻¹)`. -/
private abbrev conjDiagNInv (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) :=
  (diagNInv (P := P) (N := N) (n := n'))⁻¹.val * T * (diagNInv (P := P) (N := N) (n := n)).val

/-- Block entries and valuations of `D⁻¹ T D` where `D = diagNInv = diag (1, …, 1, N⁻¹)`:
conjugation fixes the upper-left block and corner, multiplies the last row by `N`, and divides
the last column by `N`. -/
private lemma conjDiagNInv_entries (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    (∀ (i : n') (j : n), conjDiagNInv (P := P) (N := N) T (.inl i) (.inl j) = T (.inl i) (.inl j)) ∧
    conjDiagNInv (P := P) (N := N) T (.inr ()) (.inr ()) = T (.inr ()) (.inr ()) ∧
    (∀ (j : n) (w : P),
      v (conjDiagNInv (P := P) (N := N) T (.inr ()) (.inl j) w) =
        v (T (.inr ()) (.inl j) w) * exp (-1)) ∧
    (∀ (i : n') (w : P),
      v (conjDiagNInv (P := P) (N := N) T (.inl i) (.inr ()) w) ≤ 1 ↔
        v (T (.inl i) (.inr ()) w) ≤ exp (-1)) := by
  refine ⟨fun i j ↦ ?_, ?_, fun j w ↦ ?_, fun i w ↦ ?_⟩
  · simp only [conjDiagNInv, diagNInv, diagN, ← map_inv, inv_inv, coe_diagGL, Pi.inv_apply,
      Units.val_inv_eq_inv_val, mul_diagonal, diagonal_mul, Sum.isLeft_inl, Units.val_one, one_mul,
      inv_one, mul_one, ↓reduceIte]
  · ext w : 1
    simp only [conjDiagNInv, diagNInv, diagN, ← map_inv, inv_inv, coe_diagGL, Pi.inv_apply,
      Units.val_inv_eq_inv_val, mul_diagonal, diagonal_mul, Sum.isLeft_inr, Bool.false_eq_true,
      Pi.mul_apply, MulEquiv.val_piUnits_symm_apply, Units.val_mk0, ← div_eq_mul_inv, w.property,
      ↓reduceIte, mul_div_cancel_left₀ _ (NeZero.out : (N : LocField w.val) ≠ 0)]
  · simp only [conjDiagNInv, diagNInv, diagN, ← map_inv, inv_inv, coe_diagGL, Pi.inv_apply,
      Units.val_inv_eq_inv_val, mul_diagonal, diagonal_mul, Sum.isLeft_inr, Bool.false_eq_true,
      Sum.isLeft_inl, Units.val_one, inv_one, Pi.mul_apply, MulEquiv.val_piUnits_symm_apply,
      Units.val_mk0, Pi.one_apply, mul_one, map_mul, Λ.v_natCast, w.property, ↓reduceIte, mul_comm]
  · simp only [conjDiagNInv, diagNInv, diagN, ← map_inv, inv_inv, coe_diagGL, Pi.inv_apply,
      Units.val_inv_eq_inv_val, mul_diagonal, diagonal_mul, Sum.isLeft_inl, Units.val_one, one_mul,
      Sum.isLeft_inr, Bool.false_eq_true, Pi.mul_apply, MulEquiv.val_piUnits_symm_apply,
      Units.val_mk0, ← div_eq_mul_inv, map_div₀, Λ.v_natCast, w.property, ↓reduceIte, exp_pos,
      div_le_one₀]

/-- The two descriptions of the direct datum agree. Let `D = diagNInv = diag (1, …, 1, N⁻¹)`. Then
`D⁻¹ T D` is integral with last row the last basis vector modulo `N` (`lastRowDatum`) exactly if
`T` is integral with last column the last basis vector modulo `N` (`directDatum`). -/
lemma lastRowDatum_conj_diagNInv (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    lastRowDatum ((diagNInv (P := P) (N := N) (n := n'))⁻¹.val * T *
      (diagNInv (P := P) (N := N) (n := n)).val) =
      directDatum T := by
  -- Conjugation multiplies the last row of `T` by `N` and the last column by `N⁻¹`, off the corner.
  change lastRowDatum (conjDiagNInv (P := P) (N := N) T) = directDatum T
  obtain ⟨h_block, h_corner, h_row, h_col⟩ := conjDiagNInv_entries (Λ := Λ) T
  have hN : exp (-1 : ℤ) ≤ 1 := exp_le_exp.2 (by norm_num)
  simp only [lastRowDatum_apply, directDatum_apply, Sum.forall, Unique.forall_iff,
    PUnit.default_eq_unit, h_block, h_corner, h_row, h_col, exp_pos, mul_le_iff_le_one_left]
  -- Both sides say: `T` is integral, `N` divides its last column off the corner, and the corner is
  -- `1` modulo `N`. The remaining conditions follow from these because `N` is integral.
  refine if_congr ⟨fun ⟨⟨h_left, _, h_corner⟩, h_row, h_one⟩ ↦
      ⟨⟨fun i ↦ ⟨(h_left i).1, fun w ↦ ((h_left i).2 w).trans hN⟩, h_row, h_corner⟩,
        fun i ↦ (h_left i).2, h_one⟩,
    fun ⟨⟨h_left, h_row, h_corner⟩, h_col, h_one⟩ ↦
      ⟨⟨fun i ↦ ⟨(h_left i).1, h_col i⟩, fun j w ↦ mul_le_one' (h_row j w) hN, h_corner⟩,
        h_row, h_one⟩⟩ rfl rfl

/-! ## The stabilisers fix the direct and the mirror datum -/

/-- Let `liftFn f` be the extension by zero of `f` from integral matrices modulo `N`. If it is
non-zero at `g` and at `g⁻¹`, then `g` comes from an integral invertible matrix `k` (`inclGL k = g`)
and `f` is non-zero at the reduction of `k`. -/
lemma exists_inclGL_eq {f : Matrix n n (P → ZMod N) → ℂ} {g : GL n (LocProd P)}
    (hg : Λ.liftFn f g ≠ 0) (hg_inv : Λ.liftFn f ↑g⁻¹ ≠ 0) :
    ∃ k : GL n (O (F := LocProd P)), f (reductionGL k).val ≠ 0 ∧ inclGL k = g := by
  have h_int {T : Matrix n n (LocProd P)} (hT : Λ.liftFn f T ≠ 0) : ∀ i j : n, T i j ∈ O := by
    by_contra h
    simp [liftFn_apply, h] at hT
  obtain ⟨k, rfl⟩ : g ∈ intGL n O := mem_intGL.2 ⟨h_int hg, h_int hg_inv⟩
  exact ⟨k, by rwa [liftFn_inclGL] at hg, rfl⟩

/-- The direct datum does not vanish on `mirabolic`, the integral invertible matrices whose last
column is the last basis vector modulo `N`. -/
lemma directDatum_ne_zero_of_mem_mirabolic {g : GL (n ⊕ Unit) (LocProd P)} (hg : g ∈ Λ.mirabolic) :
    directDatum g.val ≠ 0 := by
  obtain ⟨k, hk, rfl⟩ := mem_mirabolic.1 hg
  have h_col : (reductionGL k).valᵀ (.inr ()) = lastBasisVector := by
    rwa [Units.smul_def, smul_eq_mulVec, mulVec_single_one] at hk
  rw [directDatum, lastColDatum, liftFn_inclGL, ite_eq_left h_col]
  exact one_ne_zero

/-- Let `g` lie in `mirabolic`, that is, `g` is integral invertible with last column the last basis
vector modulo `N`. Then its conjugate `D⁻¹ g D` by `D = diagNInv = diag (1, …, 1, N⁻¹)` is an
integral invertible matrix whose last row is the last basis vector modulo `N`. -/
lemma exists_inclGL_eq_conj_diagNInv {g : GL (n ⊕ Unit) (LocProd P)} (hg : g ∈ Λ.mirabolic) :
    ∃ k : GL (n ⊕ Unit) (O (F := LocProd P)),
      (Λ.reductionGL k).val (.inr ()) = lastBasisVector ∧
      inclGL k = (diagNInv (P := P) (N := N))⁻¹ * g * (diagNInv (P := P) (N := N)) := by
  classical
  have h_conj {a : GL (n ⊕ Unit) (LocProd P)} (ha : a ∈ mirabolic) :
      lastRowDatum ((diagNInv (P := P) (N := N))⁻¹ * a * (diagNInv (P := P) (N := N))).val ≠ 0 := by
    rw [Units.val_mul, Units.val_mul, lastRowDatum_conj_diagNInv]
    exact directDatum_ne_zero_of_mem_mirabolic ha
  have h_conj_inv : lastRowDatum
      ((diagNInv (P := P) (N := N))⁻¹ * g * (diagNInv (P := P) (N := N)))⁻¹.val ≠ 0 := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
    exact h_conj (inv_mem hg)
  obtain ⟨k, hk_row, hk⟩ := exists_inclGL_eq
    (f := fun T ↦ if T (.inr ()) = lastBasisVector then 1 else 0) (h_conj hg) h_conj_inv
  exact ⟨k, by simpa using hk_row, hk⟩

/-- Let `g` and `h` lie in `mirabolic`. Then `directDatum`, the indicator of the integral matrices
whose last column is the last basis vector modulo `N`, is invariant under `T ↦ h⁻¹ T g`. -/
lemma directDatum_mul_mul_of_mem_mirabolic {g : GL (n ⊕ Unit) (LocProd P)}
    {h : GL (n' ⊕ Unit) (LocProd P)}
    (hg : g ∈ Λ.mirabolic) (hh : h ∈ Λ.mirabolic)
    (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    Λ.directDatum (h⁻¹.val * T * g.val) = Λ.directDatum T := by
  obtain ⟨a, ha_fix, rfl⟩ := mem_mirabolic.1 hg
  obtain ⟨b, hb_fix, hb⟩ := mem_mirabolic.1 (inv_mem hh)
  -- Write `g = a` and `h⁻¹ = b` with integral `a`, `b`. As these fix the last basis vector,
  -- `b T' a` has it as last column exactly if `T'` does.
  have h_col (T' : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N)) :
      ((Λ.reductionGL b).val * T' * (Λ.reductionGL a).val)ᵀ (.inr ()) = lastBasisVector ↔
        T'ᵀ (.inr ()) = lastBasisVector := by
    have h_last : ((Λ.reductionGL b).val * T' * (Λ.reductionGL a).val)ᵀ (.inr ()) =
        Λ.reductionGL b • (T' *ᵥ Λ.reductionGL a • lastBasisVector) := by
      simp only [Units.smul_def, smul_eq_mulVec, mulVec_mulVec, mulVec_single_one]
      rfl
    rw [h_last, ha_fix, mulVec_single_one]
    exact (MulAction.injective (Λ.reductionGL b)).eq_iff' hb_fix
  -- So the datum of `b T' a` modulo `N` is that of `T'`.
  rw [← hb]
  calc Λ.directDatum ((inclGL b).val * T * (inclGL a).val)
      = Λ.liftFn (fun T' : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
          if ((reductionGL b).val * T' * (reductionGL a).val)ᵀ (.inr ()) = lastBasisVector
          then 1 else 0) T := (congrFun (liftFn_comp_mul _ a b) T).symm
    _ = Λ.directDatum T := by simp only [h_col, directDatum, lastColDatum]

/-- A linear map `T` from `π` to `π'` that commutes with integral unit scalars sends ramified
vectors to ramified vectors. -/
lemma map_mem_ramified (T : π →ₗ[ℂ] π')
    (hT : ∀ (x : (O (F := LocProd P))ˣ) (ψ : π),
      π'.ρ (inclGL (scalar (n' ⊕ Unit) x)) (T ψ) = T (π.ρ (inclGL (scalar (n ⊕ Unit) x)) ψ))
    (hφ : φ ∈ ramified π) : T φ ∈ ramified π' := by
  intro w
  obtain ⟨x, hx_one, ψ, rfl⟩ := hφ w
  exact ⟨x, hx_one, T ψ, (congrArg (T ψ - ·) (hT x ψ)).trans (map_sub T ψ _).symm⟩

/-! ## The operator `Up` -/

section

variable [WeilData E]

/-- `Up` preserves the vectors fixed by `mirabolic`, the group of integral invertible matrices at
`P` whose last column is the last basis vector modulo `N`. -/
lemma mirabolic_fix_upOperator
    (hφ : ∀ a : GL (n ⊕ Unit) (LocProd P), a ∈ Λ.mirabolic → π.ρ a φ = φ)
    {g : GL (n ⊕ Unit) (LocProd P)} (hg : g ∈ Λ.mirabolic) :
    π.ρ g (upOperator π φ) = upOperator π φ := by
  classical
  -- `k = diagNInv⁻¹ g diagNInv` is integral, and its last row is the last basis vector modulo `N`.
  obtain ⟨k, h_row, hk⟩ := exists_inclGL_eq_conj_diagNInv hg
  have h_last (y : n ⊕ Unit → P → ZMod N) : (reductionGL k • y) (.inr ()) = y (.inr ()) := by
    change (Λ.reductionGL k).val (.inr ()) ⬝ᵥ y = y (.inr ())
    rw [h_row, single_one_dotProduct]
  -- Both `k * lastRowColGL y` and `lastRowColGL (k y)` have last column `k y` modulo `N`, so they
  -- differ by an element of `mirabolic`.
  have h_mem (y : n ⊕ Unit → P → ZMod N) (hy : IsUnit (y (.inr ()))) :
      (diagNInv (P := P) (N := N) * inclGL (lastRowColGL (reductionGL k • y)))⁻¹ * g *
        (diagNInv (P := P) (N := N) * inclGL (lastRowColGL y)) ∈ Λ.mirabolic := by
    refine mem_mirabolic.2 ⟨(lastRowColGL (reductionGL k • y))⁻¹ * k * lastRowColGL y, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff,
        lastRowColGL_smul_lastBasisVector hy,
        lastRowColGL_smul_lastBasisVector (by rwa [h_last])]
    · rw [map_mul, map_mul, map_inv, hk, _root_.mul_inv_rev]
      simp only [mul_assoc]
  -- So `g` permutes the terms of the sum that defines `Up`, by `y ↦ k y`.
  simp only [upOperator, mul_sum, mul_smul_comm, ← map_mul, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul]
  refine sum_equiv (toPerm (reductionGL k)) (by simp [h_last]) fun y hy ↦ ?_
  rw [toPerm_apply, h_last]
  congr 1
  rw [← π.ρ.inv_apply_eq_iff, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
  exact hφ _ (h_mem y (mem_filter.1 hy).2)

/-- An endomorphism of `π` that commutes with the action of all matrices at `P` commutes with `Up`
(`upOperator`). -/
lemma commute_upOperator {T : Module.End ℂ π}
    (hT : ∀ g : GL (n ⊕ Unit) (LocProd P), Commute T (π.ρ g)) : Commute T (upOperator π) :=
  (hT _).mul_right (Commute.sum_right _ _ _ fun _ _ ↦ (hT _).smul_right _)

lemma scalar_commute_upOperator (x : (O (F := LocProd P))ˣ) :
    Commute (π.ρ (inclGL (scalar (n ⊕ Unit) x))) (upOperator π) :=
  commute_upOperator fun g ↦ by
    rw [map_scalar]
    exact (show Commute _ g from GeneralLinearGroup.scalar_commute _ g).map π.ρ

/-- `Up` (`upOperator`) commutes with integral unit scalars, so it preserves ramified vectors. -/
lemma upOperator_mem_ramified (hφ : φ ∈ ramified π) : upOperator π φ ∈ ramified π :=
  map_mem_ramified _ (fun x ψ ↦ LinearMap.congr_fun (scalar_commute_upOperator x).eq ψ) hφ

/-- The powers of `Up` (`upOperator`) preserve ramified vectors. -/
lemma upOperator_pow_mem_ramified (hφ : φ ∈ ramified π) (q : ℕ) :
    (upOperator π ^ q) φ ∈ ramified π := by
  induction q with
  | zero => exact hφ
  | succ q ih => simpa [pow_succ'] using upOperator_mem_ramified ih

end

end IsSplitLevel

end

/-! ## Chains of lifts -/

namespace IsSplitLevel

variable {E : Type} [Field E] [CMType E] {P : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
  [Λ : IsSplitLevel P N]

-- A chain: `L j` is a lift from `π j` to `π (j + 1)`, with factor `γ j` in its lift law.
variable {X : ℕ → Type} [∀ j : ℕ, Fintype (X j)] [∀ j : ℕ, DecidableEq (X j)]
  (π : ∀ j : ℕ, Rep ℂ (GL (X j ⊕ Unit) (LocProd P)))
  {L : ∀ j : ℕ,
    (Matrix (X (j + 1) ⊕ Unit) (X j ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π j →ₗ[ℂ] π (j + 1)}
  {γ : ℕ → ℂ}

variable [WeilData E]

/-- The `i`-th glued double lift of a chain of lifts `L j` between representations `π j`: it is
`d i` times the sum over the vectors `y` modulo `N` of the lift `L (2 i + 1)` by `charDatum y` after
the lift `L (2 i)` by `lastColDatum y`, moved by `diagNInv`. -/
abbrev gluedLift
    (L : ∀ j : ℕ,
      (Matrix (X (j + 1) ⊕ Unit) (X j ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π j →ₗ[ℂ] π (j + 1))
    (d : ℕ → ℂ) (i : ℕ) : π (2 * i) →ₗ[ℂ] π (2 * (i + 1)) :=
  open scoped Classical in
  d i • (π (2 * i + 1 + 1)).ρ (diagNInv (P := P) (N := N)) ∘ₗ
    ∑ y : X (2 * i + 1) ⊕ Unit → P → ZMod N,
      L (2 * i + 1) (charDatum y) ∘ₗ L (2 * i) (lastColDatum y)

open scoped Classical in
/-- **All lifts become direct.** Let each lift `L j Ψ : π j → π (j + 1)` be linear in its datum `Ψ`
and obey the lift law with factor `γ j`: integral invertible matrices move freely between the datum
and the two representations, and `D = diagNInv = diag (1, …, 1, N⁻¹)` moves from target to source at
the cost `γ j`, turning `lastRowDatum` into `directDatum`. The glued double lift
`gluedLift π L d i : π (2 i) → π (2 i + 2)` is `d i` times `D` after `∑ y, L (2 i + 1) (charDatum y)
∘ L (2 i) (lastColDatum y)`, and `compUpTo f j` is `f (j - 1) ∘ ⋯ ∘ f 0`. Let `φ` be ramified: at
each place `w` of `P` it is `ψ - x ψ` for an integral unit scalar `x` that is `1` modulo `N` away
from `w`. Then the composite of the first `p` glued double lifts takes `φ` to a scalar times the
composite of `2 p` direct lifts of `Up ^ p φ`. The scalar is the product over `i < p` of `d i`, the
number of primitive vectors in the middle and `∏ l < 2 i + 2, γ l`. -/
lemma compUpTo_gluedLift_eq_smul (law : ∀ j : ℕ, LiftLaw (π j) (π (j + 1)) (L j) (γ j)) {φ : π 0}
    {d : ℕ → ℂ} (hφ : φ ∈ ramified (π 0)) (p : ℕ) :
    compUpTo (M := fun i : ℕ ↦ π (2 * i)) (gluedLift π L d) p φ =
    (∏ i ∈ range p, d i * #(primitiveVectors (P := P) (N := N) (X (2 * i + 1) ⊕ Unit)) •
        ∏ l ∈ range (2 * i + 2), γ l) •
      compUpTo (fun l : ℕ ↦ L l directDatum) (2 * p) ((upOperator (π 0) ^ p) φ) := by

  let lift (j : ℕ) := (L j).comp Λ.liftFn
  let last (j : ℕ) : X j ⊕ Unit := .inr ()
  let ρ (j : ℕ) := (π j).ρ
  let D (j : ℕ) : GL (X j ⊕ Unit) (LocProd P) := diagNInv (N := N)
  have hDirect (j : ℕ) : TauCeti.ThetaLift.directChain lift last j =
      compUpTo (fun l ↦ L l directDatum) j := by
    induction j with
    | zero => rw [TauCeti.ThetaLift.directChain_zero, compUpTo]
    | succ j ih =>
      simp only [TauCeti.ThetaLift.directChain_succ, compUpTo, ih, lift, last,
        LinearMap.comp_apply, liftFn_directDatum]
  have hGlued (j : ℕ) : TauCeti.ThetaLift.gluedChain ρ D lift last psiN d j =
      compUpTo (M := fun i : ℕ ↦ π (2 * i)) (gluedLift π L d) j := by
    induction j with
    | zero => rw [TauCeti.ThetaLift.gluedChain_zero, compUpTo]
    | succ j ih =>
      ext x
      simp only [TauCeti.ThetaLift.gluedChain_succ, compUpTo, ih, LinearMap.smul_apply,
        LinearMap.comp_apply, TauCeti.ThetaLift.gluedLift_apply, ρ, D, lift, last,
        liftFn_charDatum, liftFn_lastColDatum, gluedLift, LinearMap.sum_apply]
  have h := TauCeti.ThetaLift.gluedChain_eq_smul_directChain Λ.reduction_surjective p
    (π := ρ) (D := D) (L := lift) (l := last) (fun j _ ↦ (law j).toTauCeti)
    lastRowColGL_isUpFamily (isRamified_iff_mem_ramified.2 hφ) psiN d
  rw [hGlued, hDirect] at h
  simpa only [primitiveVectors_eq, nsmul_eq_mul, mul_assoc, ρ, D, last, upOperator_eq] using h

end IsSplitLevel

end New

end
