module

import Mathlib.Algebra.Algebra.Subalgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.Algebra.Matrix.Pi
import TauCeti.LinearAlgebra.Matrix.PiRetract
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.RepresentationTheory.Character.OfGL
public import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.RepresentationTheory.Continuous.FromCharacter
import TauCeti.RepresentationTheory.Continuous.StableLattice.CoeffRing
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.RepresentationTheory.Semisimple.CharacterCancellation
import TauCeti.RepresentationTheory.Semisimple.Restriction
import TauCeti.RepresentationTheory.Semisimple.SemiprimeSpan
import TauCeti.RepresentationTheory.Semisimple.TraceForm
import TauCeti.RepresentationTheory.Semisimplification
public import Lib.General.NumberTheory.CoefficientRings
public import Lib.General.LinearAlgebra.MatrixPolynomials
import Lib.ClassField.Places.DecompositionCompletion
import Lib.General.LinearAlgebra.MatrixNormBounds
import Lib.PadicComparison.Descent.TestCategory

/-!
# Semisimple representations: conjugacy, continuity, cancellation and stable lattices

This file studies matrix representations `r : G →* GL n k`. In characteristic zero their
semisimplicity is equivalent to `New.IsTraceNondeg r`. Over algebraically closed fields it proves
the Wedderburn–Artin decomposition for maps with semiprime span and Clifford's theorem for
restriction to a normal subgroup. It then shows that equal traces give conjugate
representations, and that continuity follows from the trace. It treats twists by characters
and the cancellation of characters. For continuous ℓ-adic representations of compact groups it
constructs stable lattices over rings of integers `O`.

## Main definitions and results

* `New.isTraceNondeg_iff_isSemisimpleRepresentation`: in characteristic zero, matrix trace
  nondegeneracy is equivalent to semisimplicity.
* `New.IsTraceNondeg.exists_conj_of_trace_eq`: equal traces give conjugate representations.
* `New.IsTraceNondeg.continuous_of_trace`: continuity from the trace.
* `New.IsTraceNondeg.exists_cancel_chars`: if two representations have the same trace after
  subtracting two families of characters with no common member, this common function is the trace
  of a representation.
* `New.eventually_exists_isLatticeIn`: a continuous representation r of a compact group has a
  lattice over every large enough O.

Notions from other files:
* `New.IsTraceNondeg`: Non-degeneracy of the trace form on the span of r(G): any x in that span with
  tr(x r(g)) = 0 for all g is zero.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`, where the
  class `ThePrime ℓ` records that ℓ is the fixed prime.

## Relation to the literature

Known; see `Lib.GaloisRep.Pseudocharacter.Pseudorepresentations` for sources.
-/

@[expose] public section

noncomputable section

/-!
## Wedderburn–Artin, Clifford's theorem and conjugacy from traces

For a map `ρ : G →* B` into a finite-dimensional algebra, semisimplicity is used in the form
`New.HasSemiprimeSpan k ρ`. The Wedderburn–Artin theorem writes the restriction of `ρ` to a normal
subgroup as an algebra map out of a product `New.PiMatrix` of matrix algebras. Maps out of such a
product are compared through the matrix units `New.piMatrixUnit`.

* `New.IsTraceNondeg.comp`: restriction to a normal subgroup stays semisimple (Clifford).
-/

section SemisimpleReps

open Matrix Submodule Fintype ConjAct IsArtinianRing Set Algebra Pi Units LinearMap

namespace New

variable {k G H n N B : Type} [Field k] [Group G] [Fintype n] [DecidableEq n] [Fintype N]
  [DecidableEq N] {m : ℕ} {d : Fin m → ℕ}

section

variable {r : G →* GL n k} [∀ i, NeZero (d i)]

/-! ### Products of matrix algebras and idempotents -/

/-- The product over i of the matrix algebras M_{d_i}(k). -/
abbrev PiMatrix (k : Type*) (d : Fin m → ℕ) : Type _ := ∀ i : Fin m,
  Matrix (Fin (d i)) (Fin (d i)) k

/-- The R-algebra homomorphism from ∏_i M_{m_i}(R) to matrices indexed by the disjoint union of
the m_i, sending a family of square matrices to the block diagonal matrix. -/
@[simps!]
def blockDiagonalAlgHom {R o : Type*} {m : o → Type} [CommRing R] [DecidableEq o] [Fintype o]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] :
    (∀ i : o, Matrix (m i) (m i) R) →ₐ[R] Matrix (Σ i : o, m i) (Σ i : o, m i) R :=
  AlgHom.mk' (blockDiagonal'RingHom m R) (by simp)

/-- The element of the product of matrix algebras M_{d_i}(k) that is the matrix unit E_ab in
factor i and zero elsewhere; a, b default to 0. -/
abbrev piMatrixUnit (i : Fin m) (a b : Fin (d i) := 0) : PiMatrix k d :=
  Pi.single i (Matrix.single a b 1)

/-- The diagonal matrix units `piMatrixUnit i a a` sum to the identity of `PiMatrix k d`. -/
lemma sum_piMatrixUnit : ∑ i : Fin m, ∑ a : Fin (d i), (piMatrixUnit i a a : PiMatrix k d) = 1 := by
  -- in the block `i` only the terms of index `i` are left, and they add up to the identity matrix
  funext i
  simp_all [sum_eq_single i, sum_single_one]

omit [DecidableEq n] [DecidableEq N] in
/-- If `A'` has rank at most that of `A`, then `A' = U' * A * U` for some matrices `U`, `U'`. -/
lemma exists_mul_mul_eq_of_rank_le {A : Matrix N N k} {A' : Matrix n n k} (h : A'.rank ≤ A.rank) :
    ∃ (U : Matrix N n k) (U' : Matrix n N k), U' * A * U = A' :=
  exists_comm.mp (Matrix.rank_le_iff_exists_mul_mul_eq.mp h)

variable {p : Matrix n n k} (f : PiMatrix k d →ₐ[k] Matrix N N k)
  (f' : PiMatrix k d →ₐ[k] Matrix n n k) [Ring B] [Group H] [Algebra k B] [Module.Finite k B]
  (ρ : G →* B)

omit [DecidableEq n] in
/-- The trace of an idempotent matrix is its rank. In characteristic zero, the matrix is zero
exactly when its trace is zero. -/
lemma trace_of_idempotent [CharZero k] (hp : IsIdempotentElem p) :
    p.trace = p.rank ∧ (p = 0 ↔ p.trace = 0) :=
  ⟨IsIdempotentElem.trace_eq_rank hp, fun h ↦ by simp [h],
    (Matrix.IsIdempotentElem.trace_eq_zero_iff hp).1⟩

attribute [local ext] ext_linearMap

omit [Module.Finite k B] in
lemma isIdempotentElem_map_piMatrixUnit (f : PiMatrix k d →ₐ[k] B) (i : Fin m) :
    IsIdempotentElem (f (piMatrixUnit i)) :=
  IsIdempotentElem.map (by simp [IsIdempotentElem, ← Pi.single_mul]) f

/-! ### Intertwiners between algebra maps -/

section Intertwiner

variable (U : Fin m → Matrix N n k)

/-- Given algebra maps f, f' from the product of the M_{d_i}(k) to matrix algebras and matrices U_i,
this is the matrix Σ_i Σ_a f(E^i_{a0}) U_i f'(E^i_{0a}). -/
def intertwiner : Matrix N n k :=
  ∑ i : Fin m, ∑ a : Fin (d i), f (piMatrixUnit i a) * U i * f' (piMatrixUnit i 0 a)

/-- Multiplying `intertwiner f f' U` on the right by the image under `f'` of the matrix unit
E^i_{ab} gives f(E^i_{a0}) U_i f'(E^i_{0b}). -/
lemma intertwiner_mul_map_piMatrixUnit (i : Fin m) (a b : Fin (d i)) :
    intertwiner f f' U * f' (piMatrixUnit i a b) =
      f (piMatrixUnit i a) * U i * f' (piMatrixUnit i 0 b) := by
  rw [intertwiner, ← piMatrixIntertwiner_def]
  exact piMatrixIntertwiner_mul_map_single f f' (fun _ ↦ 0) U i a b

/-- `intertwiner f f' U` intertwines the two actions of the product of matrix algebras. -/
lemma mul_intertwiner (z : PiMatrix k d) :
    f z * intertwiner f f' U = intertwiner f f' U * f' z := by
  rw [intertwiner, ← piMatrixIntertwiner_def]
  exact mul_piMatrixIntertwiner f f' (fun _ ↦ 0) U z

end Intertwiner

/-- Let `f` and `f'` be matrix representations of a product of matrix algebras. The rank of
`f (piMatrixUnit i)` is the multiplicity of the block `i` in `f`. If each block occurs in `f'` at
most as often as in `f`, then there is an intertwiner `P` from `f'` to `f` with a left inverse. -/
lemma exists_piMatrix_retract
    (h_rank : ∀ i : Fin m, (f' (piMatrixUnit i)).rank ≤ (f (piMatrixUnit i)).rank) :
    ∃ (P : Matrix N n k) (Q : Matrix n N k), Q * P = 1 ∧ ∀ z : PiMatrix k d,
      f z * P = P * f' z := by
  -- Every diagonal matrix unit `E^i_{bb}` factors through `E^i_{00}` and vice versa.
  obtain ⟨P, Q, hQP, hfP, -⟩ := Matrix.exists_piMatrix_retract f f' fun i b ↦
    (rank_le_iff_exists_mul_mul_eq.2 ⟨f' (piMatrixUnit i b), f' (piMatrixUnit i 0 b), by
      simp [← map_mul, ← Pi.single_mul]⟩).trans <| (h_rank i).trans <|
    rank_le_iff_exists_mul_mul_eq.2 ⟨f (piMatrixUnit i 0 b), f (piMatrixUnit i b), by
      simp [← map_mul, ← Pi.single_mul]⟩
  exact ⟨P, Q, hQP, hfP⟩

variable (k) in
/-- The span of ρ(G) in B is semiprime: any x in it with x ρ(g) x = 0 for all g is zero. -/
def HasSemiprimeSpan : Prop := ∀ x ∈ span k (Set.range ρ), (∀ g : G, x * ρ g * x = 0) → x = 0

/-! ### The Wedderburn decomposition and its consequences -/

/-- The Wedderburn–Artin theorem for the span of `ρ ∘ f`. Let `ρ : G →* B` have semiprime span and
let `f : H →* G` have normal range. Then `ρ ∘ f = F ∘ s`, where the image of `s` spans a product of
matrix algebras and the algebra map `F` kills no block of that product. -/
lemma exists_wedderburn [IsAlgClosed k] (f : H →* G)
    (h_semiprime : HasSemiprimeSpan k ρ) (h_normal : f.range.Normal) :
    ∃ (b : ℕ) (d : Fin b → ℕ) (_ : ∀ i : Fin b, NeZero (d i))
      (s : H →* PiMatrix k d) (F : PiMatrix k d →ₐ[k] B),
      (∀ i : Fin b, F (piMatrixUnit i) ≠ 0) ∧
      span k (Set.range s) = ⊤ ∧
      ∀ g : H, F (s g) = ρ (f g) := by
  -- The span `A` of `ρ (f H)` is a semisimple algebra, so by the Wedderburn–Artin theorem it is a
  -- product of matrix algebras.
  let A : Subalgebra k B := adjoin k (range (ρ.comp f))
  have A_span : A.toSubmodule = span k (range (ρ.comp f)) := by
    rw [adjoin_eq_span, MonoidHom.mclosure_range, MonoidHom.coe_mrange]
  have A_semisimple : IsSemisimpleRing A := by
    let φ : B →ₐ[k] Module.End k B := Algebra.lmul k B
    let σ : Representation k G B := (φ : B →* Module.End k B).comp ρ
    let σN : Representation k f.range B := σ.comp f.range.subtype
    let σH : Representation k H B := σ.comp f
    have : f.range.Normal := h_normal
    have : σ.IsSemisimpleRepresentation :=
      ρ.isSemisimpleRepresentation_comp_of_forall_eq_zero_of_forall_mul_mul_eq_zero h_semiprime φ
    have : σN.IsSemisimpleRepresentation := σ.isSemisimpleRepresentation_comp_subtype f.range
    have : σH.IsSemisimpleRepresentation :=
      (MonoidHom.isSemisimpleRepresentation_comp_surjective_iff
        f.rangeRestrict f.rangeRestrict_surjective σN).2 ‹_›
    have h_range : σH.asAlgebraHom.range = A.map φ := by
      rw [σH.range_asAlgebraHom_eq_adjoin,
        show A.map φ = adjoin k (φ '' range (ρ.comp f)) from AlgHom.map_adjoin φ _,
        ← Set.range_comp]
      rfl
    have : IsSemisimpleRing (A.map φ) := h_range ▸ σH.isSemisimpleRing_range_asAlgebraHom
    exact (A.equivMapOfInjective φ (Algebra.lmul_injective (R := k) (A := B))).toRingEquiv
      |>.isSemisimpleRing_iff.2 ‹_›
  obtain ⟨b, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k A
  -- the same isomorphism, for the instances of `PiMatrix k d`
  replace e : A ≃ₐ[k] PiMatrix k d := by convert! e
  let ρA : H →* A := (ρ.comp f).codRestrict A fun y ↦ subset_adjoin ⟨y, rfl⟩
  have ρA_span : span k (range ρA) = ⊤ :=
    (span_range_subtype_eq_top_iff A.toSubmodule _).2 A_span.symm
  refine ⟨b, d, hd, .comp e ρA, A.val.comp e.symm, ?_, ?_, by simp [ρA]⟩
  · simp [← ext_iff, Matrix.single]
  · have e_surj : Function.Surjective e.toLinearMap := e.surjective
    simpa [Set.range_comp, ← span_image, range_eq_top.2 e_surj] using
      congrArg (Submodule.map e.toLinearMap) ρA_span

/-- If the trace form of `r : G →* GL n k` is non-degenerate on the span of `r(G)`, then this span
is semiprime: any `x` in it with `x * r g * x = 0` for all `g` is zero. This is the hypothesis of
`New.exists_wedderburn`. -/
lemma IsTraceNondeg.hasSemiprimeSpan (h : IsTraceNondeg r) :
    HasSemiprimeSpan k ((coeHom (Matrix n n k)).comp r) :=
  fun _ hx h_zero ↦ Matrix.eq_zero_of_mem_span_of_forall_mul_mul_eq_zero h hx h_zero

end

/-- Nondegeneracy of the matrix trace form of r is equivalent to nondegeneracy of the
endomorphism trace form of Representation.ofGL r. -/
lemma isTraceNondeg_iff_ofGL (r : G →* GL n k) :
    IsTraceNondeg r ↔
      ∀ f ∈ span k (range (Representation.ofGL r)),
        (∀ g : G, LinearMap.trace k (n → k) (f * Representation.ofGL r g) = 0) → f = 0 := by
  have h : Representation.ofGL r =
      Matrix.toLinAlgEquiv'.toMonoidHom.comp ((coeHom (Matrix n n k)).comp r) :=
    MonoidHom.ext fun g ↦ by rw [Representation.ofGL_apply]; rfl
  exact h ▸ (Matrix.forall_eq_zero_of_forall_trace_mul_eq_zero_toLinAlgEquiv'_comp_iff
    ((coeHom (Matrix n n k)).comp r)).symm

/-- Over a field of characteristic zero, the trace pairing on the span of a matrix
representation is nondegenerate exactly when the associated linear representation is semisimple. -/
lemma isTraceNondeg_iff_isSemisimpleRepresentation [CharZero k] (r : G →* GL n k) :
    IsTraceNondeg r ↔ (Representation.ofGL r).IsSemisimpleRepresentation :=
  (isTraceNondeg_iff_ofGL r).trans
    (Representation.isSemisimpleRepresentation_iff_forall_eq_zero_of_forall_trace_mul_eq_zero
      (Representation.ofGL r)).symm

variable {r : G →* GL n k} [Ring B] [Group H] [Algebra k B] [Module.Finite k B] (ρ : G →* B)

/-- Clifford's theorem for the trace form. Over a field of characteristic zero, if the trace form
of `r : G →* GL n k` is non-degenerate and `f : H →* G` has normal range, then the trace form of
`r ∘ f` is non-degenerate. -/
lemma IsTraceNondeg.comp [CharZero k]
    (h : IsTraceNondeg r) (f : H →* G) (h_normal : f.range.Normal) :
    IsTraceNondeg (r.comp f) := by
  have := (isTraceNondeg_iff_isSemisimpleRepresentation r).1 h
  rw [isTraceNondeg_iff_isSemisimpleRepresentation, Representation.ofGL_comp]
  exact (Representation.ofGL r).isSemisimpleRepresentation_comp_of_normal_range f

/-- Brauer–Nesbitt in the form used here: over a field `k` of characteristic
`0`, let `r` have non-degenerate trace form, `ρ : G →* B` into a finite-dimensional algebra have
semiprime span, and `φ : B →ₐ[k] Matrix n n k`. If `r` and `φ ∘ ρ` have equal traces, then
`r g * P = P * φ (ρ g)` for one invertible `P`. -/
lemma IsTraceNondeg.exists_conj_of_trace_eq [CharZero k]
    (hr : IsTraceNondeg r) (φ : B →ₐ[k] Matrix n n k)
    (hρ : HasSemiprimeSpan k ρ) (h_trace : ∀ g : G, (r g).val.trace = (φ (ρ g)).trace) :
    ∃ P : GL n k, ∀ g : G, (r g).val * P = P * φ (ρ g) := by
  have := (isTraceNondeg_iff_isSemisimpleRepresentation r).1 hr
  exact r.exists_mul_eq_mul_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero ρ hρ φ h_trace

/-! ### Continuity -/

/-- Let addition and multiplication by fixed scalars be continuous on the field `k`. Suppose
right translations and inversion are continuous on `G`. If a representation `r : G →* GL n k`
has nondegenerate trace form on the span of its image and continuous trace, then it is
continuous. -/
lemma IsTraceNondeg.continuous_of_trace [TopologicalSpace k] [ContinuousAdd k]
    [ContinuousConstSMul k k] [TopologicalSpace G] [ContinuousConstSMul Gᵐᵒᵖ G] [ContinuousInv G]
    (h : IsTraceNondeg r)
    (h_trace : Continuous fun g : G ↦ (r g).val.trace) :
    Continuous r :=
  r.continuous_of_continuous_trace_of_nondegenerate
    (Representation.coeHom_comp_toLin_eq_ofGL r ▸ (isTraceNondeg_iff_ofGL r).1 h) h_trace

end New

end SemisimpleReps

/-!
## Twists by characters and cancellation of characters

* `New.twistByChar`, `New.IsTraceNondeg.twist`: the twist by a character, which keeps nondegeneracy.

`New.IsTraceNondeg.exists_cancel_chars` applies Tau Ceti's cancellation theorem to the
semisimplification of the first representation, then chooses coordinates for the subrepresentation
with the common character.
-/

section CharacterCancellation

open Matrix Submodule Pi Fintype Function

variable {k G m n t : Type} [Field k] [Group G] [Fintype m] [DecidableEq m] [Fintype n] [Fintype t]
  (μ : G →* kˣ) (R : G →* GL m k)

/-- For a character μ of G and a matrix representation R over k, the representation g ↦
μ(g)R(g). -/
noncomputable abbrev New.twistByChar : G →* GL m k :=
  MonoidHom.mk' (fun g ↦ μ g • R g) (by aesop (add simp smul_mul_smul))

/-- Applying Representation.ofGL to New.twistByChar yields Tau Ceti's
Representation.charTwist. -/
@[simp]
lemma New.ofGL_twistByChar :
    Representation.ofGL (twistByChar μ R) = Representation.charTwist μ (Representation.ofGL R) := by
  ext g v i
  simp [Representation.ofGL_apply, Representation.charTwist_apply, Units.smul_def]

/-- Twisting by a character μ keeps the trace form non-degenerate on the span of the image. -/
lemma New.IsTraceNondeg.twist {R : G →* GL m k} (h : IsTraceNondeg R) (μ : G →* kˣ) :
    IsTraceNondeg (twistByChar μ R) := by
  simpa only [isTraceNondeg_iff_ofGL, New.ofGL_twistByChar,
    Representation.trace_nondegenerate_charTwist_iff] using h

/-- Cancellation of characters over a field of characteristic `0`. Let `r 0` and `r 1` have
dimension `card n + card t`, and let no character `ψ 0 i` equal a `ψ 1 j`. If
`tr (r i) - ∑ j, ψ i j` is the same function `T` for `i = 0, 1`, then `T` is the trace of some `s`
of dimension `card n` with nondegenerate trace form. -/
lemma New.IsTraceNondeg.exists_cancel_chars [DecidableEq n] [CharZero k]
    (h_card : card m = card n + card t) {r : Fin 2 → G →* GL m k}
    {ψ : Fin 2 → t → G →* kˣ} (h_ne : ∀ i j : t, ψ 0 i ≠ ψ 1 j) {T : G → k}
    (h_trace : ∀ (i : Fin 2) (g : G), (r i g).val.trace = T g + ∑ j : t, (ψ i j g).val) :
    ∃ s : G →* GL n k, IsTraceNondeg s ∧ ∀ g : G, T g = (s g).val.trace := by
  let ρ := Representation.ofGL (r 0)
  obtain ⟨σ, hσ, hdim, hχ⟩ := Representation.exists_subrepresentation_character_eq_sub_sum
    (ρ₀ := ρ.semisimplification) (ρ₁ := Representation.ofGL (r 1)) h_ne
    (fun g ↦ by simp [ρ, h_trace])
  -- Put the subrepresentation with character `T` in coordinates indexed by `n`.
  let e : σ.toSubmodule ≃ₗ[k] (n → k) := LinearEquiv.ofFinrankEq _ _ (by
    simpa [Representation.finrank_semisimplification, h_card] using hdim)
  let action : Representation k G (n → k) := (e.conjAlgEquiv k).toMonoidHom.comp σ.toRepresentation
  have equiv : σ.toRepresentation.Equiv action := .mk e fun g ↦ by
    ext v
    simp [action, LinearEquiv.conjAlgEquiv_apply]
  let s : G →* GL n k := Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp action.asGroupHom
  refine ⟨s, (isTraceNondeg_iff_isSemisimpleRepresentation s).2 ?_, fun g ↦ ?_⟩
  · exact action.ofGL_mapEquiv_toMatrix_asGroupHom ▸ equiv.isSemisimpleRepresentation_iff.mp hσ
  · simpa [← Representation.char_iso equiv, hχ, ρ, s, h_trace] using
      (action.trace_toLin_symm_asGroupHom g).symm

end CharacterCancellation

/-!
## Stable lattices for ℓ-adic representations of compact groups

* `New.Selmer.IsLatticeIn`: a representation u with values in matrices over O is conjugate to a
  given ℓ-adic representation r.

Auerbach's lemma (`New.exists_auerbach`) gives a basis in which all entries have norm at most 1.
Baire's theorem and compactness put them in one finite extension.
-/

namespace New

open Matrix Filter

variable {ℓ : ℕ} [ThePrime ℓ]
  {n : Type} [Fintype n] [DecidableEq n] {G : Type} [Group G] {O : CoeffRing ℓ}

/-- The `O`-valued representation `u` is a lattice in `r`: there is one `P` in `GL n ℚ̄_ℓ` with
`P⁻¹ * r g * P = u g` for all `g` in `G`, where `u g` is read in `ℚ̄_ℓ` through the inclusion
`O.val.val` of `O` into `ℚ̄_ℓ`. -/
def Selmer.IsLatticeIn (r : G →* GL n (PadicAlgCl ℓ)) (u : G →* Matrix n n O) : Prop :=
  ∃ P : GL n (PadicAlgCl ℓ), ∀ g : G, ↑(P⁻¹ * r g * P) = (u g).map O.val.val

variable {r : G →* GL n (PadicAlgCl ℓ)} {u : G →* Matrix n n O}

/-- If `u` is a lattice in `r`, then for every `g` the characteristic polynomial of `r g` is the
image of that of `u g` under the inclusion `O.val.val` of `O` into `ℚ̄_ℓ`. -/
lemma Selmer.IsLatticeIn.charpoly_eq_map (h_lattice : IsLatticeIn r u) (g : G) :
    (r g).val.charpoly = (u g).charpoly.map O.val.val := by
  obtain ⟨P, hP⟩ := h_lattice
  rw [← charpoly_map]
  change _ = ((u g).map O.val.val).charpoly
  rw [← hP g]
  -- Conjugation by `P` does not change the characteristic polynomial.
  rw [Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj']

/-- A continuous representation `r : G →* GL n ℚ̄_ℓ` of a compact group `G` has a lattice over
every large enough coefficient ring: for all `O` in `CoeffRing ℓ` that contain some fixed one,
there is a representation `u` with entries in `O` that is a lattice in `r`
(`Selmer.IsLatticeIn r u`, that is, `u` is conjugate to `r` in `GL n ℚ̄_ℓ`).

This generalizes [Conrad, *Compact subgroups of GL_n(ℚ̄_p)* (Theorem 1)][conrad-glnqpbar]. -/
lemma eventually_exists_isLatticeIn [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (hr : Continuous r) :
    ∀ᶠ O : CoeffRing ℓ in atTop, ∃ u : G →* Matrix n n O, Selmer.IsLatticeIn r u := by
  let ρ := (Units.coeHom (Matrix n n (PadicAlgCl ℓ))).comp r
  have hρ : Continuous ρ := by
    change Continuous fun g ↦ (r g).val
    fun_prop
  let hasLattice (R : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ)) : Prop :=
    ∃ u : G →* Matrix n n R, u.IsLatticeIn ρ
  have h_lattices : ∀ᶠ O : CoeffRing ℓ in atTop, hasLattice O.val :=
    CoeffRing.eventually_of_tauCeti (P := hasLattice)
      (TauCeti.PadicAlgCl.CoeffRing.eventually_exists_isLatticeIn hρ)
  filter_upwards [h_lattices] with O hO
  obtain ⟨u, hu⟩ := hO
  obtain ⟨P, hP⟩ := MonoidHom.isLatticeIn_iff.mp hu
  exact ⟨u, P, hP⟩

end New

end
