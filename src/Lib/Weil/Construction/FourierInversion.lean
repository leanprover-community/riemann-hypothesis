module

import Mathlib.GroupTheory.IndexNSmul
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
public import Lib.Weil.Construction.ThetaDictionary
public import Lib.General.Algebra.AdicCompletion
import Lib.Adelic.Adeles.StrongApproximation
import Lib.Cohomology.Etale.Basic

/-!
# Fourier inversion for theta functions

Let `δ` be integral with `δ δ̄` a nonzero natural number and let `r` be the number of elements of
`InfinitePlace E × n`, that is, the number of infinite places times the rank.

* `New.Space.exists_entireTheta_eq_of_isThetaFunction`: a theta function for `δ̄ 𝔞₀ⁿ` is the theta
  function of a vector `φ` of the finite part `V.finitePart` (a subspace containing the vacuum and
  stable under the translations `V.ϱ (finVec _)`).
* `New.Space.fourier_inversion`: if the theta function of `φ` is one for `δ̄ 𝔞₀ⁿ` and `y` runs over
  `δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ`, the signed sums of translates of `ρ(-y) φ` over `𝔞₀ⁿ⧸δ̄ 𝔞₀ⁿ` are multiples
  `c_y vac` of the vacuum, and `∑ c_y ρ(y) vac = (δ δ̄) ^ r φ`, with `ρ` the finite translation.
* `New.Space.isIntegralValued_smul_vacElem_of_eq_sum`: if the values of `φ` at the vectors
  `finVec x` are integral at a prime, then so are those of such a multiple `c_y vac`.

Here `φ` lies in `𝒮 V`. In the first two results the space `V` is standard (`V.IsStd`: all signs are
`+1` and the point is the identity); the third holds for every space. The theta functions of these
sums are theta functions for `𝔞₀ⁿ`, and orthogonality of the characters of `δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ` inverts the
summation.

Notions from other files:
* `idealLattice E n` is the lattice `𝔞₀ⁿ` in `Eⁿ` of the vectors with integral finite image
  `finiteImage`, and `Ô E` is the ring of integral finite adeles.
* `ratShift γ` is the translation `T_γ` of functions on `ℂ^(InfinitePlace E × n)`, `ratPhase γ γ'`
  the commutator of `T_γ` and `T_γ'`, and `signedShift γ` the translation `T_γ` times the
  semicharacter at `γ`.
* `IsThetaFunction Y F` says that `F` is entire and fixed by the signed translations along `Y`.
* `entireTheta φ` is the theta function of a vector `φ` of `𝒮 V`. The vector `V.vacElem` is the
  vacuum, `V.ϱ` the translation by adelic vectors and `V.finHeisenbergOp` the signed finite
  translation.

## Relation to the literature

Known result: theta functions for a sublattice are spanned by translates of the theta function of a
principal polarization. The proof is by Fourier inversion on a finite abelian group. Source:
Mumford, Tata lectures on theta I.
-/

@[expose] public section

open NumberField Complex ComplexConjugate Pointwise

namespace New

open WeilData stdLattice Space

section QuotientSums

variable {A : Type} [AddCommGroup A] {K H : AddSubgroup A}

/-- A chosen representative `q.out` of `K ⧸ H ⊓ K` lies in `H` iff `q = 0`. -/
private lemma out_val_mem_iff (q : K ⧸ H.addSubgroupOf K) : (q.out : A) ∈ H ↔ q = 0 := by
  change q.out ∈ H.addSubgroupOf K ↔ q = 0
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.out_eq']

/-- If `f` is constant on the classes of `K` modulo `H`, summing `f q.out` over `K ⧸ H ⊓ K` is
unchanged by translation by an element `a ∈ K`. -/
private lemma sum_quotient_out_add_left [Fintype (K ⧸ H.addSubgroupOf K)] {M : Type}
    [AddCommMonoid M] {f : A → M} (hf : ∀ x ∈ K, ∀ x' ∈ K, x - x' ∈ H → f x = f x')
    {a : A} (ha : a ∈ K) :
    ∑ q : K ⧸ H.addSubgroupOf K, f (a + q.out.val) = ∑ q : K ⧸ H.addSubgroupOf K, f q.out.val := by
  let g : K ⧸ H.addSubgroupOf K → M := fun q ↦ Quotient.liftOn' q (fun x : K ↦ f x.val) fun x y h ↦
    (hf y.val y.prop x.val x.prop <| by
      simpa [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_addSubgroupOf, sub_eq_neg_add]
        using h).symm
  have h_out (q : K ⧸ H.addSubgroupOf K) : f q.out.val = g q := by
    conv_rhs => rw [← QuotientAddGroup.out_eq' q]
    rfl
  have h_shift (q : K ⧸ H.addSubgroupOf K) : f (a + q.out.val) = g ((⟨a, ha⟩ : K) + q) := by
    conv_rhs => rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.mk_add]
    rfl
  simpa only [h_shift, h_out, Equiv.coe_addLeft] using
    Fintype.sum_equiv (Equiv.addLeft ((⟨a, ha⟩ : K) : K ⧸ H.addSubgroupOf K)) _ _ fun _ ↦ rfl

open Classical in
/-- Orthogonality: for `ψ` multiplicative and trivial on `H`, the sum of `ψ q.out` over
`K ⧸ H ⊓ K` is `Fintype.card (K ⧸ H ⊓ K)` if `ψ` is trivial on `K`, and `0` otherwise. -/
private lemma sum_quotient_out_character [Fintype (K ⧸ H.addSubgroupOf K)] {ψ : A → ℂ}
    (h_add : ∀ x x' : A, ψ (x + x') = ψ x * ψ x') (h_triv : ∀ x ∈ H, ψ x = 1) :
    ∑ q : K ⧸ H.addSubgroupOf K, ψ q.out.val =
      if ∀ x ∈ K, ψ x = 1 then (Fintype.card (K ⧸ H.addSubgroupOf K) : ℂ) else 0 := by
  split_ifs with h
  · simp [h _ (Subtype.coe_prop _)]
  · obtain ⟨a, ha, ha_ne⟩ : ∃ a ∈ K, ψ a ≠ 1 := by simpa using h
    have h_congr : ∀ x ∈ K, ∀ x' ∈ K, x - x' ∈ H → ψ x = ψ x' := fun x _ x' _ h_sub ↦ by
      rw [← sub_add_cancel x x', h_add, h_triv _ h_sub, one_mul]
    have h_shift : ψ a * ∑ q : K ⧸ H.addSubgroupOf K, ψ q.out.val =
        ∑ q : K ⧸ H.addSubgroupOf K, ψ q.out.val := by
      simpa only [h_add, ← Finset.mul_sum] using sum_quotient_out_add_left h_congr ha
    exact (mul_left_eq_self₀.1 h_shift).resolve_left ha_ne

end QuotientSums

/-- The index of `N L` in a free `ℤ`-module `L` of finite rank `r` is `N ^ r`. -/
lemma relIndex_map_nsmul_toAddSubgroup {M : Type} [AddCommGroup M] (N : ℕ) (L : Submodule ℤ M)
    [Module.Free ℤ L] [Module.Finite ℤ L] :
    (L.toAddSubgroup.map (nsmulAddMonoidHom N)).relIndex L.toAddSubgroup =
      N ^ Module.finrank ℤ L := by
  rw [AddSubgroup.relIndex, AddSubgroup.addSubgroupOf_map_nsmulAddMonoidHom_eq_range]
  exact AddSubgroup.index_range_nsmul L N

private abbrev InvQuot (E n : Type) [Field E] [CMType E] [WeilData E] (δ : E) :=
  ↥(δ⁻¹ • idealLattice E n) ⧸ (idealLattice E n).addSubgroupOf (δ⁻¹ • idealLattice E n)

private abbrev StarQuot (E n : Type) [Field E] [CMType E] [WeilData E] (δ : E) :=
  ↥(idealLattice E n) ⧸ (star δ • idealLattice E n).addSubgroupOf (idealLattice E n)

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  {F : (InfinitePlace E × n → ℂ) → ℂ} {δ : E} {N : ℕ}

/-- Shifting by `-y` after shifting by `y` in `ratShift` recovers `F`. -/
lemma ratShift_neg_ratShift (y : n → E) : ratShift (-y) (ratShift y F) = F := by
  simp [ratShift_ratShift, ratRiemannForm, realImage_neg, ratShift_zero]

/-- The commutator `exp (2 π i {y, γ})`, with `{·,·}` the Riemann form `ratRiemannForm`, is
`exp (2 π i {-γ, y})`, as the Riemann form is alternating. -/
lemma ratPhase_swap (γ y : n → E) : ratPhase y γ = ratPhase (-γ) y := by
  rw [ratPhase, ratRiemannForm_swap γ y]
  simp [ratPhase, ratRiemannForm, realImage_neg]

/-- A translate `T_y F = ratShift y F` of a theta function for `Y` is one too if `T_y` commutes with
the translations along `Y`, that is, if the commutator `ratPhase γ y` is `1` for `γ ∈ Y`. -/
lemma IsThetaFunction.ratShift {Y : AddSubgroup (n → E)} (hF : IsThetaFunction Y F) {y : n → E}
    (hy : ∀ γ ∈ Y, ratPhase γ y = 1) : IsThetaFunction Y (ratShift y F) := by
  refine ⟨differentiable_thetaShift _ _ hF.differentiable, fun γ hγ ↦ ?_⟩
  rw [signedShift_apply, ratShift_comm, hy γ hγ, one_smul, ← map_smul, ← signedShift_apply,
    hF.signedShift_eq γ hγ]

/-- Let `F` be a theta function for `Y`. Summing the signed translates of `F` by `-q.out` over the
classes `q` of `𝔞₀ⁿ` modulo `Y` yields a theta function for `𝔞₀ⁿ`. -/
lemma IsThetaFunction.sum_signedShift [DecidableEq n] {Y : AddSubgroup (n → E)}
    [Fintype (↥(idealLattice E n) ⧸ Y.addSubgroupOf (idealLattice E n))]
    (hF : IsThetaFunction Y F) :
    IsThetaFunction (idealLattice E n)
      (∑ q : ↥(idealLattice E n) ⧸ Y.addSubgroupOf (idealLattice E n),
        signedShift (-q.out.val) F) := by
  have h_periodic : ∀ x ∈ idealLattice E n, ∀ x' ∈ idealLattice E n, x - x' ∈ Y →
      signedShift (-x) F = signedShift (-x') F := fun x hx x' hx' h ↦ by
    rw [show -x = -x' + -(x - x') by abel,
      signedShift_add (neg_mem hx') (neg_mem (sub_mem hx hx')), hF.signedShift_eq _ (neg_mem h)]
  refine ⟨.sum fun q _ ↦ ?_, fun a ha ↦ ?_⟩
  · rw [signedShift_apply]
    exact (differentiable_thetaShift _ _ hF.differentiable).const_smul _
  · have h_term (q : ↥(idealLattice E n) ⧸ Y.addSubgroupOf (idealLattice E n)) :
        signedShift a (signedShift (-q.out.val) F) = signedShift (-(-a + q.out.val)) F := by
      rw [← signedShift_add ha (neg_mem q.out.prop), neg_add, neg_neg]
    simpa only [map_sum, h_term] using sum_quotient_out_add_left h_periodic (neg_mem ha)

omit [WeilData E] in
/-- An element `δ` is nonzero if `δ * star δ = N` for a nonzero `N`. -/
lemma ne_zero_of_mul_star_eq (hN_ne : N ≠ 0) (hN : δ * star δ = N) : δ ≠ 0 :=
  fun h_zero ↦ hN_ne (by simpa [h_zero] using hN.symm)

section

omit [Fintype n]

section IntegralDelta

variable (hδ : (δ : 𝔸f E) ∈ Ô E)
include hδ

/-- For an integral `δ` the lattice `δ̄ 𝔞₀ⁿ` lies in `𝔞₀ⁿ`. -/
lemma star_smul_idealLattice_le :
    star δ • idealLattice E n ≤ idealLattice E n := by
  rintro - ⟨γ, hγ, rfl⟩
  exact smul_mem_idealLattice (by simpa using star_mem_Ô hδ) hγ

/-- For a nonzero integral `δ` the lattice `𝔞₀ⁿ` lies in `δ⁻¹ 𝔞₀ⁿ`. -/
lemma idealLattice_le_inv_smul (hδ_ne : δ ≠ 0) :
    idealLattice E n ≤ δ⁻¹ • idealLattice E n :=
  fun _ hγ ↦ (AddSubgroup.mem_inv_pointwise_smul_iff₀ hδ_ne _ _).2 (smul_mem_idealLattice hδ hγ)

end IntegralDelta

/-- For `δ δ̄ = N` and `δ ≠ 0`, the index of `δ̄ 𝔞₀ⁿ` in `δ⁻¹ 𝔞₀ⁿ` is that of `N 𝔞₀ⁿ` in `𝔞₀ⁿ`,
where `𝔞₀ⁿ = idealLattice E n`: multiplication by `δ` carries one pair to the other. -/
lemma relIndex_star_smul_inv_smul (hδ_ne : δ ≠ 0) (hN : δ * star δ = N) :
    (star δ • idealLattice E n).relIndex (δ⁻¹ • idealLattice E n) =
      ((idealLattice E n).map (nsmulAddMonoidHom N)).relIndex (idealLattice E n) := by
  have h_small : δ • star δ • idealLattice E n = (idealLattice E n).map (nsmulAddMonoidHom N) := by
    ext x
    simp [smul_smul, hN, AddSubgroup.pointwise_smul_def, Nat.cast_smul_eq_nsmul]
  calc _ = (δ • star δ • idealLattice E n).relIndex (δ • δ⁻¹ • idealLattice E n) :=
        (AddSubgroup.relIndex_map_map_of_injective (f := DistribSMul.toAddMonoidHom (n → E) δ)
          _ _ (smul_right_injective _ hδ_ne)).symm
    _ = _ := by rw [h_small, smul_inv_smul₀ hδ_ne]

end

variable [DecidableEq n]

/-- The index of `N 𝔞₀ⁿ` in the lattice `𝔞₀ⁿ = idealLattice E n` is `N ^ (2 r)`, with `r` the number
of elements of `InfinitePlace E × n`: the real image `realLattice E n` of `𝔞₀ⁿ` is a lattice of
rank `2 r`. -/
lemma relIndex_map_nsmul_idealLattice (N : ℕ) :
    ((idealLattice E n).map (nsmulAddMonoidHom N)).relIndex (idealLattice E n) =
      N ^ (2 * Fintype.card (InfinitePlace E × n)) := by
  have h_rank : Module.finrank ℤ (realLattice E n) = 2 * Fintype.card (InfinitePlace E × n) := by
    rw [ZLattice.rank ℝ, finrank_real_of_complex, Module.finrank_fintype_fun_eq_card]
  have h_lattice : (realLattice E n).toAddSubgroup = (idealLattice E n).map realImageHom := rfl
  have h_real : ((idealLattice E n).map (nsmulAddMonoidHom N)).map realImageHom =
      (realLattice E n).toAddSubgroup.map (nsmulAddMonoidHom N) := by
    ext x
    -- `nsmul_eq_mul` is left out, so that `map_nsmul` applies
    simp [h_lattice, -nsmul_eq_mul, map_nsmul]
  rw [← AddSubgroup.relIndex_map_map_of_injective _ _ injective_realImageHom, h_real, ← h_lattice,
    relIndex_map_nsmul_toAddSubgroup, h_rank]

/-- For `δ` integral with `δ δ̄ = N ≠ 0`, the orders of `𝔞₀ⁿ⧸δ̄ 𝔞₀ⁿ` and `δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ` have the
product `N ^ (2 r)`, with `r` the number of elements of `InfinitePlace E × n`. -/
lemma relIndex_mul_relIndex_idealLattice (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0)
    (hN : δ * star δ = N) :
    (star δ • idealLattice E n).relIndex (idealLattice E n) *
      (idealLattice E n).relIndex (δ⁻¹ • idealLattice E n) =
        N ^ (2 * Fintype.card (InfinitePlace E × n)) := by
  have hδ_ne : δ ≠ 0 := ne_zero_of_mul_star_eq hN_ne hN
  rw [AddSubgroup.relIndex_mul_relIndex _ _ _ (star_smul_idealLattice_le hδ)
    (idealLattice_le_inv_smul hδ hδ_ne), relIndex_star_smul_inv_smul hδ_ne hN,
    relIndex_map_nsmul_idealLattice]

/-- For `δ` integral with `δ δ̄ = N ≠ 0`, both quotients `δ⁻¹ 𝔞₀ⁿ ⧸ 𝔞₀ⁿ` and `𝔞₀ⁿ ⧸ δ̄ 𝔞₀ⁿ`
admit `Fintype` instances. -/
private lemma exists_fintype_quotients (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0)
    (hN : δ * star δ = N) :
    Nonempty (Fintype (InvQuot E n δ)) ∧ Nonempty (Fintype (StarQuot E n δ)) := by
  have h_prod := (relIndex_mul_relIndex_idealLattice (n := n) hδ hN_ne hN).trans_ne
    (pow_ne_zero _ hN_ne)
  exact ⟨⟨AddSubgroup.fintypeOfIndexNeZero (right_ne_zero_of_mul h_prod)⟩,
    ⟨AddSubgroup.fintypeOfIndexNeZero (left_ne_zero_of_mul h_prod)⟩⟩

section Inversion

open Classical in
/-- Let `δ ≠ 0` and `𝔞₀ⁿ = idealLattice E n`. For `x` in `𝔞₀ⁿ`, the sum of the commutators
`ratPhase x q.out = exp (2 π i {x, q.out})` over `q : δ⁻¹ 𝔞₀ⁿ ⧸ 𝔞₀ⁿ` is their number if `x` lies
in `δ̄ 𝔞₀ⁿ`, and `0` otherwise. -/
private lemma sum_ratPhase_inv_smul [Fintype (InvQuot E n δ)] (hδ_ne : δ ≠ 0) {x : n → E}
    (hx : x ∈ idealLattice E n) :
    ∑ q : InvQuot E n δ, ratPhase x q.out.val =
      if x ∈ star δ • idealLattice E n then (Fintype.card (InvQuot E n δ) : ℂ) else 0 := by
  rw [sum_quotient_out_character (ratPhase_add_right x) (mem_idealLattice_iff_ratPhase.1 hx)]
  simp only [mem_star_smul_idealLattice_iff hδ_ne]

open Classical in
/-- Let `δ ≠ 0` and `𝔞₀ⁿ = idealLattice E n`. For `x` in `δ⁻¹ 𝔞₀ⁿ`, the sum of the commutators
`ratPhase q.out x = exp (2 π i {q.out, x})` over `q : 𝔞₀ⁿ ⧸ δ̄ 𝔞₀ⁿ` is their number if `x` lies
in `𝔞₀ⁿ`, and `0` otherwise. -/
private lemma sum_ratPhase_star_smul [Fintype (StarQuot E n δ)] (hδ_ne : δ ≠ 0) {x : n → E}
    (hx : x ∈ δ⁻¹ • idealLattice E n) :
    ∑ q : StarQuot E n δ, ratPhase q.out.val x =
      if x ∈ idealLattice E n then (Fintype.card (StarQuot E n δ) : ℂ) else 0 := by
  have h_triv : ∀ z ∈ star δ • idealLattice E n, ratPhase z x = 1 :=
    fun z hz ↦ (mem_star_smul_idealLattice_iff hδ_ne).1 hz x hx
  rw [sum_quotient_out_character (ψ := (ratPhase · x)) (fun z z' ↦ ratPhase_add_left z z' x)
    h_triv]
  -- `ratPhase z x = ratPhase (-x) z`, and `𝔞₀ⁿ` is its own dual.
  simp only [ratPhase_swap x, ← mem_idealLattice_iff_ratPhase, neg_mem_iff]

variable [Fintype (↥(δ⁻¹ • idealLattice E n) ⧸
    (idealLattice E n).addSubgroupOf (δ⁻¹ • idealLattice E n))]
  [Fintype (↥(idealLattice E n) ⧸
    (star δ • idealLattice E n).addSubgroupOf (idealLattice E n))]

/-- For `δ ≠ 0` and `𝔞₀ⁿ = idealLattice E n`, there are as many classes of `δ⁻¹ 𝔞₀ⁿ` modulo `𝔞₀ⁿ`
as of `𝔞₀ⁿ` modulo `δ̄ 𝔞₀ⁿ`, as the commutator pairing makes them dual to each other. -/
private lemma card_quotient_inv_smul_eq_card_star_smul (hδ_ne : δ ≠ 0) :
    Fintype.card (InvQuot E n δ) = Fintype.card (StarQuot E n δ) := by
  -- Both cardinalities are the double sum of the pairing, taken in the two orders of summation.
  classical
  have h_left : ∑ j : StarQuot E n δ, ∑ i : InvQuot E n δ, ratPhase j.out.val i.out.val =
      Fintype.card (InvQuot E n δ) := by
    simp [fun j : StarQuot E n δ ↦ sum_ratPhase_inv_smul hδ_ne j.out.prop, out_val_mem_iff]
  have h_right : ∑ i : InvQuot E n δ, ∑ j : StarQuot E n δ, ratPhase j.out.val i.out.val =
      Fintype.card (StarQuot E n δ) := by
    simp [fun i : InvQuot E n δ ↦ sum_ratPhase_star_smul hδ_ne i.out.prop, out_val_mem_iff]
  exact_mod_cast h_left.symm.trans (Finset.sum_comm.trans h_right)

/-- For `δ` integral with `δ δ̄ = N ≠ 0` and `𝔞₀ⁿ = idealLattice E n`, the quotients
`δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ` and `𝔞₀ⁿ⧸δ̄ 𝔞₀ⁿ` both number `N ^ r`, with `r` the number of elements of
`InfinitePlace E × n`. -/
private lemma card_quotient_idealLattice (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0)
    (hN : δ * star δ = N) :
    Fintype.card (InvQuot E n δ) = N ^ Fintype.card (InfinitePlace E × n) ∧
    Fintype.card (StarQuot E n δ) = N ^ Fintype.card (InfinitePlace E × n) := by
  -- The two orders are equal and their product is `N ^ (2 r)`.
  have h_eq : Fintype.card (InvQuot E n δ) = Fintype.card (StarQuot E n δ) :=
    card_quotient_inv_smul_eq_card_star_smul (ne_zero_of_mul_star_eq hN_ne hN)
  have h_mul : Fintype.card (StarQuot E n δ) * Fintype.card (InvQuot E n δ) =
      N ^ (2 * Fintype.card (InfinitePlace E × n)) := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    exact relIndex_mul_relIndex_idealLattice hδ hN_ne hN
  have h_card : Fintype.card (StarQuot E n δ) = N ^ Fintype.card (InfinitePlace E × n) :=
    Nat.mul_self_inj.1 (by rw [← pow_add, ← two_mul, ← h_mul, h_eq])
  exact ⟨h_eq.trans h_card, h_card⟩

/-- Let `F` be a theta function (entire, fixed by the signed translations) for `δ̄ 𝔞₀ⁿ`, `δ ≠ 0`,
with `𝔞₀ⁿ = idealLattice E n`. With `T_y = ratShift y` the translation and `S_γ = signedShift γ`
the signed translation, `∑_i T_(-i.out) ∑_j S_(-j.out) T_(i.out) F` over `δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ` and
`𝔞₀ⁿ⧸δ̄ 𝔞₀ⁿ` is `F` times the order of `δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ`. -/
private lemma IsThetaFunction.sum_ratShift_sum_signedShift (hδ_ne : δ ≠ 0)
    (hF : IsThetaFunction (star δ • idealLattice E n) F) :
    ∑ i : InvQuot E n δ, New.ratShift (-i.out.val)
        (∑ j : StarQuot E n δ, signedShift (-j.out.val) (New.ratShift i.out.val F)) =
      (Fintype.card (InvQuot E n δ) : ℂ) • F := by
  -- Conjugating `S_(-γ)` by `T_y` multiplies it by a character of `y`; summing over `y` leaves
  -- only the `γ` in `δ̄ 𝔞₀ⁿ`.
  classical
  have h_conj (x z : n → E) :
      New.ratShift (-z) (signedShift x (New.ratShift z F)) = ratPhase x z • signedShift x F := by
    rw [signedShift_apply, ratShift_comm x, map_smul, map_smul, ratShift_neg_ratShift,
      signedShift_apply, smul_comm]
  calc _ = ∑ j : StarQuot E n δ,
          (∑ i : InvQuot E n δ, ratPhase (-j.out.val) i.out.val) • signedShift (-j.out.val) F := by
        simpa only [map_sum, h_conj, Finset.sum_smul] using Finset.sum_comm
    _ = (Fintype.card (InvQuot E n δ) : ℂ) •
          signedShift (-(0 : StarQuot E n δ).out.val) F := by
        simp [fun j : StarQuot E n δ ↦ sum_ratPhase_inv_smul hδ_ne (neg_mem j.out.prop),
          out_val_mem_iff]
    _ = (Fintype.card (InvQuot E n δ) : ℂ) • F := by
        rw [hF.signedShift_eq _ (neg_mem ((out_val_mem_iff (0 : StarQuot E n δ)).2 rfl))]

/-- Fourier inversion for theta functions in a standard space `V` (all signs are `+1`, the point is
the identity). Let `δ` be integral with `δ δ̄ = N ≠ 0` and `F` a theta function for `δ̄ 𝔞₀ⁿ`, where
`𝔞₀ⁿ = idealLattice E n`: `F` is entire and fixed by the signed translations `signedShift` along
`δ̄ 𝔞₀ⁿ`. With `T_y = ratShift y`, averaging `signedShift (-j.out) (T_(i.out) F)` over
`j : 𝔞₀ⁿ⧸δ̄ 𝔞₀ⁿ` gives a multiple `c i • ϑ` of the theta function `ϑ` of the vacuum, and
`∑ i, c i • T_(-i.out) ϑ = N ^ r F` over `i : δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ`, with `r` the number of elements of
`InfinitePlace E × n`. -/
private lemma Space.exists_smul_entireTheta_vacElem_eq {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N)
    (hF : IsThetaFunction (star δ • idealLattice E n) F) :
    ∃ c : InvQuot E n δ → ℂ,
      (∀ i : InvQuot E n δ, c i • entireTheta V.vacElem =
        ∑ j : StarQuot E n δ, signedShift (-j.out.val) (ratShift i.out.val F)) ∧
      ∑ i : InvQuot E n δ, c i • ratShift (-i.out.val) (entireTheta V.vacElem) =
        (N : ℂ) ^ Fintype.card (InfinitePlace E × n) • F := by
  have hδ_ne : δ ≠ 0 := ne_zero_of_mul_star_eq hN_ne hN
  have h_multiple (i : InvQuot E n δ) : ∃ c : ℂ, c • entireTheta V.vacElem =
      ∑ j : StarQuot E n δ, signedShift (-j.out.val) (ratShift i.out.val F) := by
    have h_phase : ∀ x ∈ star δ • idealLattice E n, ratPhase x i.out.val = 1 :=
      fun x hx ↦ (mem_star_smul_idealLattice_iff hδ_ne).1 hx _ i.out.prop
    exact V.isThetaFunction_iff_exists_smul_entireTheta.1 ((hF.ratShift h_phase).sum_signedShift)
  choose c hc using h_multiple
  refine ⟨c, hc, ?_⟩
  calc _ = ∑ i : InvQuot E n δ, ratShift (-i.out.val)
            (∑ j : StarQuot E n δ, signedShift (-j.out.val) (ratShift i.out.val F)) := by
        simp only [← map_smul, hc]
    _ = (Fintype.card (InvQuot E n δ) : ℂ) • F := hF.sum_ratShift_sum_signedShift hδ_ne
    _ = (N : ℂ) ^ Fintype.card (InfinitePlace E × n) • F := by
        rw [(card_quotient_idealLattice hδ hN_ne hN).1, Nat.cast_pow]

/-- Fourier inversion in a standard space `V` (all signs are `+1`, the point is the identity). Let
`δ` be integral with `δ δ̄ = N ≠ 0` and let the theta function `entireTheta φ` of a vector `φ` of
`𝒮 V` be entire and fixed by the signed translations along `δ̄ 𝔞₀ⁿ`, where `𝔞₀ⁿ = idealLattice E n`.
Let `i` run over `δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ` and `j` over `𝔞₀ⁿ⧸δ̄ 𝔞₀ⁿ`. Then the sum of the signed translates, by
`V.finHeisenbergOp`, of `ρ(-i.out) φ` by the `j.out` is a multiple `c i • vac` of the vacuum, and
`∑ i, c i • ρ(i.out) vac = N ^ r φ`. Here `ρ(y)` is the translation `V.ϱ` by the adelic vector
`finVec (finiteImage y)`, with finite part `y` (as `finiteImage` divides by the finite idele `α`
and `finVec` multiplies by it) and infinite part zero, and `r` is the number of elements of
`InfinitePlace E × n`.

This is used instead of the upper bound in Frobenius's formula for the dimension of a space of
classical theta functions (the Pfaffian of the Riemann form), for the lattice `δ̄ 𝔞₀ⁿ` and theta
functions of the form `entireTheta φ` only. -/
theorem Space.fourier_inversion {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) {φ : 𝒮 V}
    (hφ : IsThetaFunction (star δ • idealLattice E n) (entireTheta φ)) :
    ∃ c : (↥(δ⁻¹ • idealLattice E n) ⧸
        (idealLattice E n).addSubgroupOf (δ⁻¹ • idealLattice E n)) → ℂ,
      (∀ i, c i • V.vacElem =
        ∑ j : ↥(idealLattice E n) ⧸ (star δ • idealLattice E n).addSubgroupOf (idealLattice E n),
          V.finHeisenbergOp (finiteImage j.out.val) (V.ϱ (finVec (finiteImage (-i.out.val))) φ)) ∧
      ∑ i, c i • V.ϱ (finVec (finiteImage i.out.val)) V.vacElem =
        (N : ℂ) ^ Fintype.card (InfinitePlace E × n) • φ := by
  -- Both equations may be checked on theta functions, as `φ ↦ entireTheta φ` is injective.
  obtain ⟨c, h_average, h_inversion⟩ := V.exists_smul_entireTheta_vacElem_eq hδ hN_ne hN hφ
  refine ⟨c, fun i ↦ V.injective_entireThetaHom ?_, V.injective_entireThetaHom ?_⟩
  · simpa only [map_sum, map_smul, entireThetaHom_apply, entireTheta_finHeisenbergOp,
      entireTheta_rho, neg_neg] using h_average i
  · simpa only [map_sum, map_smul, entireThetaHom_apply, entireTheta_rho] using h_inversion

end Inversion

/-- Let `δ` be integral with `δ δ̄ = N ≠ 0` and let `V` be a standard space (all signs are `+1` and
the point is the identity). Every theta function `F` for the lattice
`δ̄ 𝔞₀ⁿ = star δ • idealLattice E n`, that is, every entire function fixed by the signed
translations along it, is the theta function `entireTheta φ` of a vector `φ` of the finite part
`V.finitePart` (a subspace containing the vacuum and stable under the translations `V.ϱ (finVec _)`)
of `𝒮 V`. -/
theorem Space.exists_entireTheta_eq_of_isThetaFunction {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N)
    (hF : IsThetaFunction (star δ • idealLattice E n) F) :
    ∃ φ ∈ V.finitePart, entireTheta φ = F := by
  obtain ⟨⟨_⟩, ⟨_⟩⟩ := exists_fintype_quotients (n := n) hδ hN_ne hN
  obtain ⟨c, -, h_inversion⟩ := V.exists_smul_entireTheta_vacElem_eq hδ hN_ne hN hF
  refine ⟨((N : ℂ) ^ Fintype.card (InfinitePlace E × n))⁻¹ •
    ∑ i : InvQuot E n δ, c i • V.ϱ (finVec (finiteImage i.out.val)) V.vacElem, ?_, ?_⟩
  · exact Submodule.smul_mem _ _ <| sum_mem fun i _ ↦
      Submodule.smul_mem _ _ (rho_finVec_mem_finitePart _ vacElem_mem_finitePart)
  · rw [← entireThetaHom_apply, map_smul, map_sum]
    simp [entireThetaHom_apply, entireTheta_rho, h_inversion, smul_smul, hN_ne]

/-- Let `V` be a standard space (all signs are `+1` and the point is the identity), let `δ` be
integral with `δ δ̄ = N ≠ 0`, and let the theta function `entireTheta φ` of `φ` be one for `δ̄ 𝔞₀ⁿ`
(fixed by the signed translations along it), where `𝔞₀ⁿ = idealLattice E n`. There are finite
families of `y` with `δ y ∈ 𝔞₀ⁿ` and, indexed by `N ^ r` elements, of `γ ∈ 𝔞₀ⁿ`, and numbers
`c_y`, such that `c_y vac` is the signed sum of the translates of `ρ(-y) φ` by the `γ`, and
`∑ c_y ρ(y) vac = N ^ r φ`. Here `r` is the number of elements of `InfinitePlace E × n`, `vac` the
vacuum `V.vacElem`, `ρ(y)` the translation `V.ϱ` by the vector `finVec (finiteImage y)` with
infinite part zero, and `V.finHeisenbergOp` the signed translation. -/
theorem Space.exists_fourier_coefficients {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) {φ : 𝒮 V}
    (hφ : IsThetaFunction (star δ • idealLattice E n) (entireTheta φ)) :
    ∃ (Y Γ : Type) (_ : Fintype Y) (_ : Fintype Γ) (y : Y → n → E) (γ : Γ → n → E) (c : Y → ℂ),
      (∀ i : Y, δ • y i ∈ idealLattice E n) ∧
      (∀ j : Γ, γ j ∈ idealLattice E n) ∧
      Fintype.card Γ = N ^ Fintype.card (InfinitePlace E × n) ∧
      (∀ i : Y, c i • V.vacElem =
        ∑ j : Γ, V.finHeisenbergOp (finiteImage (γ j)) (V.ϱ (finVec (finiteImage (-y i))) φ)) ∧
      ∑ i : Y, c i • V.ϱ (finVec (finiteImage (y i))) V.vacElem =
        (N : ℂ) ^ Fintype.card (InfinitePlace E × n) • φ := by
  obtain ⟨⟨hI⟩, ⟨hS⟩⟩ := exists_fintype_quotients (n := n) hδ hN_ne hN
  obtain ⟨c, h_average, h_inversion⟩ := V.fourier_inversion hδ hN_ne hN hφ
  exact ⟨InvQuot E n δ, StarQuot E n δ, hI, hS, fun i ↦ i.out.val, fun j ↦ j.out.val, c,
    fun i ↦ (AddSubgroup.mem_inv_pointwise_smul_iff₀ (ne_zero_of_mul_star_eq hN_ne hN) _ _).1
      i.out.prop,
    fun j ↦ j.out.prop, (card_quotient_idealLattice hδ hN_ne hN).2, h_average, h_inversion⟩

/-- Evaluating the signed translation by `a` of the ordinary translate by `b` at
the finite vector `x` gives the value at `x + (a + b)` with its full phase. -/
lemma Space.finHeisenbergOp_rho_finVec_apply {ε : n → ℤˣ} (V : Space E n ε)
    (a b x : n → 𝔸f E) (φ : 𝒮 V) :
    V.finHeisenbergOp a (V.ϱ (finVec b) φ) (finVec x) =
      selfDualAddChar E ((traceOneAdele * half * star a ⬝ᵥ a + half * star b ⬝ᵥ a) +
        half * star (a + b) ⬝ᵥ x) * φ (finVec (x + (a + b))) := by
  rw [← theta_rho, finHeisenbergOp_rho_finVec, map_smul, rho_finVec_rho_finVec]
  simp only [map_smul, smul_eq_mul, ← mul_assoc, ← AddChar.map_add_eq_mul, theta_rho]

/-- Under any multiplicative map to a normed field, the finite-order phase
has norm one. The norm therefore reads the value at the same translated point. -/
lemma Space.norm_map_finHeisenbergOp_rho_finVec_apply {ε : n → ℤˣ} (V : Space E n ε)
    {R F : Type*} [NormedField R] [FunLike F ℂ R] [MonoidHomClass F ℂ R] (ι : F)
    (a b x : n → 𝔸f E) (φ : 𝒮 V) :
    ‖ι (V.finHeisenbergOp a (V.ϱ (finVec b) φ) (finVec x))‖ =
      ‖ι (φ (finVec (x + (a + b))))‖ := by
  have h_root (z : 𝔸f E) : ‖ι (selfDualAddChar E z)‖ = 1 :=
    ((ι : ℂ →* R).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one
  rw [V.finHeisenbergOp_rho_finVec_apply, map_mul, norm_mul, h_root, one_mul]

/-- If a multiple `c • vac` of the vacuum `V.vacElem` is a sum of translates
`V.finHeisenbergOp (a j)` of a vector, then its value at a finite point is the sum of their
values. -/
lemma Space.mul_vacElem_finVec_of_eq_sum {ε : n → ℤˣ} (V : Space E n ε) {c : ℂ} {J : Type}
    [Fintype J] {a : J → n → 𝔸f E} {ψ : 𝒮 V}
    (hc : c • V.vacElem = ∑ j : J, V.finHeisenbergOp (a j) ψ) (x : n → 𝔸f E) :
    c * V.vacElem (finVec x) = ∑ j : J, V.finHeisenbergOp (a j) ψ (finVec x) := by
  rw [← V.smul_apply, hc, ← theta_rho]
  simp only [map_sum, theta_rho]

/-- Let the values of a vector `φ` of `𝒮 V` at the points `finVec x` with infinite part zero be
integral at `p`, that is, of norm at most `1` under the embedding `ιₚ : ℂ → ℂ_[p]` given by the
instance `PadicPlace p`. If a multiple `c • vac` of the vacuum `V.vacElem` is a sum of signed
translates `V.finHeisenbergOp (a j)` of the translate `V.ϱ (finVec b) φ`, then the values of
`c • vac` at these points are integral too. -/
lemma Space.isIntegralValued_smul_vacElem_of_eq_sum {ε : n → ℤˣ} (V : Space E n ε) {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {φ : 𝒮 V} (hφ : Space.IsIntegralValued ιₚ φ)
    {c : ℂ} {J : Type} [Fintype J] {a : J → n → 𝔸f E} {b : n → 𝔸f E}
    (hc : c • V.vacElem = ∑ j : J, V.finHeisenbergOp (a j) (V.ϱ (finVec b) φ)) :
    Space.IsIntegralValued ιₚ (c • V.vacElem) := fun x ↦ by
  rw [V.smul_apply, V.mul_vacElem_finVec_of_eq_sum hc, map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦
    (V.norm_map_finHeisenbergOp_rho_finVec_apply ιₚ (a j) b x φ).le.trans (hφ _)

end New
