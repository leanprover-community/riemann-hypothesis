module

public import Lib.General.Algebra.AdicCompletion
import Lib.General.Algebra.AbsIntegrallyClosed
import TauCeti.NumberTheory.ThetaLift.Direction.Congruences

/-!
# The change of directions

This file gives matrices over the integers of `ℂ_p`, one for each place and height, that change
given directions. For a divisor `π` of `p`, the pairings `∑ β_a ^ p ^ e * β'_a` of new directions at
a place and at its partner become divisible by `π`, apart from the exempt pairs of heights, which
involve a marked place. The valuations of the determinants, one for each column, add up to at most
the deduction: `v(π)` times the sum of the numbers `New.deductionTerm`.

## Main definitions and results

* `New.deductionTerm`: the term of the deduction for a place, a partner and an exponent `e`.
* `New.IsExemptPair`: which pairs of heights are exempt at a place and its partner.
* `New.newDirection`, `New.exists_newDirection_dvd`: integral changes of direction at each place
  and height that make the pairings that are not exempt divisible by `π`, and whose determinants
  cost at most the deduction.

Notions from other files:
* `New.valRingCp p`: the integers of `ℂ_p`.
-/

@[expose] public section

section NullFrames

open Finset Matrix

/-- The term of the deduction, in units of `v(π)`, for a place `σ`, a partner `σ'` and an exponent
`e`, when `κ σ h` is the number of columns of height `h` at `σ`, counted only for `h < n'`, and
`ev` is the set of marked places. Let `t σ` be the number of columns of height one (`0` if `σ` is
marked), `r σ` the number of columns of height other than one, and `B σ` the sum of their heights,
that is, their number of boxes. The term is the real number
`min (t σ / p ^ e) (r σ' + t σ') + r σ / p ^ e + min (B σ / p ^ e) (B σ')`. -/
noncomputable def New.deductionTerm {Φ : Type*} [DecidableEq Φ] (p : ℕ) (κ : Φ → ℕ → ℕ) (n' : ℕ)
    (ev : Finset Φ) (σ σ' : Φ) (e : ℕ) : ℝ :=
  let t (σ : Φ) : ℕ := ∑ h ∈ range n', if h = 1 ∧ σ ∉ ev then κ σ h else 0
  let r (σ : Φ) : ℕ := ∑ h ∈ range n', if h = 1 then 0 else κ σ h
  let B (σ : Φ) : ℕ := ∑ h ∈ range n', h * if h = 1 then 0 else κ σ h
  min (t σ / p ^ e : ℝ) (r σ' + t σ') + r σ / p ^ e + min (B σ / p ^ e : ℝ) (B σ')

/-- The pair of heights `h` at the place `σ` and `h'` at the place `σ'` is exempt for the set `ev`
of marked places: `h = 1`, and either `σ` is marked or `h' = 1` and `σ'` is marked. -/
def New.IsExemptPair {Φ : Type*} (ev : Finset Φ) (σ σ' : Φ) (h h' : ℕ) : Prop :=
  h = 1 ∧ (σ ∈ ev ∨ h' = 1 ∧ σ' ∈ ev)

/-- Coordinate `a` of the new direction `k` for the place `τ` and the height `h`: the combination
`∑ k' : Fin h, g τ h k k' * y τ a k'` of the given directions `y τ · k'`. -/
def New.newDirection {Φ n R : Type} [Semiring R] (g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) R)
    (y : Φ → n → ℕ → R) (τ : Φ) (h : ℕ) (k : Fin h) (a : n) : R :=
  g τ h k ⬝ᵥ fun k' : Fin h ↦ y τ a k'

/-- For `1 < N`, the equivalence between `Option {h : Fin N // h.val ≠ 1}` and `Fin N` sending
`none` to `1` and `some i` to `i.val`. -/
private def New.heightEquiv {N : ℕ} (hN : 1 < N) : Option {h : Fin N // h.val ≠ 1} ≃ Fin N where
  toFun := Option.elim' ⟨1, hN⟩ Subtype.val
  invFun h := if hh : h.val = 1 then none else some ⟨h, hh⟩
  left_inv x := by
    cases x with
    | none => simp
    | some i => simp [i.property]
  right_inv h := by
    by_cases hh : h.val = 1
    · ext; simp [hh]
    · simp [hh]

/-- The natural-number height corresponding to `h : Option {h : Fin N // h.val ≠ 1}` agrees with
`(heightEquiv hN h).val`. -/
private lemma New.heightEquiv_val {N : ℕ} (hN : 1 < N) (h : Option {h : Fin N // h.val ≠ 1}) :
    (heightEquiv hN h).val = h.elim 1 (fun i ↦ i.val.val) := by
  cases h <;> rfl

/-- For `1 < N` and prime `p`, `New.deductionTerm` is `TauCeti.directionDeductionCost` divided by
`p ^ e`. -/
private lemma New.deductionTerm_eq_directionDeductionCost_div {p : ℕ} [Fact p.Prime] {Φ : Type*}
    [DecidableEq Φ] (κ : Φ → ℕ → ℕ) {N : ℕ} (hN : 1 < N) (marked : Finset Φ) (σ σ' : Φ)
    (e : ℕ) :
    let height : {h : Fin N // h.val ≠ 1} → ℕ := fun i ↦ i.val.val
    deductionTerm p κ N marked σ σ' e =
      (TauCeti.directionDeductionCost height
        (fun h ↦ κ σ (h.elim 1 height)) (fun h ↦ κ σ' (h.elim 1 height)) (p ^ e)
        (decide (σ ∈ marked)) (decide (σ' ∈ marked)) : ℝ) / (p ^ e : ℝ) := by
  intro height
  have hq : (0 : ℝ) < (p ^ e : ℝ) := by positivity [Nat.Prime.pos (Fact.out : p.Prime)]
  have h_one (τ : Φ) :
      (∑ h ∈ range N, if h = 1 ∧ τ ∉ marked then κ τ h else 0) =
        if decide (τ ∈ marked) then 0 else κ τ 1 := by
    by_cases hτ : τ ∈ marked
    · simp [hτ]
    · simp [hτ, hN]
  have h_neOne (τ : Φ) :
      (∑ h ∈ range N, if h = 1 then 0 else κ τ h) =
        ∑ i : {h : Fin N // h.val ≠ 1}, κ τ i.val.val := by
    rw [(Fin.sum_univ_eq_sum_range (fun h ↦ if h = 1 then 0 else κ τ h) N).symm,
      ← Fintype.sum_subtype_add_sum_subtype (fun h : Fin N ↦ h.val = 1)]
    have h1 : (∑ i : {h : Fin N // h.val = 1}, if i.val.val = 1 then 0 else κ τ i.val.val) = 0 :=
      sum_eq_zero fun i _ ↦ by simp [i.property]
    rw [h1, zero_add]
    exact sum_congr rfl fun i _ ↦ by simp [i.property]
  have h_boxes (τ : Φ) :
      (∑ h ∈ range N, h * if h = 1 then 0 else κ τ h) =
        ∑ i : {h : Fin N // h.val ≠ 1}, κ τ i.val.val * i.val.val := by
    rw [(Fin.sum_univ_eq_sum_range (fun h ↦ h * if h = 1 then 0 else κ τ h) N).symm]
    calc ∑ h : Fin N, h.val * (if h.val = 1 then 0 else κ τ h.val)
        = ∑ h : Fin N, if h.val = 1 then 0 else κ τ h.val * h.val :=
          sum_congr rfl fun h _ ↦ by split_ifs <;> ring
      _ = ∑ i : {h : Fin N // h.val ≠ 1}, κ τ i.val.val * i.val.val := by
          rw [← Fintype.sum_subtype_add_sum_subtype (fun h : Fin N ↦ h.val = 1)]
          have h1 : (∑ i : {h : Fin N // h.val = 1},
              if i.val.val = 1 then 0 else κ τ i.val.val * i.val.val) = 0 :=
            sum_eq_zero fun i _ ↦ by simp [i.property]
          rw [h1, zero_add]
          exact sum_congr rfl fun i _ ↦ by simp [i.property]
  simp only [deductionTerm, TauCeti.directionDeductionCost_def, h_one, h_neOne, h_boxes,
    Option.elim_none, Option.elim_some]
  push_cast
  rw [add_div, add_div, ← min_div_div_right hq.le, ← min_div_div_right hq.le,
    mul_div_cancel_left₀ _ hq.ne', mul_div_cancel_left₀ _ hq.ne']

/-- The degenerate case `N ≤ 1` of `New.exists_newDirection_dvd`: taking all matrices to be zero
makes every pairing vanish, while every height `h < N` is `0` and has determinant `1`. -/
private lemma New.exists_newDirection_dvd_of_le_one {p : ℕ} [Fact p.Prime] {Φ n : Type}
    [Fintype Φ] [DecidableEq Φ] [Fintype n] {π : valRingCp p} (pr : ℕ → Φ → Φ) (S : Finset ℕ)
    {N : ℕ} (hN : N ≤ 1) (κ : Φ → ℕ → ℕ) (marked : Finset Φ) (y : Φ → n → ℕ → valRingCp p) :
    ∃ g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) (valRingCp p),
      (∀ e ∈ S, ∀ (τ : Φ) (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
        ¬IsExemptPair marked τ (pr e τ) h h' →
          π ∣ ∑ a : n, newDirection g y τ h k a ^ p ^ e * newDirection g y (pr e τ) h' k' a) ∧
      ‖(π : ℂ_[p])‖ ^ ∑ e ∈ S, ∑ τ : Φ, deductionTerm p κ N marked τ (pr e τ) e ≤
        ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
  refine ⟨fun _ _ ↦ 0, fun e _ τ h k h' k' _ ↦ ?_, ?_⟩
  · simp [newDirection, dotProduct]
  · have h_rhs : ∏ τ : Φ, ∏ h : Fin N, ‖(((0 : Matrix (Fin h) (Fin h) (valRingCp p)).det :
        valRingCp p) : ℂ_[p])‖ ^ κ τ h = 1 := by
      refine prod_eq_one fun τ _ ↦ prod_eq_one fun h _ ↦ ?_
      have hh : h.val = 0 := by omega
      cases h with
      | mk val isLt =>
        subst hh
        simp
    rw [h_rhs]
    refine Real.rpow_le_one (norm_nonneg _) π.property
      (sum_nonneg fun e _ ↦ sum_nonneg fun τ _ ↦ ?_)
    dsimp only [deductionTerm]
    positivity

/-- **Changing the directions.** Let `π` divide `p` in the integers `valRingCp p` of `ℂ_p`, and let
`y τ a k'` be coordinate `a` of direction `k'` at the place `τ`. There are square matrices `g τ h`,
one for each place and height, such that the new directions `newDirection g y τ h k a = ∑ k' : Fin
h, g τ h k k' * y τ a k'` have two properties. First, for `e ∈ S`, the pairing
`∑ a, β a ^ p ^ e * β' a` of a new direction `β` of height `h` at `τ` with a new direction `β'` of
height `h'` at the partner `pr e τ` is divisible by `π`, unless the pair of heights is exempt.
Second, the determinants of the `g τ h`, one for each of the `κ τ h` columns of height `h < N`, have
total valuation at most `v(π)` times the sum of `deductionTerm` over `e ∈ S` and places `τ`. -/
lemma New.exists_newDirection_dvd {p : ℕ} [Fact p.Prime] {Φ n : Type} [Fintype Φ] [DecidableEq Φ]
    [Fintype n] {π : valRingCp p} (hπ : π ∣ p) (pr : ℕ → Φ → Φ) (S : Finset ℕ) (N : ℕ)
    (κ : Φ → ℕ → ℕ) (marked : Finset Φ) (y : Φ → n → ℕ → valRingCp p) :
    ∃ g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) (valRingCp p),
      (∀ e ∈ S, ∀ (τ : Φ) (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
        ¬IsExemptPair marked τ (pr e τ) h h' →
          π ∣ ∑ a : n, newDirection g y τ h k a ^ p ^ e * newDirection g y (pr e τ) h' k' a) ∧
      ‖(π : ℂ_[p])‖ ^ ∑ e ∈ S, ∑ τ : Φ, deductionTerm p κ N marked τ (pr e τ) e ≤
        ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
  by_cases hN : N ≤ 1
  · exact exists_newDirection_dvd_of_le_one pr S hN κ marked y
  replace hN : 1 < N := by omega
  let ι := {h : Fin N // h.val ≠ 1}
  let height : ι → ℕ := fun i ↦ i.val.val
  let eN : Option ι ≃ Fin N := heightEquiv hN
  -- Choose `p ^ e`-th roots in the absolutely integrally closed valuation ring `valRingCp p`.
  have exists_root (e : ℕ) (x : valRingCp p) : ∃ r : valRingCp p, r ^ p ^ e = x :=
    (Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ_[p]).exists_pow_eq (p ^ e) x
  choose root h_root using exists_root
  let Y (τ : Φ) (h : Option ι) :
      (Fin (h.elim 1 height) → valRingCp p) →ₗ[valRingCp p] (n → valRingCp p) :=
    { toFun v a := v ⬝ᵥ fun k' : Fin (h.elim 1 height) ↦ y τ a k'
      map_add' u v := funext fun a ↦ add_dotProduct u v _
      map_smul' c v := funext fun a ↦ smul_dotProduct c v _ }
  -- Apply `TauCeti.exists_colengthDvd_frobenius_pairing` to each `(e ∈ S, σ : Φ)`.
  have exists_sub (e : S) (σ : Φ) :
      ∃ (L M : ∀ h : Option ι, Submodule (valRingCp p) (Fin (h.elim 1 height) → valRingCp p))
        (l r : Option ι → ℕ),
        (∀ h, (⊤ : Submodule _ _).ColengthDvd (L h) (root e π ^ l h)) ∧
        (∀ h, (⊤ : Submodule _ _).ColengthDvd (M h) (π ^ r h)) ∧
        ((∑ h, κ σ (h.elim 1 height) * l h) +
            p ^ (e : ℕ) * (∑ h, κ (pr e σ) (h.elim 1 height) * r h) =
          TauCeti.directionDeductionCost height (fun h ↦ κ σ (h.elim 1 height))
            (fun h ↦ κ (pr e σ) (h.elim 1 height)) (p ^ (e : ℕ))
            (decide (σ ∈ marked)) (decide (pr e σ ∈ marked))) ∧
        (∀ h j, ¬TauCeti.DirectionPairExempt (decide (σ ∈ marked)) (decide (pr e σ ∈ marked)) h j →
          ∀ x ∈ L h, ∀ z ∈ M j,
            π ∣ (fun a ↦ (Y σ h x a) ^ p ^ (e : ℕ)) ⬝ᵥ Y (pr e σ) j z) := by
    have hd : root e π ^ p ^ (e : ℕ) ∣ (p : valRingCp p) := by rwa [h_root]
    have hroot_y (a : n) : root e π ^ p ^ (e : ℕ) ∣
        Y (pr e σ) none 1 a - root e (y (pr e σ) a 0) ^ p ^ (e : ℕ) := by
      change root e π ^ p ^ (e : ℕ) ∣
        ((1 : Fin 1 → valRingCp p) ⬝ᵥ fun k' : Fin 1 ↦ y (pr e σ) a k') - _
      simp [dotProduct, h_root]
    simpa only [h_root] using TauCeti.exists_colengthDvd_frobenius_pairing (height := height)
      (Fact.out : p.Prime) hd (Y σ) (Y (pr e σ)) (fun a ↦ root e (y (pr e σ) a 0)) hroot_y
      (fun h ↦ κ σ (h.elim 1 height)) (fun h ↦ κ (pr e σ) (h.elim 1 height))
      (decide (σ ∈ marked)) (decide (pr e σ ∈ marked))
  choose L M l r hL hM hcost hdvd using exists_sub
  -- Intersect all source and partner submodules at each place `τ` and height `h < N`, then extract
  -- a square matrix whose rows lie in the intersection and whose determinant divides the bound.
  let zL (τ : Φ) (h : Option ι) : valRingCp p :=
    ∏ q : S × Φ, if q.2 = τ then root q.1 π ^ l q.1 q.2 h else 1
  let zR (τ : Φ) (h : Option ι) : valRingCp p :=
    ∏ q : S × Φ, if pr q.1 q.2 = τ then π ^ r q.1 q.2 h else 1
  have exists_mat (τ : Φ) (h : Option ι) :
      ∃ G : Matrix (Fin (h.elim 1 height)) (Fin (h.elim 1 height)) (valRingCp p),
        G.det ∣ zL τ h * zR τ h ∧
        ∀ k, (∀ e : S, ∀ σ : Φ, σ = τ → G k ∈ L e σ h) ∧
          (∀ e : S, ∀ σ : Φ, pr e σ = τ → G k ∈ M e σ h) := by
    have hKL : (⊤ : Submodule _ _).ColengthDvd
        (⨅ q : S × Φ, if q.2 = τ then L q.1 q.2 h else ⊤) (zL τ h) :=
      Submodule.ColengthDvd.iInf fun q ↦ by
        split_ifs with hq
        · exact hL q.1 q.2 h
        · exact Submodule.ColengthDvd.of_le le_rfl
    have hKR : (⊤ : Submodule _ _).ColengthDvd
        (⨅ q : S × Φ, if pr q.1 q.2 = τ then M q.1 q.2 h else ⊤) (zR τ h) :=
      Submodule.ColengthDvd.iInf fun q ↦ by
        split_ifs with hq
        · exact hM q.1 q.2 h
        · exact Submodule.ColengthDvd.of_le le_rfl
    obtain ⟨G, hG_det, hG_row⟩ := (hKL.inf hKR).exists_matrix_row_mem
    refine ⟨G, hG_det, fun k ↦ ⟨fun e σ hσ ↦ ?_, fun e σ hσ ↦ ?_⟩⟩
    · have hk := (Submodule.mem_iInf _).1 (Submodule.mem_inf.1 (hG_row k)).1 (e, σ)
      simpa only [hσ, ite_true] using hk
    · have hk := (Submodule.mem_iInf _).1 (Submodule.mem_inf.1 (hG_row k)).2 (e, σ)
      simpa only [hσ, ite_true] using hk
  choose G hG_det hG_row using exists_mat
  have hval_symm {h : ℕ} (hh : h < N) : (eN.symm ⟨h, hh⟩).elim 1 height = h :=
    (heightEquiv_val hN (eN.symm ⟨h, hh⟩)).symm.trans (congrArg Fin.val (eN.apply_symm_apply _))
  -- Extend `G` by zero for heights `h ≥ N` (which do not enter the determinant product).
  let g (τ : Φ) (h : ℕ) : Matrix (Fin h) (Fin h) (valRingCp p) :=
    if hh : h < N then
      Matrix.reindex (finCongr (hval_symm hh)) (finCongr (hval_symm hh)) (G τ (eN.symm ⟨h, hh⟩))
    else 0
  have hnewDir_lt (τ : Φ) {h : ℕ} (hh : h < N) (k : Fin h) (a : n) :
      newDirection g y τ h k a = Y τ (eN.symm ⟨h, hh⟩) (G τ (eN.symm ⟨h, hh⟩)
        (k.cast (hval_symm hh).symm)) a := by
    simp only [newDirection, g, hh, ↓reduceDIte, Y, LinearMap.coe_mk, AddHom.coe_mk, dotProduct]
    refine Fintype.sum_equiv (finCongr (hval_symm hh)).symm _ _ fun k' ↦ ?_
    simp [Matrix.reindex_apply]
  refine ⟨g, fun e he τ h k h' k' h_ne ↦ ?_, ?_⟩
  · -- Pairings involving any height `≥ N` vanish since `g` is zero there.
    by_cases hh : h < N
    swap
    · have hpe : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      simp [newDirection, dotProduct, g, hh, zero_pow hpe]
    by_cases hh' : h' < N
    swap
    · simp [newDirection, dotProduct, g, hh']
    set hi : Option ι := eN.symm ⟨h, hh⟩
    set hi' : Option ι := eN.symm ⟨h', hh'⟩
    have h_not_ex : ¬TauCeti.DirectionPairExempt (decide (τ ∈ marked))
        (decide (pr e τ ∈ marked)) hi hi' := by
      intro hex
      apply h_ne
      rw [TauCeti.directionPairExempt_def] at hex
      have hh1 : h = 1 := (hval_symm hh).symm.trans (congrArg (Option.elim · 1 height) hex.1)
      rcases hex.2 with h1 | ⟨h2, h3⟩
      · exact ⟨hh1, Or.inl (of_decide_eq_true h1)⟩
      · have hh1' : h' = 1 := (hval_symm hh').symm.trans (congrArg (Option.elim · 1 height) h2)
        exact ⟨hh1, Or.inr ⟨hh1', of_decide_eq_true h3⟩⟩
    have h_pair := hdvd ⟨e, he⟩ τ hi hi' h_not_ex
      (G τ hi (k.cast (hval_symm hh).symm)) ((hG_row τ hi _).1 ⟨e, he⟩ τ rfl)
      (G (pr e τ) hi' (k'.cast (hval_symm hh').symm)) ((hG_row (pr e τ) hi' _).2 ⟨e, he⟩ τ rfl)
    simpa only [dotProduct, hnewDir_lt τ hh, hnewDir_lt (pr e τ) hh'] using h_pair
  · -- Compare `‖π‖ ^ ∑ deductionTerm` with `∏ ‖det (g τ h)‖ ^ κ τ h`.
    have h_norm_root (e : ℕ) : ‖(root e π : ℂ_[p])‖ = ‖(π : ℂ_[p])‖ ^ (p ^ e : ℝ)⁻¹ := by
      have hpne : (p ^ e : ℝ) ≠ 0 := by positivity [Nat.Prime.pos (Fact.out : p.Prime)]
      calc ‖(root e π : ℂ_[p])‖
          = (‖(root e π : ℂ_[p])‖ ^ (p ^ e : ℕ)) ^ (p ^ e : ℝ)⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_pow,
              mul_inv_cancel₀ hpne, Real.rpow_one]
        _ = ‖(π : ℂ_[p])‖ ^ (p ^ e : ℝ)⁻¹ := by
            rw [← norm_pow, ← Subring.coe_subtype, ← map_pow, h_root e π, Subring.coe_subtype]
    have h_norm_zL (τ : Φ) (h : Option ι) :
        ‖(zL τ h : ℂ_[p])‖ ^ κ τ (h.elim 1 height) =
          ∏ q : S × Φ, if q.2 = τ then
            ‖(π : ℂ_[p])‖ ^ ((κ τ (h.elim 1 height) * l q.1 q.2 h : ℕ) / (p ^ (q.1 : ℕ) : ℝ))
          else 1 := by
      change ‖(valRingCp p).subtype (zL τ h)‖ ^ κ τ (h.elim 1 height) = _
      simp only [zL, map_prod, norm_prod, ← prod_pow]
      refine prod_congr rfl fun q _ ↦ ?_
      split_ifs
      · rw [map_pow, Subring.coe_subtype, norm_pow, h_norm_root,
          ← Real.rpow_mul_natCast (norm_nonneg _), ← Real.rpow_mul_natCast (norm_nonneg _)]
        congr 1
        push_cast
        ring
      · simp
    have h_norm_zR (τ : Φ) (h : Option ι) :
        ‖(zR τ h : ℂ_[p])‖ ^ κ τ (h.elim 1 height) =
          ∏ q : S × Φ, if pr q.1 q.2 = τ then
            ‖(π : ℂ_[p])‖ ^ (κ τ (h.elim 1 height) * r q.1 q.2 h : ℝ)
          else 1 := by
      change ‖(valRingCp p).subtype (zR τ h)‖ ^ κ τ (h.elim 1 height) = _
      simp only [zR, map_prod, norm_prod, ← prod_pow]
      refine prod_congr rfl fun q _ ↦ ?_
      split_ifs
      · rw [map_pow, Subring.coe_subtype, norm_pow, ← pow_mul, ← Real.rpow_natCast,
          Nat.cast_mul, mul_comm]
      · simp
    have h_prod_eq :
        ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h =
          ∏ τ : Φ, ∏ h : Option ι, ‖((G τ h).det : ℂ_[p])‖ ^ κ τ (h.elim 1 height) := by
      refine prod_congr rfl fun τ _ ↦ Fintype.prod_equiv eN.symm _ _ fun h ↦ ?_
      have hdet : (g τ h).det = (G τ (eN.symm h)).det := by
        simp only [g, h.isLt, ↓reduceDIte, Matrix.det_reindex_self]
      rw [hdet, ← hval_symm h.isLt]
    have h_bound_eq :
        ‖(π : ℂ_[p])‖ ^ ∑ e ∈ S, ∑ σ : Φ, deductionTerm p κ N marked σ (pr e σ) e =
          ∏ τ : Φ, ∏ h : Option ι,
            ‖(zL τ h : ℂ_[p])‖ ^ κ τ (h.elim 1 height) *
              ‖(zR τ h : ℂ_[p])‖ ^ κ τ (h.elim 1 height) := by
      simp_rw [prod_mul_distrib, h_norm_zL, h_norm_zR]
      have h_swapL :
          ∏ τ : Φ, ∏ h : Option ι, ∏ q : S × Φ,
            (if q.2 = τ then
              ‖(π : ℂ_[p])‖ ^ ((κ τ (h.elim 1 height) * l q.1 q.2 h : ℕ) / (p ^ (q.1 : ℕ) : ℝ))
            else 1) =
          ∏ q : S × Φ, ∏ h : Option ι,
            ‖(π : ℂ_[p])‖ ^
              ((κ q.2 (h.elim 1 height) * l q.1 q.2 h : ℕ) / (p ^ (q.1 : ℕ) : ℝ)) := by
        rw [prod_comm]
        simp_rw [prod_comm (s := (univ : Finset Φ)) (t := (univ : Finset (S × Φ)))]
        rw [prod_comm]
        refine prod_congr rfl fun q _ ↦ prod_congr rfl fun h _ ↦ ?_
        simp only [prod_ite_eq, mem_univ, ↓reduceIte]
      have h_swapR :
          ∏ τ : Φ, ∏ h : Option ι, ∏ q : S × Φ,
            (if pr q.1 q.2 = τ then
              ‖(π : ℂ_[p])‖ ^ (κ τ (h.elim 1 height) * r q.1 q.2 h : ℝ)
            else 1) =
          ∏ q : S × Φ, ∏ h : Option ι,
            ‖(π : ℂ_[p])‖ ^ (κ (pr q.1 q.2) (h.elim 1 height) * r q.1 q.2 h : ℝ) := by
        rw [prod_comm]
        simp_rw [prod_comm (s := (univ : Finset Φ)) (t := (univ : Finset (S × Φ)))]
        rw [prod_comm]
        refine prod_congr rfl fun q _ ↦ prod_congr rfl fun h _ ↦ ?_
        simp only [prod_ite_eq, mem_univ, ↓reduceIte]
      rw [h_swapL, h_swapR, ← prod_mul_distrib]
      have h_inner (q : S × Φ) :
          (∏ h : Option ι, ‖(π : ℂ_[p])‖ ^
              ((κ q.2 (h.elim 1 height) * l q.1 q.2 h : ℕ) / (p ^ (q.1 : ℕ) : ℝ))) *
            (∏ h : Option ι, ‖(π : ℂ_[p])‖ ^
              (κ (pr q.1 q.2) (h.elim 1 height) * r q.1 q.2 h : ℝ)) =
            ‖(π : ℂ_[p])‖ ^ deductionTerm p κ N marked q.2 (pr q.1 q.2) q.1 := by
        have hq_pos : (0 : ℝ) < (p ^ (q.1 : ℕ) : ℝ) := by
          positivity [Nat.Prime.pos (Fact.out : p.Prime)]
        rw [← Real.rpow_sum_of_nonneg (norm_nonneg _) (fun _ _ ↦ by positivity),
          ← Real.rpow_sum_of_nonneg (norm_nonneg _) (fun _ _ ↦ by positivity),
          ← Real.rpow_add_of_nonneg (norm_nonneg _) (by positivity) (by positivity),
          deductionTerm_eq_directionDeductionCost_div κ hN marked q.2 (pr q.1 q.2) q.1,
          ← hcost q.1 q.2]
        congr 1
        push_cast
        rw [add_div, mul_div_cancel_left₀ _ hq_pos.ne', ← sum_div]
      simp_rw [h_inner]
      rw [Fintype.prod_prod_type, ← S.sum_coe_sort,
        Real.rpow_sum_of_nonneg (norm_nonneg _) (fun _ _ ↦ sum_nonneg fun _ _ ↦ by
          dsimp only [deductionTerm]; positivity)]
      refine prod_congr rfl fun e _ ↦ ?_
      exact Real.rpow_sum_of_nonneg (norm_nonneg _) fun _ _ ↦ by
        dsimp only [deductionTerm]; positivity
    rw [h_prod_eq, h_bound_eq]
    gcongr with τ _ h _
    rw [← mul_pow, ← norm_mul, ← Subring.coe_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (valRingCp.dvd_iff_norm_le.1 (hG_det τ h)) _

end NullFrames
