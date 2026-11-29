module

public import Lib.GaloisRep.LocalGlobal.LabelCompatibility
public import Lib.GaloisRep.Main.AllRanks
public import Lib.GaloisRep.Main.AttachedRepresentations
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import New.UpperBound.Objects.LabelsAndIndexTypes

/-!
# Primitive-label uniqueness from a common attached Hecke system
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1500000

open Polynomial Matrix

namespace New

section

variable {K n : Type*} [Field K] [IsAlgClosed K] [Fintype n] [DecidableEq n]

/-- No determinant power can fail to be 1 if every characteristic root has that power 1. -/
theorem exists_root_nontrivial_power (M : Matrix n n K) {B : ℕ}
    (h_det : M.det ^ B ≠ 1) :
    ∃ x : K, M.charpoly.IsRoot x ∧ x ^ B ≠ 1 := by
  by_contra! h
  apply h_det
  rw [Matrix.det_eq_prod_roots_charpoly]
  have hprod : (M.charpoly.roots.map fun x ↦ x ^ B).prod = 1 := by
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact h y ((mem_roots (charpoly_monic M).ne_zero).1 hy)
  simpa [id] using (Multiset.prod_map_pow (m := M.charpoly.roots) (f := id) (n := B)).symm.trans hprod

/-- For two matrices with equal characteristic polynomials, an inertial determinant not killed by
B forces the original (non-auxiliary) label factors to share a root. No semisimplicity is used. -/
theorem shared_primitive_root_of_det
    {A A' : Matrix n n K} {Q Q' T T' : K[X]} {B : ℕ}
    (h_same : A.charpoly = A'.charpoly) (h_det : A.det ^ B ≠ 1)
    (hT : ∀ x, T.IsRoot x → x ^ B = 1)
    (hT' : ∀ x, T'.IsRoot x → x ^ B = 1)
    (hQ : aeval A (Q * T) = 0) (hQ' : aeval A' (Q' * T') = 0) :
    ∃ x, Q.IsRoot x ∧ Q'.IsRoot x := by
  obtain ⟨x, hx, hx₀⟩ := exists_root_nontrivial_power A h_det
  have hleft := GaloisRep.isRoot_of_isRoot_charpoly hQ hx
  have hright := GaloisRep.isRoot_of_isRoot_charpoly hQ' (h_same ▸ hx)
  rw [IsRoot.def, eval_mul, mul_eq_zero] at hleft hright
  exact ⟨x, hleft.resolve_right (fun h ↦ hx₀ (hT x h)),
    hright.resolve_right (fun h ↦ hx₀ (hT' x h))⟩

end
section

variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K]

/-- A character-transformed root of a monic irreducible label identifies the original label
whenever the transformation is injective. -/
theorem label_eq_of_transformed_shared_root {c c' : k[X]}
    (hc : c.Monic) (hc' : c'.Monic) (hi : Irreducible c) (hi' : Irreducible c')
    {f : K → L} (hf : Function.Injective f) {x : L}
    (hx : (((c.aroots K).map (fun z ↦ X - C (f z))).prod).IsRoot x)
    (hx' : (((c'.aroots K).map (fun z ↦ X - C (f z))).prod).IsRoot x) :
    c = c' := by
  have root_to (p : k[X])
      (h : (((p.aroots K).map (fun z ↦ X - C (f z))).prod).IsRoot x) :
      ∃ z ∈ p.aroots K, f z = x := by
    rw [IsRoot.def, eval_multiset_prod, Multiset.prod_eq_zero_iff] at h
    obtain ⟨r, h_mem, h_zero⟩ := Multiset.mem_map.1 h
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 h_mem
    exact ⟨z, hz, (sub_eq_zero.1 (by simpa using h_zero : x - f z = 0)).symm⟩
  obtain ⟨z, hz, hzx⟩ := root_to c hx
  obtain ⟨z', hz', hz'x⟩ := root_to c' hx'
  have heq : z' = z := hf (hz'x.trans hzx.symm)
  subst z'
  have hc₁ : c = minpoly k z := minpoly.eq_of_irreducible_of_monic hi (mem_aroots'.1 hz).2 hc
  have hc₂ : c' = minpoly k z := minpoly.eq_of_irreducible_of_monic hi' (mem_aroots'.1 hz').2 hc'
  exact hc₁.trans hc₂.symm

end

section

variable {k : Type*} [Field k] [Finite k] {r : ℕ} {c : k[X]}

/-- The product of the primitive roots' faithful-character values retains primitive order in
the base field; it is not killed by a positive exponent smaller than the base unit order. -/
theorem primitive_label_norm_chars_not_killed (hc : IsPrimitivePolynomial r c)
    {B : ℕ} (hB : B ≠ 0) (hLt : B < Nat.card k - 1) :
    (((c.aroots (AlgebraicClosure k)).map (faithfulChar k)).prod) ^ B ≠ 1 := by
  intro h
  apply (hc.isPrimitiveRoot_prod_aroots).pow_ne_one_of_pos_of_lt hB hLt
  apply IsFaithfulMulChar.injective (T := faithfulChar k)
  simpa [map_pow, map_multiset_prod] using h

end

section

open GaloisRep

variable {E n : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]

/-- Characteristic polynomial (not only trace) at a shared Galois group element is determined by
the same attached system. This extracts the intermediate fact of Attached.trace_eq. -/
theorem attached_charpoly_eq {H : FinPlace E → ℂ[X]} {R R' : GalRep ℓ E n}
    (hR : Attached H R) (hR' : Attached H R') (g : Gal(Ω/E)) :
    (R g).val.charpoly = (R' g).val.charpoly := by
  exact AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦
    tendsto_nhds_unique (hR.tendsto_charpoly_coeff g i) (hR'.tendsto_charpoly_coeff g i)

end

end New

open Polynomial Finset

namespace New

variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K]

/-- Transport the roots of a polynomial by an arbitrary function on its splitting field. -/
def rootImage (f : K → L) (p : k[X]) : L[X] :=
  ((p.aroots K).map fun x ↦ X - C (f x)).prod

@[simp]
theorem rootImage_monic (f : K → L) (p : k[X]) : (rootImage f p).Monic := by
  unfold rootImage
  apply monic_multiset_prod_of_monic
  intro x _
  exact monic_X_sub_C (f x)

theorem rootImage_mul (f : K → L) {p q : k[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    rootImage f (p * q) = rootImage f p * rootImage f q := by
  simp [rootImage, aroots_mul (mul_ne_zero hp hq)]

theorem rootImage_pow (f : K → L) (p : k[X]) (m : ℕ) :
    rootImage f (p ^ m) = rootImage f p ^ m := by
  simp [rootImage, aroots_pow, Multiset.map_nsmul, Multiset.prod_nsmul]

theorem rootImage_linear (f : K → L) (a : k) :
    rootImage f (X - C a) = X - C (f (algebraMap k K a)) := by
  simp [rootImage, aroots]

theorem rootImage_aux (f : K → L) {ι : Type*} [Fintype ι] (χ : ι → k) (t : ι → ℕ) :
    rootImage f (∏ i, (X - C (χ i)) ^ t i) =
      ∏ i, (X - C (f (algebraMap k K (χ i)))) ^ t i := by
  classical
  have h (s : Finset ι) : rootImage f (∏ i ∈ s, (X - C (χ i)) ^ t i) =
      ∏ i ∈ s, (X - C (f (algebraMap k K (χ i)))) ^ t i := by
    induction s using Finset.induction_on with
    | empty => simp [rootImage, aroots]
    | insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi, rootImage_mul f
        (pow_ne_zero _ (X_sub_C_ne_zero _))
        (Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)), ih,
        rootImage_pow, rootImage_linear]
  exact h Finset.univ

theorem roots_rootImage_prod (f : K → L) (p : k[X]) :
    (rootImage f p).roots.prod = ((p.aroots K).map f).prod := by
  unfold rootImage
  generalize p.aroots K = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    let Q : L[X] := (s.map fun x ↦ X - C (f x)).prod
    have hQ : Q ≠ 0 := by
      apply Monic.ne_zero
      unfold Q
      apply monic_multiset_prod_of_monic
      intro z _
      exact monic_X_sub_C (f z)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    change ((X - C (f a)) * Q).roots.prod = _
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hQ), roots_X_sub_C,
      Multiset.prod_add, Multiset.prod_singleton, ih]

/-- A transformed auxiliary polynomial only has B-th roots of unity as roots if those
character values have exponent dividing B. -/
theorem aux_root_power (f : K → L) {ι : Type*} [Fintype ι]
    (χ : ι → k) (t : ι → ℕ) {B : ℕ}
    (hχ : ∀ i, (f (algebraMap k K (χ i))) ^ B = 1)
    {x : L} (hx : (rootImage f (∏ i, (X - C (χ i)) ^ t i)).IsRoot x) :
    x ^ B = 1 := by
  rw [rootImage_aux] at hx
  simp only [IsRoot.def, eval_prod, eval_pow, eval_sub, eval_X, eval_C,
    Finset.prod_eq_zero_iff] at hx
  obtain ⟨i, _, hi⟩ := hx
  have heq : x = f (algebraMap k K (χ i)) := sub_eq_zero.1 (not_ne_iff.1 (fun hn ↦ (pow_ne_zero _ hn) hi))
  simpa only [heq] using hχ i

theorem roots_product_pow_eq_one {Q : L[X]} (hQ : Q ≠ 0)
    {B : ℕ} (h : ∀ x, Q.IsRoot x → x ^ B = 1) : Q.roots.prod ^ B = 1 := by
  have hp : (Q.roots.map fun x ↦ x ^ B).prod = 1 := by
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    exact h r ((mem_roots hQ).1 hr)
  simpa [id] using (Multiset.prod_map_pow (m := Q.roots) (f := id) (n := B)).symm.trans hp

/-- The final algebraic rigidity step for two lifted labels. If the determinant of one common
Galois spectrum is the product of all permitted tame roots, then an auxiliary exponent B
detects a primitive root and distinguishes the original primitive label. -/
theorem label_eq_of_tame_blocks {n ι ι' : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [Fintype ι'] [IsAlgClosed L]
    {A A' : Matrix n n L} {c c' : k[X]} {f : K → L} (hf : Function.Injective f)
    (hc : c.Monic) (hc' : c'.Monic) (hi : Irreducible c) (hi' : Irreducible c')
    (χ : ι → k) (χ' : ι' → k) (t : ι → ℕ) (t' : ι' → ℕ) {B : ℕ}
    (hχ : ∀ i, (f (algebraMap k K (χ i))) ^ B = 1)
    (hχ' : ∀ i, (f (algebraMap k K (χ' i))) ^ B = 1)
    (hP : ((c.aroots K).map f).prod ^ B ≠ 1) (h_same : A.charpoly = A'.charpoly)
    (h_kill : aeval A (rootImage f (c * ∏ i, (X - C (χ i)) ^ t i)) = 0)
    (h_kill' : aeval A' (rootImage f (c' * ∏ i, (X - C (χ' i)) ^ t' i)) = 0)
    (h_det : A.det = (rootImage f (c * ∏ i, (X - C (χ i)) ^ t i)).roots.prod) :
    c = c' := by
  let Aux := ∏ i, (X - C (χ i)) ^ t i
  let Aux' := ∏ i, (X - C (χ' i)) ^ t' i
  have hAux : Aux ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)
  have hAux' : Aux' ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)
  change aeval A (rootImage f (c * Aux)) = 0 at h_kill
  change aeval A' (rootImage f (c' * Aux')) = 0 at h_kill'
  change A.det = (rootImage f (c * Aux)).roots.prod at h_det
  rw [rootImage_mul f hc.ne_zero hAux] at h_kill h_det
  rw [rootImage_mul f hc'.ne_zero hAux'] at h_kill'
  have h_aux : ∀ x, (rootImage f Aux).IsRoot x → x ^ B = 1 :=
    fun _ hx ↦ aux_root_power f χ t hχ hx
  have h_aux' : ∀ x, (rootImage f Aux').IsRoot x → x ^ B = 1 :=
    fun _ hx ↦ aux_root_power f χ' t' hχ' hx
  have h_det_ne : A.det ^ B ≠ 1 := by
    have hp : (rootImage f c).Monic := rootImage_monic f c
    have ht : (rootImage f Aux).Monic := rootImage_monic f Aux
    rw [h_det, roots_mul (mul_ne_zero hp.ne_zero ht.ne_zero), Multiset.prod_add, mul_pow,
      roots_product_pow_eq_one ht.ne_zero h_aux, mul_one,
      roots_rootImage_prod]
    exact hP
  obtain ⟨x, hx, hx'⟩ :=
    shared_primitive_root_of_det h_same h_det_ne h_aux h_aux' h_kill h_kill'
  exact label_eq_of_transformed_shared_root hc hc' hi hi' hf hx hx'

end New

open Fintype Matrix Polynomial

namespace New

open GaloisRep

section Aux

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {k : Type} [Field k] [Finite k]

/-- Character scaling names preserve the auxiliary exponent after faithful evaluation
and transport to the p-adic coefficient field. -/
theorem tame_aux_char_killed {χ : MulChar k ℂ} {B : ℕ} (hχ : χ ^ B = 1) :
    (ιℓ (faithfulChar k (algebraMap k (AlgebraicClosure k)
      (charName (faithfulChar k) χ).val))) ^ B = 1 := by
  have ha := charName_pow_eq_one (T := faithfulChar k) hχ
  rw [← map_pow, ← map_pow, ← map_pow, ha, map_one, map_one, map_one]

/-- The primitive determinant product remains nontrivial after the p-adic embedding. -/
theorem tame_primitive_prod_not_killed {r : ℕ} {c : k[X]}
    (hc : IsPrimitivePolynomial r c) {B : ℕ} (hB : B ≠ 0) (hBq : B < Nat.card k - 1) :
    ((c.aroots (AlgebraicClosure k)).map (fun z ↦ ιℓ (faithfulChar k z))).prod ^ B ≠ 1 := by
  intro h
  apply primitive_label_norm_chars_not_killed hc hB hBq
  apply (ιℓ : ℂ ≃+* PadicAlgCl ℓ).injective
  simpa only [map_pow, map_multiset_prod, Multiset.map_map, Function.comp_def, map_one] using h

end Aux

section Actual

variable {E n : Type} [Field E] [EmbeddedNumberField E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Nonempty n]
  {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]

/-- Two definite lifts with the same Hecke system cannot carry distinct primitive local
labels, provided the tame determinant-compatible product factors are known at one place. -/
theorem rigid_label_of_common_definite_eigen
    {κ : (NumberField.InfinitePlace E → ℕ → ℕ) × (NumberField.InfinitePlace E → ℤ)}
    {f f' : Gf E n → WeylIndex n κ.1 → ℂ}
    (hf : f ∈ (stdSpace E n).forms κ) (hf' : f' ∈ (stdSpace E n).forms κ)
    {H : FinPlace E → ℂ[X]} (he : IsEigenform f H) (he' : IsEigenform f' H)
    {w : FinPlace E} {hw : w.IsSplit} {A : ClosurePlace} (hA : IsPlaceOver A w)
    (hℓ : A.valuation (ℓ : Ω) = 1)
    {d B s s' : ℕ} {c c' : (ResField w)[X]}
    (hc : IsPrimitivePolynomial d c) (hc' : IsPrimitivePolynomial d c')
    {χ : Fin s → MulChar (ResField w) ℂ} {χ' : Fin s' → MulChar (ResField w) ℂ}
    {t : Fin s → ℕ} {t' : Fin s' → ℕ}
    (hB : B ≠ 0) (hBq : B < Nat.card (ResField w) - 1)
    (hχ : ∀ j, (χ j) ^ B = 1) (hχ' : ∀ j, (χ' j) ^ B = 1)
    (h_p : HasProductLabel f hw (faithfulChar (ResField w)) d c χ t)
    (h_p' : HasProductLabel f' hw (faithfulChar (ResField w)) d c' χ' t') :
    c = c' := by
  let T := faithfulChar (ResField w)
  let φ : AlgebraicClosure (ResField w) → PadicAlgCl ℓ := fun z ↦ ιℓ (T z)
  obtain ⟨R, hR⟩ := (sphericalCompat_std (ℓ := ℓ) w hf he).1
  obtain ⟨R', hR'⟩ := (sphericalCompat_std (ℓ := ℓ) w hf' he').1
  obtain ⟨σ, hσ⟩ := (exists_isTameExponent T hA d).1
  have h_same := attached_charpoly_eq hR hR' σ.val
  have hkill := ((Attached.isLabelledAt hf he hR h_p hA).2.2 hσ).1 hℓ
  have hkill' := ((Attached.isLabelledAt hf' he' hR' h_p' hA).2.2 hσ).1 hℓ
  have hdet := (Attached.detLabelledAt hf he hR h_p hA) hσ hℓ
  exact label_eq_of_tame_blocks (f := φ) ((ιℓ : ℂ ≃+* PadicAlgCl ℓ).injective.comp
      (IsFaithfulMulChar.injective (T := T))) hc.1.1 hc'.1.1 hc.2.1 hc'.2.1
    (fun i ↦ (charName T (χ i)).val) (fun i ↦ (charName T (χ' i)).val) t t'
    (fun i ↦ tame_aux_char_killed (ℓ := ℓ) (hχ i))
    (fun i ↦ tame_aux_char_killed (ℓ := ℓ) (hχ' i))
    (tame_primitive_prod_not_killed (ℓ := ℓ) hc hB hBq) h_same
    (by simpa only [rootImage, pow_one, φ, T, Function.comp_apply] using hkill)
    (by simpa only [rootImage, pow_one, φ, T, Function.comp_apply] using hkill')
    (by simpa only [rootImage, pow_one, φ, T, Function.comp_apply] using hdet)

end Actual

end New

end
