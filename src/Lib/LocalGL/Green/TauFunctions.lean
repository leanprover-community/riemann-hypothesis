module

import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Linter.Style
import TauCeti.Analysis.Real.Inequalities
public import TauCeti.NumberTheory.MulChar.ThetaChar.Basic
import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv
import TauCeti.NumberTheory.SecondMoment.LabelStructure
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
public import Lib.LocalGL.Green.FaithfulCharacter
public import Lib.LocalGL.Green.HallAlgebra
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Basic
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Degree.Bounds
import Lib.General.NumberTheory.FrobeniusOrbits
import Lib.LocalGL.Green.CuspidalFunctions

/-!
# Green's characters of GL_n over a finite field: θ_x, τ_P, labels and their degrees

This file studies Green's characters of `GL n k` over a finite field `k` that are attached to
squarefree polynomials. These characters live in `New.Hall k`, the complex-valued functions on
similarity classes of square matrices of all sizes, with parabolic induction as product. A faithful
character `T` of the algebraic closure `K` gives characters `θ_x = New.thetaChar T Q x`. For a label
`c`, they also give the product `Ξ_c = New.labelChar T c` of the `τ_P` over the irreducible factors
`P` of `c`. The file proves the symmetries of `θ_x`. It shows that the `τ_P` are cuspidal and
orthonormal and do not depend on the chosen root.

## Main definitions and results

* `New.thetaChar` raises a faithful character `T` of the algebraic closure to the power attached
  to an element `x` of the subfield with `Q` elements.
* `New.greenTau`, `New.labelChar`: the function `τ_P` of an irreducible `P`, and the product `Ξ_c`
  of the `τ_P` over the irreducible factors of `c`.
* `New.IsLabel`: labels of degree `r`, which are monic squarefree polynomials with nonzero constant
  term.
* `New.charName`: for `T` faithful, the isomorphism χ ↦ x_χ from the multiplicative characters of
  the finite field k onto k^×; its inverse sends a unit a to the restriction of θ_a to k.
* `New.rankInner_greenTau`: the `τ_P` are orthonormal.
* `New.labelChar_degree_bounds`: let `q = |k|`. Let `c` be a label of degree `r`
  (`New.IsLabel r c`), with `r = card n`. Let `Ξ = New.labelChar T c` on `GL n k`. Then the real
  part of `Ξ(1)` is non-negative. Also `Ξ(1) conj Ξ(1) / |GL n k|` is at least
  `(1 - r / q) / q ^ r`.

Notions from other files:
* `New.Hall.greenCuspidal`: The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the
  eigenvalue sum β_η with the inverse μ (`moebius`) of 𝟙 (for any F, `F.mulMoebius` is the pointwise
  product F·μ), multiplied in the induction product by the constant function 𝟙.
* `New.Hall.brauerLift`: The class function β_η sending an endomorphism to the sum of η over the
  roots in K of its characteristic polynomial, counted with multiplicity.
* `New.Hall.evalGL`: For a complex function F on similarity classes and an invertible matrix g in
  `GL n k`, indexed by a finite type n, the value of F at the class of the endomorphism of `n → k`
  given by g.
* `New.Hall.rankInner`: For n and complex functions F, H on similarity classes, the average over
  GL_n(k) of the conjugate of F times H.

## Relation to the literature

Known result: Green's characters of GL_n(F_q) and the parabolic-induction ring. Only cuspidal
characters and their products over squarefree polynomials are treated, named through a fixed
character of the algebraic closure, with cuspidality, orthonormality, independence of the chosen
root and a degree bound. Hall polynomials are not covered. Source: J. A. Green, The characters of
the finite general linear groups, Trans. AMS 80 (1955), Thms 2, 9, 12-14; for the ring on all
matrices, Z. Chen, arXiv 2408.06191, Prop. 3.2.

## References

* [Chen, *Hopf algebra and the duality operation for 𝔤𝔩_n(𝔽_q)* (Proposition 3.2)][chen2024]
* [Green, *The characters of the finite general linear groups* (Theorem 12, p. 439)][green1955]
* [Green, *The characters of the finite general linear groups* (Theorem 13, p. 439)][green1955]
* [Green, *The characters of the finite general linear groups* (Theorem 14, p. 443)][green1955]
-/

@[expose] public section

noncomputable section

namespace New

/-!
## Green's characters of squarefree polynomials and their idempotents

Choices are made with `Classical.epsilon`.
-/

section LabelDefs

open Polynomial UniqueFactorizationMonoid Hall Real Function

attribute [local instance low] Fintype.ofFinite

section

variable (k : Type*) [Field k] [Finite k]
  {K : Type*} [Field K] [Algebra k K] (T : MulChar K ℂ)
  {n : Type _} [Fintype n] [DecidableEq n]
  (Q r : ℕ) (P c : k[X]) (χ : MulChar k ℂ)

/-- The finite set of monic polynomials of degree r over the finite field k. -/
def monicsOfDegree : Finset k[X] := TauCeti.Polynomial.monicsOfDegree k r

variable {k}

/-- The character `θ_x = T ^ j` of `K`, where `j = T.thetaExponent (Q - 1) x`. -/
def thetaChar (x : K) : MulChar K ℂ := T.thetaChar (Q - 1) x

variable (K) in
/-- A chosen root of `P` in `K` (arbitrary if there is none). -/
def chosenRoot : K := Classical.epsilon fun x : K ↦ P.aeval x = 0

omit [Finite k] in
theorem aeval_chosenRoot {P : k[X]} {x : K} (hx : P.aeval x = 0) :
    P.aeval (chosenRoot K P) = 0 :=
  Classical.epsilon_spec (p := fun x : K ↦ P.aeval x = 0) ⟨x, hx⟩

omit [Finite k] in
theorem chosenRoot_X_sub_C (a : k) : chosenRoot K (X - C a) = algebraMap k K a := by
  have h_root : (X - C a).aeval (chosenRoot K (X - C a)) = 0 :=
    aeval_chosenRoot (x := algebraMap k K a) (by simp)
  simpa [sub_eq_zero] using h_root

/-- Green's class function `τ_P`: `(-1) ^ d` times the rank `d` part of `greenCuspidal k θ_x`,
where `d = deg P`, `x = chosenRoot K P` and `θ_x` is formed with `Q = |k| ^ d`. -/
def greenTau : Hall k :=
  (-1 : ℂ) ^ P.natDegree •
    (greenCuspidal k (thetaChar T (Nat.card k ^ P.natDegree) (chosenRoot K P))).rankPart
      P.natDegree

open scoped Classical in
/-- The multiplicative map c ↦ Ξ_c: the product, by parabolic induction, of τ_P over the monic
irreducible factors P of c with multiplicity; Ξ_0 = 0. -/
def labelChar : k[X] →* Hall k where
  toFun c := if c = 0 then 0 else ((normalizedFactors c).map (greenTau T)).prod
  map_one' := by simp
  map_mul' c d := by
    by_cases hc : c = 0
    · simp [hc]
    by_cases hd : d = 0
    · simp [hd]
    simp [hc, hd, normalizedFactors_mul hc hd]

/-- `c` is a label of degree `r`: a monic squarefree polynomial over `k` of degree `r` with nonzero
constant term. -/
def IsLabel : Prop := c.Monic ∧ Squarefree c ∧ c.natDegree = r ∧ c.coeff 0 ≠ 0

/-- The class function χ∘det on endomorphisms of every dimension, written through the constant
term of the characteristic polynomial. -/
def detChar : Hall k := fun c : SimClass k ↦ χ ((-1) ^ c.dim * c.charpoly.coeff 0)

open Matrix in
/-- The group of the invertible matrices `1 + v λ`, for a given row `λ = l` and all columns `v`. -/
def hyperplaneGroup {k r : Type*} [Field k] [Fintype r] [DecidableEq r]
    (l : r → k) : Subgroup (GL r k) where
  carrier := {s : GL r k | ∃ v : r → k, s.val = 1 + vecMulVec v l}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro s t ⟨v, hv⟩ ⟨v', hv'⟩
    refine ⟨v + s.val *ᵥ v', ?_⟩
    rw [Units.val_mul, hv', mul_add, mul_one, mul_vecMulVec, add_vecMulVec, ← add_assoc, ← hv]
  inv_mem' := by
    rintro s ⟨v, hv⟩
    refine ⟨-(s⁻¹.val *ᵥ v), ?_⟩
    rw [neg_vecMulVec, ← mul_vecMulVec, eq_add_neg_iff_add_eq, ← s.inv_mul, hv, mul_add, mul_one]

open scoped Classical in
/-- For a vector `l : n → k`, the element ∑ χ(det h)⁻¹ h of ℂ[GL_n(k)], summed over the invertible
h of the form 1 + u lᵀ with u a column vector. -/
def hyperplaneSum (l : n → k) : MonoidAlgebra ℂ (GL n k) :=
  groupAlgElem fun h : GL n k ↦
    if ∃ u : n → k, h.val = 1 + Matrix.vecMulVec u l then χ⁻¹ h.val.det else 0

variable (n)

open scoped Classical in
/-- The element e_c = ∑ (Ξ_c(1)/|G|)·conj Ξ_c(g)·g of ℂ[G], G = GL_n(k), Ξ_c formed with
`New.faithfulChar`, if c is a label of degree |n|; zero otherwise. -/
def labelIdem : MonoidAlgebra ℂ (GL n k) :=
  let Ξ := (labelChar (faithfulChar k) c).evalGL (n := n)
  if IsLabel (Fintype.card n) c then
    groupAlgElem fun g ↦ Ξ 1 / Nat.card (GL n k) * starRingEnd ℂ (Ξ g)
  else
    0

end

end LabelDefs

/-!
## The characters θ_x and the name x_χ of a character of k^×

Fix a multiplicative character `T : K → ℂ`. For x with x^(Q−1) = 1, `thetaChar T Q x` is the
character θ_x = T^e, where T(x) = exp(2πi/(Q−1))^e.

* `New.thetaChar_apply_pow`: the key symmetry, θ_x(z^m) = (T^a)(x) when T(z) = exp(2πi/N)^a and
  N = (Q − 1)m ≠ 0. It gives `New.thetaChar_mul` (θ_{xy} = θ_x θ_y on (Q−1)-th roots of unity) and
  `New.thetaChar_eq_apply_norm_pow` (the change from Q to Q^r is composition with a norm).
-/

section ThetaCharacters

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] (T : MulChar K ℂ)
  {Q Q' m : ℕ} {x y z : K}

open Complex MulChar Finite Nat Units

/-- Let `T` be a multiplicative character of the field `K`, and let `θ_x = thetaChar T Q x` be the
character `T ^ j` of `K`, where `j = T.thetaExponent (Q - 1) x`.
Suppose `N ≠ 0`, `N = (Q − 1)m` and `x^{Q−1} = 1`. If `z ∈ K`
satisfies `T(z) = exp(2πi/N)^a`, then `θ_x(z^m) = T(x)^a`. -/
lemma thetaChar_apply_pow (hx : x ^ (Q - 1) = 1) {a N : ℕ} (hN : N ≠ 0)
    (hN_eq : N = (Q - 1) * m) (hTz : T z = exp (2 * Real.pi * I / N) ^ a) :
    thetaChar T Q x (z ^ m) = (T ^ a) x :=
  T.thetaChar_apply_pow hx hN hN_eq hTz

/-- Let Q ≥ 2 and let x, y, z in K satisfy x^(Q−1) = y^(Q−1) = z^(Q−1) = 1. Then
θ_{xy}(z) = θ_x(z)·θ_y(z), where all three characters are formed with Q. -/
lemma thetaChar_mul (hQ : 2 ≤ Q) (hx : x ^ (Q - 1) = 1) (hy : y ^ (Q - 1) = 1)
    (hz : z ^ (Q - 1) = 1) :
    thetaChar T Q (x * y) z = thetaChar T Q x z * thetaChar T Q y z :=
  T.thetaChar_mul (sub_ne_zero_of_lt hQ) hx hy hz

/-- Change of Q. Let `T` be a multiplicative character of the field `K`, and let θ_x, formed with
Q, be the character T^j of `K` with j = `T.thetaExponent (Q - 1) x`.
Let Q ≥ 2, Q' = Q^r ≥ 2, x^(Q−1) = 1, y = x^a and z^(Q'−1) = 1. Then θ_y(z), formed with Q', equals
θ_x(z^(1 + Q + … + Q^(r−1)))^a, formed with Q; the power of z is its norm from the field with Q'
elements to the field with Q elements. -/
lemma thetaChar_eq_apply_norm_pow (hQ : 2 ≤ Q) (hx : x ^ (Q - 1) = 1) {r a : ℕ} (hQ' : 2 ≤ Q')
    (hr : Q' = Q ^ r) (hxy : x ^ a = y) (hz : z ^ (Q' - 1) = 1) :
    thetaChar T Q' y z = thetaChar T Q x (z ^ ∑ i ∈ Finset.range r, Q ^ i) ^ a := by
  subst hr hxy
  exact T.thetaChar_eq_apply_norm_pow hQ (by rintro rfl; lia) a hx hz

variable [IsFaithfulMulChar K T]

/-- Let `T` be faithful (`New.IsFaithfulMulChar`) and `a` a unit of the finite field `k`. If θ_a,
formed with Q = |k|, is trivial on the units of `k`, then `a = 1`. -/
lemma eq_one_of_thetaChar_algebraMap_eq_one {a : kˣ}
    (h_theta_one :
      ∀ y : kˣ, thetaChar T (Nat.card k) (algebraMap k K a) (algebraMap k K y) = 1) :
    a = 1 := by
  exact T.eq_one_of_thetaChar_algebraMap_eq_one
    (fun x hx ↦ val_eq_one.mp ((map_eq_one_iff (algebraMap k K) (algebraMap k K).injective).mp
      ((map_eq_one_iff T IsFaithfulMulChar.injective).mp hx)))
    h_theta_one

/-- For `T` faithful (`New.IsFaithfulMulChar`), the group isomorphism χ ↦ x_χ from the
multiplicative characters of `k` to `kˣ`, inverse to a ↦ θ_a restricted to `k`, with θ_a formed
with Q = |k|. -/
noncomputable def charName : MulChar k ℂ ≃* kˣ :=
  -- `R a` is the restriction of θ_a to `k`.
  let R : kˣ →* MulChar k ℂ :=
    MonoidHom.mk'
      (fun a ↦ ⟨(thetaChar T (Nat.card k) (algebraMap k K a)).toMonoidHom.comp (algebraMap k K),
        by simp⟩)
      (fun a b ↦ MulChar.ext fun y ↦ by
        -- At `y`, this is θ_{ab} = θ_a θ_b on the (|k| - 1)-th roots of unity.
        change thetaChar T (Nat.card k) (algebraMap k K ↑(a * b)) (algebraMap k K y) =
          thetaChar T (Nat.card k) (algebraMap k K a) (algebraMap k K y) *
            thetaChar T (Nat.card k) (algebraMap k K b) (algebraMap k K y)
        simp [thetaChar_mul T one_lt_card, algebraMap_pow_card_pred_eq_one])
  MulEquiv.symm
    (MulEquiv.ofBijective R (by
      -- `R` is injective, and `kˣ` has as many elements as its character group.
      have h_inj : Function.Injective R :=
        (injective_iff_map_eq_one R).mpr fun a ha ↦
          eq_one_of_thetaChar_algebraMap_eq_one T fun y ↦
            -- `R a y` is by definition the value of θ_a at `y`.
            (DFunLike.congr_fun ha (y : k)).trans (MulChar.one_apply_coe y)
      exact h_inj.bijective_of_nat_card_le (card_eq_card_units_of_hasEnoughRootsOfUnity k ℂ).le))

/-- Let `T` be faithful (`K` algebraically closed, `T : K → ℂ` injective), and let θ_a = T^j
(j = `MulChar.thetaExponent`) be formed with Q = |k|. Let x_χ = `charName T χ` ∈ kˣ be the element
attached to a multiplicative character χ of `k` by inverting the isomorphism a ↦ θ_a restricted to
`k`. Then θ_{x_χ}(y) = χ(y) for all y ∈ k, so every χ is the restriction of θ_{x_χ} to `k`. -/
lemma thetaChar_charName (χ : MulChar k ℂ) (y : k) :
    thetaChar T (Nat.card k) (algebraMap k K (charName T χ)) (algebraMap k K y) = χ y := by
  exact DFunLike.congr_fun ((charName T).symm_apply_apply χ) y

variable {T}

lemma charName_pow_eq_one {χ : MulChar k ℂ} {M : ℕ} (hχ : χ ^ M = 1) :
    (charName T χ).val ^ M = (1 : k) := by
  simp [← val_pow_eq_pow_val, ← map_pow, hχ]

end ThetaCharacters

/-!
## Green's functions τ_P: cuspidality, orthonormality, independence of the root

Up to the sign `(-1)^d`, `τ_P` is the part of rank `d = deg P` of `New.Hall.greenCuspidal k θ_x`.
Here `x` is a chosen root of `P` in `K` and `Q = |k|^d`. `rankPart d` keeps rank `d`, and
`rankInner d` is the inner product on `GL_d(k)`.
-/

section GreenTau

open Polynomial Hall IsAlgClosed FiniteField Multiset UniqueFactorizationMonoid

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] {T : MulChar K ℂ} {P : k[X]}

/-- Let `T : K → ℂ` be any multiplicative character of a field `K` over the finite field `k`. For
`P` monic and irreducible over `k`, the label character `labelChar T P` (the parabolic-induction
product of Green's class functions over the monic irreducible factors) is the single function
`τ_P = greenTau T P`. -/
@[simp]
lemma labelChar_eq_greenTau (T : MulChar K ℂ) (hP : Irreducible P) (hP_monic : P.Monic) :
    labelChar T P = greenTau T P := by
  classical
  simp [labelChar, normalizedFactors_irreducible hP, hP_monic.normalize_eq_self, hP.ne_zero]

/-- For irreducible `P` with a root in `K`, the Hall equivalence identifies `New.greenTau T P`
with Tau Ceti's `greenTau T P`. -/
private lemma hallEquiv_greenTau (hP : Irreducible P) {x : K} (hx : P.aeval x = 0) :
    hallEquiv (greenTau T P) = TauCeti.HallAlgebra.greenTau T P := by
  rw [greenTau, hallEquiv_smul, hallEquiv_rankPart_greenCuspidal,
    TauCeti.HallAlgebra.greenTau_eq T hP (aeval_chosenRoot hx)]
  rfl

/-- Over an algebraically closed field `K`, the Hall equivalence sends `labelChar T c` to
Tau Ceti's `labelChar T c`. -/
private lemma hallEquiv_labelChar [IsAlgClosed K] (T : MulChar K ℂ) (c : k[X]) :
    hallEquiv (labelChar T c) = TauCeti.HallAlgebra.labelChar T c := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp [labelChar]
  · rw [show labelChar T c = ((normalizedFactors c).map (greenTau T)).prod by simp [labelChar, hc],
      TauCeti.HallAlgebra.labelChar_apply_of_ne_zero T hc]
    have h_irred : ∀ P ∈ normalizedFactors c, Irreducible P := irreducible_of_normalized_factor
    generalize normalizedFactors c = s at h_irred ⊢
    induction s using Multiset.induction with
    | empty => simp
    | cons P s ih =>
      have hP : Irreducible P := h_irred P (Multiset.mem_cons_self P s)
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero K P hP.degree_pos.ne'
      rw [Multiset.map_cons, Multiset.prod_cons, hallEquiv_mul, hallEquiv_greenTau hP hx,
        ih (fun Q hQ ↦ h_irred Q (Multiset.mem_cons_of_mem hQ)),
        Multiset.map_cons, Multiset.prod_cons]

/-- Let `T` be any multiplicative character of the field `K` over `k`, and let P be any polynomial
over `k`, of degree d. Green's class function τ_P is (−1)^d times the rank d part of
`greenCuspidal k θ_x`, where x = `chosenRoot K P` and θ_x = T^j (j = `MulChar.thetaExponent`) is
formed with Q = |k|^d. Then τ_P is cuspidal: its mean over block triangular matrices with given
diagonal blocks vanishes whenever both blocks have nonzero dimension.

This is the cuspidality assertion in the theorem of Green and Deligne–Lusztig on characters of GL_n
over a finite field attached to the Coxeter torus, for τ_P defined by Green's formula.
Irreducibility is not stated here. -/
lemma isCuspidal_greenTau : (greenTau T P).IsCuspidal := by
  let := Fintype.ofFinite k
  rw [isCuspidal_iff_tauCeti, greenTau, hallEquiv_smul, hallEquiv_rankPart_greenCuspidal]
  exact ((TauCeti.HallAlgebra.isCuspidal_greenCuspidal K _).rankPart P.natDegree).smul _

lemma greenTau_eq_zero_of_dim_ne (c : SimClass k) (hc : c.dim ≠ P.natDegree) :
    greenTau T P c = 0 := by
  simp [hc, greenTau]

/-- If the endomorphism σ of L is y ↦ y^(q^i) with q = |k|, then the roots of σP in the
algebraically closed field K are the q^i-th powers of the roots of P, with multiplicity. -/
lemma aroots_map_frobenius_pow [IsAlgClosed K] {L : Type*} [Field L] [Algebra L K] {i : ℕ}
    (σ : L →+* L) (hσ : ∀ y : L, σ y = y ^ Nat.card k ^ i) (P : L[X]) :
    (P.map σ).aroots K = (P.aroots K).map fun z : K ↦ z ^ Nat.card k ^ i := by
  -- Apply `Splits.roots_map` to the `i`-th power of the Frobenius map of `K`, which extends `σ`.
  let h_fintype : Fintype k := Fintype.ofFinite k
  have h_map : (P.map σ).map (algebraMap L K) =
      (P.map (algebraMap L K)).map (frobeniusAlgHom k K ^ i).toRingHom := by
    aesop (add simp coe_frobeniusAlgHom)
  rw [aroots_def, aroots_def, h_map, (splits _).roots_map]
  exact Multiset.map_congr rfl fun y _ ↦ by simp [coe_frobeniusAlgHom]

/-- A root `x` of an irreducible `P` with `P(0) ≠ 0` is a `(Q - 1)`-th root of unity, where
`Q = |k| ^ deg P ≥ 2`. -/
lemma root_pow_card_pow_pred_eq_one (hP : Irreducible P) (hP_coeff : P.coeff 0 ≠ 0) {x : K}
    (hx : P.aeval x = 0) :
    x ^ (Nat.card k ^ P.natDegree - 1) = 1 ∧ 2 ≤ Nat.card k ^ P.natDegree := by
  have hQ : 2 ≤ Nat.card k ^ P.natDegree := Nat.one_lt_pow hP.natDegree_pos.ne' Finite.one_lt_card
  have hx0 : x ≠ 0 := fun h ↦ hP_coeff (by simpa [h, aeval_def] using hx)
  have h_fix : x ^ Nat.card k ^ P.natDegree = x :=
    (root_pow_card_pow_eq_self_iff hP hx).2 dvd_rfl
  exact ⟨(pow_pred_eq_one_iff hQ).mpr ⟨hx0, h_fix⟩, hQ⟩

/-- For `a ≠ 0`, in rank `deg P` (`rankPart` keeps the values on classes of dimension `deg P` and is
zero elsewhere), replacing the root `x` by `x ^ a` in `θ_x` has the same effect on
`New.Hall.greenCuspidal` as composing `θ_x` with the `a`-th power map. -/
lemma rankPart_greenCuspidal_pow (hP : Irreducible P) (hP_coeff : P.coeff 0 ≠ 0) {x : K}
    (hx : P.aeval x = 0) {a : ℕ} [NeZero a] :
    let d := P.natDegree
    (greenCuspidal k (thetaChar T (Nat.card k ^ d) (x ^ a))).rankPart d =
      (greenCuspidal k fun z : K ↦ thetaChar T (Nat.card k ^ d) x (z ^ a)).rankPart d := by
  obtain ⟨hx_pow, _⟩ := root_pow_card_pow_pred_eq_one hP hP_coeff hx
  apply hallEquiv.injective
  rw [hallEquiv_rankPart_greenCuspidal, hallEquiv_rankPart_greenCuspidal]
  exact TauCeti.HallAlgebra.rankPart_greenCuspidal_thetaChar_pow T
    hP.natDegree_pos.ne' hx_pow (NeZero.ne a)

variable [IsFaithfulMulChar K T]

/-- For irreducible `P` with `P.coeff 0 ≠ 0`, any root `x` of `P` may replace the chosen one in the
definition of `greenTau T P`.

This is a case of Green's independence of the cuspidal character from the chosen root, with the
class function defined by Green's formula rather than by Deligne–Lusztig induction. -/
lemma greenTau_eq (hP : Irreducible P) (h0 : P.coeff 0 ≠ 0) {x : K} (hx : P.aeval x = 0) :
    greenTau T P = (-1 : ℂ) ^ P.natDegree •
      (greenCuspidal k (thetaChar T (Nat.card k ^ P.natDegree) x)).rankPart P.natDegree := by
  -- The chosen root is a Frobenius conjugate `x ^ Nat.card k ^ i` of `x`, and Frobenius permutes
  -- the eigenvalues over which `brauerLift` sums.
  obtain ⟨i, -, hi⟩ : ∃ i < P.natDegree, x ^ Nat.card k ^ i = chosenRoot K P :=
    exists_pow_card_pow_eq_of_root hP hx (aeval_chosenRoot hx)
  have h_roots (c : SimClass k) :
      (c.charpoly.aroots K).map (fun z : K ↦ z ^ Nat.card k ^ i) = c.charpoly.aroots K := by
    let h_fintype : Fintype k := Fintype.ofFinite k
    rw [← aroots_map_frobenius_pow (.id k) (by simp [pow_card_pow]), c.charpoly.map_id]
  have h_brauer (η : K → ℂ) :
      brauerLift k (fun z : K ↦ η (z ^ Nat.card k ^ i)) = brauerLift k η := by
    funext c
    simpa [brauerLift] using congrArg (fun s ↦ (s.map η).sum) (h_roots c)
  simp_rw [greenTau, ← hi, rankPart_greenCuspidal_pow hP h0 hx, greenCuspidal, h_brauer]

open scoped Classical in
/-- Let `T` be a faithful multiplicative character of the algebraically closed field `K ⊇ k`
(`IsFaithfulMulChar`), and let `P` be monic irreducible with `P(0) ≠ 0`. Let `τ_P = greenTau T P` be
Green's class function: `(-1)^d` times the rank `d = deg P` part of `greenCuspidal k θ_x`, where `x`
is a chosen root of `P` in `K`. (a) For `S` monic irreducible with `S(0) ≠ 0`, the inner product of
`τ_P` and `τ_S` on `GL_{deg P}(k)` (the mean over the group of conj τ_P · τ_S) is `1` if `P = S` and
`0` otherwise. (b) If `P(1) ≠ 0`, then `New.Hall.skew` of `τ_P` against the constant function `1` in
rank `deg P` vanishes: for every class `a`, the average over `b ∈ GL_{deg P}(k)` of conj `τ_P(b)`
times the block average of `1` at `(a, b)` is zero. Here `1` is `constOne`, and its block average is
its mean over block triangular matrices with diagonal blocks `a`, `b`. -/
lemma rankInner_greenTau (hP : Irreducible P) (h0 : P.coeff 0 ≠ 0) (hm : P.Monic) :
    -- (a)
    (∀ S : k[X], Irreducible S → S.Monic → S.coeff 0 ≠ 0 →
      rankInner P.natDegree (greenTau T P) (greenTau T S) = if P = S then 1 else 0) ∧
    -- (b)
    (P.eval 1 ≠ 0 → skew P.natDegree (greenTau T P) constOne = 0) := by
  -- Both parts follow by transporting Tau Ceti's orthonormality and orthogonality to `constOne`
  -- along `hallEquiv`.
  let := Classical.decEq k
  let := Fintype.ofFinite k
  have hT : Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1} :=
    IsFaithfulMulChar.injective.injOn
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero K P hP.degree_pos.ne'
  refine ⟨fun S hS hSm hS0 ↦ ?_, fun h1 ↦ funext fun a ↦ ?_⟩
  · obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero K S hS.degree_pos.ne'
    rw [rankInner_eq_tauCeti, hallEquiv_greenTau hP hx, hallEquiv_greenTau hS hy]
    convert TauCeti.HallAlgebra.rankInner_greenTau hT hP hm h0 ⟨x, hx⟩ hS hSm hS0
  · rw [skew, rankInner_eq_tauCeti, hallEquiv_greenTau hP hx, hallEquiv_blockAverage,
      hallEquiv_constOne, ← TauCeti.HallAlgebra.mulAdjoint_apply,
      TauCeti.HallAlgebra.mulAdjoint_greenTau_constOne_eq_zero hT hP h0 h1 ⟨x, hx⟩]
    rfl

end GreenTau

/-!
## Lower bound for the degrees of Green's characters

The degree positivity and Plancherel-weight lower bound for `New.labelChar T c` are transported
from `TauCeti.HallAlgebra` along `hallEquiv`.
-/

section LabelDegree

open Complex Hall ComplexOrder

variable {k n : Type*} {r : ℕ}
  (K : Type*) [Field k] [Field K] [Algebra k K]
  {T : MulChar K ℂ} [IsFaithfulMulChar K T] [Fintype n] {c : Polynomial k}

/-- Induction on labels: start from `1` and multiply by monic irreducible polynomials other than
`X`. -/
@[elab_as_elim]
lemma IsLabel.induction_irreducible_mul [IsAlgClosed K] {p : ℕ → Polynomial k → Prop}
    (hc : IsLabel r c) (h_one : p 0 1)
    (h_step : ∀ (P : Polynomial k) (r : ℕ) (c : Polynomial k) (ξ : K), P.Monic → Irreducible P →
      P.coeff 0 ≠ 0 → P.aeval ξ = 0 → p r c →
      p (P.natDegree + r) (P * c)) :
    p r c := by
  obtain ⟨h_monic, h_sqfree, rfl, h_coeff⟩ := hc
  refine (TauCeti.SecondMoment.isLabel_iff.mpr ⟨h_monic, h_sqfree, h_coeff⟩
    ).induction_on_irreducible_mul (p := fun c ↦ p c.natDegree c)
    (by rw [Polynomial.natDegree_one]; exact h_one) fun P c hPm hPi hP0 hc _ ih ↦ ?_
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_aeval_eq_zero K P hPi.degree_pos.ne'
  rw [hPm.natDegree_mul hc.monic]
  exact h_step P c.natDegree c ξ hPm hPi hP0 hξ ih

variable [Finite k]

/-- A label stays a label over an extension field, as a finite field is perfect. -/
lemma IsLabel.map (hc : IsLabel r c) : IsLabel r (c.map (algebraMap k K)) := by
  obtain ⟨h_monic, h_sqfree, _, _⟩ := hc
  have h_sep : c.Separable := PerfectField.separable_iff_squarefree.mpr h_sqfree
  exact ⟨h_monic.map _, h_sep.map.squarefree, by simpa, by simpa⟩

/-- For a real number q > 1 and m : ℕ, (q - m) q^m ∏_{i<m} q^i ≤ q ∏_{i<m} (q^(i+1) - 1). Divided by
q^(m+1) ∏_{i<m} q^i, this says that ∏_{i<m} (1 - q^(-(i+1))) is at least 1 - m/q. -/
lemma _root_.sub_mul_pow_mul_prod_le_mul_prod {q : ℝ} (hq : 1 < q) (m : ℕ) :
    (q - m) * q ^ m * ∏ i ∈ Finset.range m, q ^ i ≤
      q * ∏ i ∈ Finset.range m, (q ^ (i + 1) - 1) := by
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, ← Nat.choose_two_right]
  exact Real.sub_mul_pow_mul_pow_choose_le_mul_prod_pow_sub_one hq.le m

/-- Let `T` be a faithful multiplicative character of the algebraically closed field `K ⊇ k`
(`IsFaithfulMulChar`), and let `c` be a label of degree `r = card n`, i.e. a monic squarefree
polynomial over `k` of degree `r` with nonzero constant term. Let `q = |k|`, and let
`Ξ = labelChar T c` be the class function on `GL n k` obtained by parabolic induction from the
product of Green's functions `τ_P` over the monic irreducible factors `P` of `c`. (a) The real part
of `Ξ(1)` is non-negative. (b) `Ξ(1) conj Ξ(1) / |GL n k|` is at least `(1 - r / q) / q ^ r` in the
order of `ℂ`, so it is a real number. These bounds are consequences of the degree formula of Green
and Deligne–Lusztig for the characters attached to labels; the exact degree is not stated here. -/
lemma labelChar_degree_bounds [DecidableEq n] (hc : IsLabel (Fintype.card n) c) :
    let d := (labelChar T c).evalGL (n := n) 1
    0 ≤ d.re ∧
    ((1 - Fintype.card n / Nat.card k) / Nat.card k ^ Fintype.card n : ℝ) ≤
      d / Nat.card (GL n k) * star d := by
  -- Identify `Ξ(1)` with Tau Ceti's `toClassFunction` at `1`, where it is real and positive.
  set d' := ((TauCeti.HallAlgebra.labelChar T c).toClassFunction n).val 1
  have hd : (labelChar T c).evalGL (n := n) 1 = d' := by
    dsimp only [d']
    rw [TauCeti.HallAlgebra.toClassFunction_apply, ← hallEquiv_labelChar, hallEquiv_apply,
      simClassEquiv_symm_ofEnd]
    rfl
  have hsplits : (c.map (algebraMap k K)).Splits := IsAlgClosed.splits _
  have him : d'.im = 0 := TauCeti.HallAlgebra.toClassFunction_labelChar_one_im T hsplits
  have hre_eq : d' = (d'.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im, him])
  refine ⟨?_, ?_⟩
  · rw [hd]
    exact (TauCeti.HallAlgebra.toClassFunction_labelChar_one_re_pos T hc.1.ne_zero hsplits
      hc.2.2.1.symm).le
  · rw [hd, hre_eq, star_def, conj_ofReal,
      show (d'.re : ℂ) / (Nat.card (GL n k) : ℂ) * (d'.re : ℂ) =
        ((d'.re ^ 2 / (Nat.card (GL n k) : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.real_le_real.mpr <|
      TauCeti.HallAlgebra.one_sub_div_div_pow_le_toClassFunction_labelChar_one_re_sq_div_natCard_GL
        T hc.1.ne_zero hsplits hc.2.2.1.symm

end LabelDegree

end New

end
