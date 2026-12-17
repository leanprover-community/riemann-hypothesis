module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import TauCeti.Data.Finsupp.Weight
import TauCeti.LinearAlgebra.Matrix.EntryFiltration
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.FactorFiltration
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.LeviConjugation
import TauCeti.RingTheory.MvPolynomial.GaussFiltration
public import New.UpperBound.ElementaryDivisors.RootLemma

/-!
# The substitution by Frobenius powers of generic matrices; weight and defect

Fix a Frobenius cycle `T` (`New.FrobeniusCycle`; letters `s : ZMod N`, even or odd, `P` a power of
the prime `p`, `q = P ^ N`, `w ^ 2 = p`). The twists `T.embedding s g` are not algebraic in `g`, but
modulo `p` they are entrywise powers of one another. So we take one generic `k × k` matrix for each
letter (a copy) and let the copy `s - d`, `0 ≤ d ≤ ℓ`, act on the letter `s` through its entrywise
power `P ^ d`, or through the cofactor matrix of this power if `s` is odd; the last factor, `d = ℓ`,
acts on the deep variables only. The matrix of this substitution on forms is
`New.FrobeniusCycle.substitutionOperator` at the factors `New.FrobeniusCycle.frobGenericMatrix`.
Matrices act on vectors of coefficients, so they are the transposes of the matrices that are
substituted in the variables: the row index of an entry here is its column index there.

* `New.FrobeniusCycle.substitutionOperator_map_eq_conj`: conjugation of the factors by a block
  diagonal matrix.
* `New.FrobeniusCycle.copyWeight`: the weight of a monomial in the entries of all copies.
* `New.FrobeniusCycle.abs_defect_sub_copyWeight_le`: let `a' = a + 1`, `ℓ ≤ N` and
  `N n k (ℓ + 2) ≤ P ^ ℓ`, and take an entry in row `β` of the operator with `r = a'` at the factors
  `New.FrobeniusCycle.conjFrobGenericMatrix h` (the generic factors after a change of frame by `h`).
  If the coefficient of a monomial in it is not divisible by `w ^ c`, the weight of the monomial at
  the copy `i` is within `c* = 3 k c` of the defect of `β` at the letter `i + ℓ`.

A term of an entry of a product of matrices belongs to a path of indices. The weight of a step is a
difference of two scaled index weights (`New.FrobeniusCycle.scaledIndexWeight`) up to `1 / P ^ ℓ`,
so the weights telescope along a path and leave the scaled index weight of its last index, up to
`(ℓ + 2) / P ^ ℓ`. For an even letter this scaled index weight is `1 - 1 / q` times the defect
weight. For an odd letter the cofactor matrix changes its sign, which again gives this multiple of
the defect weight, and multiplies the loss by at most `k`. What remains, the defect divided by `q`,
has size at most `1`, as `2 n ≤ q`. `New.FrobeniusCycle.substitutionOperator_mem` carries this out
for all terms at once. An element has level `t` in a filtration `G` (`New.IsRealFiltration`) if it
lies in `G t`, and the levels of the entries are bounded from the levels of the factors. The main
filtrations used are `New.gaussFiltration (New.adicFiltration w) ω`: divisibility of coefficients by
powers of `w`, shifted by weights `ω` of the variables. They also absorb the error terms, which are
multiples of `p` (`New.FrobeniusCycle.conjFrobGenericMatrix_mem_gaussFiltration`). With `0` in place
of `w` the level bounds the weights of the monomials that occur.

Notions from other files:
* `New.FrobeniusCycle.deepIndicator`: the indicator of the deep variables `(b, s)`: it is `1` if `s`
  is even and `r ≤ b`, or `s` is odd and `b < r`, and `0` otherwise.
* `New.FrobeniusCycle.defectWeight i a a'`: the weight of `(b, s)` is
  `± P ^ ((s - i) mod N) / (q - 1)` for `b = a, a'` (with the sign `+` at `a'` for even and at `a`
  for odd `s`, and `1` added to the positive weight at `s = i`), and `0` for other `b`. The defect
  of a monomial at the letter `i` is the sum of these weights over its variables.
* `New.exponentOf`: a family `β` of exponent vectors, one for each letter, as one exponent vector on
  the variables `(b, s)`.
* `New.levi W (New.twoBlock k r)`: the block diagonal matrices in `GL_k(W)` with blocks of sizes `r`
  and `k - r`.

## Notation

Here `h` is a matrix in `GL_k(W)`, not a form.
-/

@[expose] public section

noncomputable section

namespace New.FrobeniusCycle

open MvPolynomial Matrix Finsupp SetLike IsRealFiltration Fintype List Nat

variable {N k : ℕ} {W O R : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  [CommRing R] (T : FrobeniusCycle N W O)

/-! ### The substitution and the weights -/

/-- The generic matrix of the copy `s - d`, whose entries are the variables `X (s - d, b, c)`, with
its entries raised to the power `P ^ d`. -/
abbrev frobGenericMatrix (s : ZMod N) (d : ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (ZMod N × Fin k × Fin k) O) :=
  of fun b c : Fin k ↦ X (s - d, b, c) ^ T.P ^ d

/-- The matrix `M` if the letter `s` is even, and the transposed adjugate of `M` if `s` is odd. -/
def parityCofactor (s : ZMod N) (M : Matrix (Fin k) (Fin k) R) : Matrix (Fin k) (Fin k) R :=
  if T.isEven s then M else M.adjugateᵀ

/-- The matrix of the letter `s` in `substitutionOperator`. Its row `b` is row `b` of
`T.parityCofactor s` of the product `ψ s (m - 1) * ⋯ * ψ s 0`, where `m = ℓ + 1` if the variable
`(b, s)` is deep (`T.deepIndicator r (b, s) = 1`) and `m = ℓ` if not. -/
def substitutionLetterMatrix (r ℓ : ℕ) (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) R) (s : ZMod N) :
    Matrix (Fin k) (Fin k) R :=
  of fun b c : Fin k ↦
    T.parityCofactor s ((range (ℓ + T.deepIndicator r (b, s))).map (ψ s)).reverse.prod b c

/-- The Kronecker product over the letters `s` of the `n`-th symmetric powers of the matrices
`T.substitutionLetterMatrix r ℓ ψ s`. In use the factors `ψ s d` are the entrywise powers `P ^ d` of
the copies `s - d` (`frobGenericMatrix`), or these after a change of frame
(`conjFrobGenericMatrix`). -/
def substitutionOperator (r ℓ n : ℕ) (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) R) :
    Matrix (Exponents N k n) (Exponents N k n) R :=
  kroneckerPi fun s : ZMod N ↦ symPowMatrix n (T.substitutionLetterMatrix r ℓ ψ s)

/-- Conjugation `M ↦ ι(h) M ι(h)⁻¹` by the image of `h` under `ι = T.embedding s`. -/
def letterConj (h : GL (Fin k) W) (s : ZMod N) :
    Matrix (Fin k) (Fin k) O →* Matrix (Fin k) (Fin k) O where
  toFun M := h.val.map (T.embedding s) * M * h⁻¹.val.map (T.embedding s)
  map_one' := by simp
  map_mul' := by simp [mul_assoc, ← (h.val⁻¹.map _).mul_assoc]

/-- The integer vector `ρ = e_{a'} - e_a`: its entry at `a'` is `1`, at `a` it is `-1`, and the
other entries are `0` (for `a ≠ a'`). For `a' = a + 1` it is minus the simple root
`e_a - e_{a + 1}` of `GL_k`. -/
def _root_.New.rootVector (a a' b : Fin k) : ℤ :=
  (if b = a' then 1 else 0) - if b = a then 1 else 0

/-- The weight of the index `b`: the entry at `b` of `ρ = New.rootVector a a'`, divided by
`P ^ ℓ`. -/
def indexWeight (ℓ : ℕ) (a a' b : Fin k) : ℝ :=
  rootVector a a' b / (T.P ^ ℓ : ℝ)

/-- The weight at the copy `i` of a monomial `ν` in the entries of all the generic matrices. For a
monomial in one matrix let `row` and `col` be the sums of the entries of
`ρ = New.rootVector a a'` over its row indices and over its column indices. The weight is
`P ^ (-ℓ)` times the sum of `row` at the copy `i` and of `P ^ (-u) (row - col)` at the copies
`i - u`, `0 < u < N`. -/
def copyWeight (ℓ : ℕ) (a a' : Fin k) (i : ZMod N) (ν : ZMod N × Fin k × Fin k →₀ ℕ) : ℝ :=
  ((weight (fun v : Fin k × Fin k ↦ rootVector a a' v.1) (ν.curry i) : ℤ) +
    ∑ j ∈ Finset.univ.erase i, (T.P ^ (j - i).val / T.q : ℝ) *
      ((weight (fun v : Fin k × Fin k ↦ rootVector a a' v.1) (ν.curry j) : ℤ) -
        (weight (fun v : Fin k × Fin k ↦ rootVector a a' v.2) (ν.curry j) : ℤ))) / T.P ^ ℓ

/-- The scaled index weight of the index `b` at the exponent `m`: its weight
`New.FrobeniusCycle.indexWeight` times `P ^ m / q`. -/
def scaledIndexWeight (ℓ : ℕ) (a a' : Fin k) (m : ℕ) (b : Fin k) : ℝ :=
  T.indexWeight ℓ a a' b * (T.P ^ m / T.q)

/-- The weight at the copy `i` of the entry `(b, c)` of the generic matrix of the copy `j`: the
weight of the row `b` if `j = i`, and else the difference of the scaled index weights of `b` and `c`
at the exponent `(j - i) mod N`. -/
def entryWeight (ℓ : ℕ) (a a' : Fin k) (i : ZMod N) (v : ZMod N × Fin k × Fin k) : ℝ :=
  if v.1 = i then T.indexWeight ℓ a a' v.2.1
  else T.scaledIndexWeight ℓ a a' (v.1 - i).val v.2.1 - T.scaledIndexWeight ℓ a a' (v.1 - i).val
    v.2.2

section

variable {h : GL (Fin k) W} {r ℓ n : ℕ} {ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) R}

omit [NeZero N] in
/-- Let `T` be a Frobenius cycle, with ring maps `ι = T.embedding s : W → O` for the letters `s`,
and let `h` in `GL_k(W)` be block diagonal with blocks of sizes `r` and `k - r`. Row `b` of
`T.substitutionLetterMatrix r ℓ ψ s` is row `b` of `ψ s (m - 1) * ⋯ * ψ s 0` for even `s`, and of
its transposed adjugate for odd `s`, where `m = ℓ + T.deepIndicator r (b, s)` is `ℓ` on one block
and `ℓ + 1` on the other. Apply a ring map `χ` to all entries. If `S` is this matrix and `S'` the
one formed from the factors `ι(h) (ψ s d) ι(h)⁻¹` (`T.letterConj`), then `S = H⁻¹ S' H`, where
`H = T.letterMatrix s h` is `ι(h)` for even `s` and its inverse transpose for odd `s`. -/
lemma substitutionLetterMatrix_map (χ : R →+* O) (h_levi : h ∈ levi W (twoBlock k r)) (s : ZMod N) :
    (T.substitutionLetterMatrix r ℓ ψ s).map χ =
      T.letterMatrix s h⁻¹ *
        T.substitutionLetterMatrix r ℓ
          (fun (t : ZMod N) (d : ℕ) ↦ T.letterConj h t ((ψ t d).map χ)) s *
        T.letterMatrix s h := by
  -- The length of the product in row `b` depends only on `twoBlock k r b`, so Levi conjugation
  -- intertwines the row-assembled matrices via Tau Ceti's `LeviConjugation`.
  let L (t : ℕ) : List ℕ := (range (ℓ + if T.isEven s ↔ t = 1 then 1 else 0)).reverse
  have hL (b : Fin k) : L (twoBlock k r b) = (range (ℓ + T.deepIndicator r (b, s))).reverse := by
    grind [deepIndicator, twoBlock]
  have h_letter : (T.toTauCeti.letterMatrix s h).map (RingHom.id O) = T.letterMatrix s h := by
    cases hs : T.isEven s <;> simp [toTauCeti, hs, letterMatrix_apply]
  have h_intertwine : T.letterMatrix s h * (T.substitutionLetterMatrix r ℓ ψ s).map χ =
      T.substitutionLetterMatrix r ℓ
        (fun (t : ZMod N) (d : ℕ) ↦ T.letterConj h t ((ψ t d).map χ)) s * T.letterMatrix s h := by
    rw [← h_letter]
    convert T.toTauCeti.letterMatrix_map_mul_of_eq_of_mul_letterMatrix_map (RingHom.id O)
      ((TauCeti.mem_leviSubgroup _).2 h_levi) s L (fun d ↦ (ψ s d).map χ) using 2
    · ext b c
      rw [Matrix.map_apply, substitutionLetterMatrix, of_apply, of_apply, parityCofactor,
        ← List.map_reverse, ← hL b]
      have h_prod : ((L (twoBlock k r b)).map (ψ s)).prod.map χ =
          ((L (twoBlock k r b)).map fun d ↦ (ψ s d).map χ).prod := by
        rw [← RingHom.mapMatrix_apply, map_list_prod, List.map_map]; rfl
      cases hs : T.isEven s
      · simp only [toTauCeti, hs, Bool.false_eq_true, ↓reduceIte, ← h_prod, transpose_apply]
        exact congrFun₂ (χ.map_adjugate _) c b
      · simp only [toTauCeti, hs, ↓reduceIte, ← h_prod, Matrix.map_apply]
    · ext b c
      rw [substitutionLetterMatrix, of_apply, of_apply, parityCofactor, ← List.map_reverse, ← hL b]
      simp only [toTauCeti, RingHom.id_comp, GeneralLinearGroup.val_map_apply]
      rfl
  rw [Matrix.mul_assoc, ← h_intertwine, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one,
    Matrix.one_mul]

/-- Apply a ring map `χ` to all entries, and let `h` be block diagonal with blocks cut at `r`.
Conjugating each factor `ψ s d` by `h` through `T.embedding s` conjugates `T.substitutionOperator`
by `T.letterRep n h`, the matrix of `h` on forms of degree `n` in each letter. -/
lemma substitutionOperator_map_eq_conj (χ : R →+* O) (h_levi : h ∈ levi W (twoBlock k r)) :
    (T.substitutionOperator r ℓ n ψ).map χ =
      T.letterRep n h⁻¹ *
        T.substitutionOperator r ℓ n (fun (s : ZMod N) (d : ℕ) ↦ T.letterConj h s ((ψ s d).map χ)) *
        T.letterRep n h := by
  simp_rw [letterRep_apply, substitutionOperator, ← kroneckerPi_mul, ← map_mul, map_kroneckerPi,
    ← symPowMatrix_map, T.substitutionLetterMatrix_map χ h_levi]

/-- Applying a ring map to the Frobenius cycle does not change the operator, which uses only the
parities of the letters. -/
lemma substitutionOperator_frobeniusCycle_map {O' : Type} [CommRing O'] (χ : O →+* O') :
    (T.map χ).substitutionOperator r ℓ n ψ = T.substitutionOperator r ℓ n ψ :=
  rfl

/-- If all factors `ψ s d` are the identity matrix, then the substitution operator
`T.substitutionOperator r ℓ n ψ` is the identity matrix. -/
lemma substitutionOperator_one :
    T.substitutionOperator r ℓ n (fun (_ : ZMod N) (_ : ℕ) ↦ (1 : Matrix (Fin k) (Fin k) R)) =
      1 := by
  have h_letter (s : ZMod N) :
      T.substitutionLetterMatrix (k := k) (R := R) r ℓ (fun _ _ ↦ 1) s = 1 :=
    Matrix.ext fun b c ↦ by simp [substitutionLetterMatrix, parityCofactor]
  simp [substitutionOperator, h_letter]

end

/-! ### Levels of the entries in a filtration -/

section

variable {h : GL (Fin k) W} {s : ZMod N} {r ℓ n d : ℕ} {a a' : Fin k}
  {ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) R}

section RealFiltration

variable (G : ℝ → AddSubgroup R) [IsRealFiltration G]

/-- Let the entries of row `b` of `M` have level `y b` in the filtration `G`. Rows and columns of
the `n`-th symmetric power of `M` are indexed by exponent vectors of degree `n`, and row `β` has
level `∑ b, β b * y b`. -/
lemma _root_.New.symPowMatrix_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι R} {y : ι → ℝ}
    (hM : ∀ b c : ι, M b c ∈ G (y b)) (β γ : Monomials ι n) :
    symPowMatrix n M β γ ∈ G (weight y β.val) := by
  -- Give the variable `b` the weight `-y b`. The image of each variable has Gauss level `0`, hence
  -- so has the image of each monomial.
  have h_var (c : ι) : ∑ b : ι, M b c • X b ∈ gaussFiltration G (-y) 0 := by
    refine sum_mem fun b _ ↦ ?_
    rw [X, smul_monomial, smul_eq_mul, mul_one]
    exact monomial_mem_gaussFiltration (by simpa [weight_single] using hM b c)
  have h_monomial : linSubst M (monomial γ.val 1) ∈ gaussFiltration G (-y) 0 := by
    simpa [linSubst, aeval_monomial, Finsupp.prod] using
      prod_pow_mem_graded (gaussFiltration G (-y)) 0 _ γ.val fun c _ ↦ h_var c
  change (linSubst M (monomial γ.val 1)).coeff β.val ∈ G (weight y β.val)
  simpa [weight_eq_sum] using h_monomial β.val

omit [NeZero N] in
/-- Let the entries of row `b` of the `k × k` matrix `M` have level `x b - v` in the filtration `G`
(that is, lie in `G (x b - v)`), where `v ≥ 0` and the `x b` add up to `0`. The matrix
`T.parityCofactor s M` is `M` for an even letter `s` and the transposed adjugate of `M` for an odd
one. Its row `b` has level `± x b - k v`, with the sign `+` for even and `-` for odd `s`. -/
lemma parityCofactor_mem {M : Matrix (Fin k) (Fin k) R} {x : Fin k → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hx_sum : ∑ b : Fin k, x b = 0) (hM : ∀ b c : Fin k, M b c ∈ G (x b - v)) (b c : Fin k) :
    T.parityCofactor s M b c ∈ G ((if T.isEven s then 1 else -1) * x b - k * v) := by
  unfold parityCofactor
  split_ifs
  · have hk : (1 : ℝ) ≤ k := by exact_mod_cast b.pos
    exact antitone (by nlinarith) (hM b c)
  · have hM' : M ∈ entryFiltration G x 0 (-v) := mem_entryFiltration_iff.2 fun i j ↦ by
      rw [Pi.zero_apply, sub_zero, neg_add_eq_sub]; exact hM i j
    have hadj := mem_entryFiltration_iff.1
      (transpose_mem_entryFiltration_iff.2 (adjugate_mem_entryFiltration hM')) b c
    simp only [Pi.neg_apply, Pi.zero_apply, hx_sum, Finset.sum_const_zero, sub_zero, add_zero,
      Fintype.card_fin, nsmul_eq_mul] at hadj
    exact antitone
      (by nlinarith [show ((k - 1 : ℕ) : ℝ) ≤ k by exact_mod_cast Nat.sub_le k 1]) hadj

/-- Let `T` be a Frobenius cycle, whose letters `s : ZMod N` are even or odd (`T.isEven`). The
variable `(b, s)` is deep (`T.deepIndicator r (b, s) = 1`, else `0`) if `r ≤ b` for even and `b < r`
for odd `s`. The matrix `T.substitutionOperator r ℓ n ψ` is the Kronecker product over `s` of the
`n`-th symmetric powers of the matrices whose row `b` is that of `ψ s (m - 1) * ⋯ * ψ s 0` (of its
transposed adjugate for odd `s`), with `m = ℓ + 1` or `ℓ` as `(b, s)` is deep or not. Its rows are
indexed by families `β` of exponent vectors `β s` of degree `n`, and `exponentOf β` sends `(b, s)`
to `β s b`. Let `G` be a filtration of `R` (an element of `G t` has level `t`), `u ≥ 0`, and
`α s d` real vectors of sum zero (potentials) with `|α s 0 b| ≤ u`. Let entry `(b, c)` of `ψ s d`
have level `α s (d + 1) b - α s d c - u` for `d ≤ ℓ`, and let `x (b, s) = ± α s m b`, with `+` for
even `s`. Then row `β` has level `∑ b s, β s b * x (b, s) - N n k (ℓ + 2) u`. -/
lemma substitutionOperator_mem (α : ZMod N → ℕ → Fin k → ℝ) (x : Fin k × ZMod N → ℝ) (u : ℝ)
    {β γ : Exponents N k n}
    (hα_zero : ∀ (s : ZMod N) (b : Fin k), |α s 0 b| ≤ u)
    (hα_sum : ∀ (s : ZMod N) (d : ℕ), ∑ b : Fin k, α s d b = 0)
    (hx : ∀ (b : Fin k) (s : ZMod N),
      x (b, s) = (if T.isEven s then 1 else -1) * α s (ℓ + T.deepIndicator r (b, s)) b)
    (hψ : ∀ s : ZMod N, ∀ d ≤ ℓ, ∀ b c : Fin k, ψ s d b c ∈ G (α s (d + 1) b - α s d c - u))
    (hu : 0 ≤ u) :
    T.substitutionOperator r ℓ n ψ β γ ∈
      G (weight x (exponentOf β) - N * n * k * (ℓ + 2) * u) := by
  let K : ℝ := k * ((ℓ + 2) * u)
  -- The potentials telescope along the product of `m ≤ ℓ + 1` factors.
  have h_prod (s : ZMod N) (m : ℕ) (hm : m ≤ ℓ + 1) (b c : Fin k) :
      ((range m).map (ψ s)).reverse.prod b c ∈ G (α s m b - (ℓ + 2) * u) := by
    have h_list : ((range m).map (ψ s)).reverse = List.ofFn fun j : Fin m ↦ ψ s (m - 1 - j) :=
      List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp [Nat.sub_sub, add_comm]
    have h_ofFn := list_prod_ofFn_mem_entryFiltration (F := G)
      (fun j : Fin (m + 1) ↦ α s (m - j)) (fun _ : Fin m ↦ -u)
      (fun j : Fin m ↦ ψ s (m - 1 - j)) fun j ↦ mem_entryFiltration_iff.2 fun i l ↦ by
        rw [Fin.val_castSucc, Fin.val_succ, show m - j.val = m - 1 - j.val + 1 by omega,
          show m - (j.val + 1) = m - 1 - j.val by omega, neg_add_eq_sub, sub_right_comm]
        exact hψ s _ (by omega) i l
    rw [h_list]
    refine antitone ?_ (mem_entryFiltration_iff.1 h_ofFn b c)
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_last, Nat.sub_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [le_of_abs_le (hα_zero s c), show (m : ℝ) ≤ ℓ + 1 by exact_mod_cast hm]
  have h_row (s : ZMod N) (b c : Fin k) :
    T.substitutionLetterMatrix r ℓ ψ s b c ∈ G (x (b, s) - K) := by
    rw [hx, substitutionLetterMatrix, of_apply]
    exact T.parityCofactor_mem G (by positivity) (hα_sum s _)
      (h_prod s _ (by grind [deepIndicator])) b c
  -- Pass to the symmetric powers, whose rows have degree `n`, and multiply over the letters.
  have h_letter (s : ZMod N) : weight (fun b : Fin k ↦ x (b, s) - K) (β s).val =
      weight (fun b : Fin k ↦ x (b, s)) (β s).val - n * K := by
    simp [weight_eq_sum, mul_sub, ← Finset.sum_mul, ← cast_sum, ← degree_eq_sum,
      Monomials.degree_eq]
  have h_split : weight x (exponentOf β) =
      ∑ s : ZMod N, weight (fun b : Fin k ↦ x (b, s)) (β s).val := by
    simp [exponentOf, weight_eq_sum, sum_prod_type_right]
  have h_level : weight x (exponentOf β) - N * n * k * (ℓ + 2) * u =
      ∑ s : ZMod N, weight (fun b : Fin k ↦ x (b, s) - K) (β s).val := by
    simp [h_letter, h_split, Finset.sum_sub_distrib, K]
    ring
  rw [h_level, substitutionOperator, kroneckerPi_apply]
  exact prod_mem_graded G _ _ fun s _ ↦ symPowMatrix_mem G (h_row s) (β s) (γ s)

end RealFiltration

/-! ### Weights of indices and the Gauss filtration -/

omit [NeZero N] in
lemma abs_indexWeight_le (b : Fin k) : |T.indexWeight ℓ a a' b| ≤ 1 / T.P ^ ℓ := by
  rw [indexWeight, abs_div, abs_pow, abs_cast]
  gcongr
  unfold rootVector
  split_ifs <;> simp

/-- Let `T` be a Frobenius cycle: its letters `s : ZMod N` are alternately even and odd
(`T.isEven`), `P = T.P` is its prime power and `q = T.q = P ^ N`. Let `a' = a + 1`. The defect
weight `T.defectWeight j a a' (b, s)` at a letter `j` is `± P ^ ((s - j) mod N) / (q - 1)` for
`b = a, a'` (positive at `a'` for even and at `a` for odd `s`, with `1` added to the positive weight
if `s = j`) and `0` for other `b`. For `j = i + ℓ`, this weight times `1 - 1 / q` is
`± ρ b / P ^ ℓ * P ^ (d + m) / q`, with `+` for even and `-` for odd `s`. Here `ρ b` is `1` at `a'`,
`-1` at `a` and else `0`, `ρ b / P ^ ℓ` is the index weight of `b`, `m = (s - d - i) mod N`, and
`d = ℓ + 1` or `ℓ` as `(b, s)` is deep for the cut at `a'` or not. -/
lemma mul_defectWeight_eq_indexWeight_mul (ha : (a : ℕ) + 1 = (a' : ℕ)) (i : ZMod N) (b : Fin k) :
    (1 - 1 / T.q) * T.defectWeight (i + ℓ) a a' (b, s) =
      (if T.isEven s then 1 else -1) * T.indexWeight ℓ a a' b *
        (T.P ^ (ℓ + T.deepIndicator a' (b, s) +
          (s - (ℓ + T.deepIndicator a' (b, s) : ℕ) - i).val) / T.q) := by
  have hlt : a < a' := Fin.lt_def.2 (by lia)
  -- The factor `P ^ ℓ` cancels against the denominator of the index weight, and
  -- `1 - 1 / q = (q - 1) / q`, so it is enough to compare the numerators.
  have h_cancel (e : ℕ) :
      T.indexWeight ℓ a a' b * (T.P ^ (ℓ + e + (s - (ℓ + e : ℕ) - i).val) / T.q) =
        rootVector a a' b * T.P ^ (e + (s - e - (i + ℓ)).val) / T.q := by
    have hP : (T.P : ℝ) ≠ 0 := (zero_lt_one.trans T.one_lt_P).ne'
    rw [show s - (ℓ + e : ℕ) - i = s - e - (i + ℓ) by grind, indexWeight, add_assoc, pow_add]
    field_simp
  suffices h_num :
      (if (b, s) = T.rootVar a a' s then (T.P : ℝ) ^ (1 + (s - 1 - (i + ℓ)).val) else 0) -
          (if (b, s) = T.rootVar a' a s then (T.P : ℝ) ^ (s - (i + ℓ)).val else 0) =
        (if T.isEven s then 1 else -1) * (rootVector a a' b * T.P ^ (T.deepIndicator a' (b, s) +
          (s - T.deepIndicator a' (b, s) - (i + ℓ)).val)) by
    have hq : (T.q : ℝ) - 1 ≠ 0 := (sub_pos.2 T.one_lt_q).ne'
    rw [mul_assoc, h_cancel, ← mul_div_assoc, ← h_num, defectWeight]
    have hq_ne : (T.q : ℝ) ≠ 0 := (zero_lt_one.trans T.one_lt_q).ne'
    field_simp
  -- Both sides vanish outside the rows `a`, `a'`. One of the variables `(a, s)`, `(a', s)` is deep
  -- and the other is not, which gives the two exponents in `defectWeight`.
  obtain rfl | rfl | ⟨hb, hb'⟩ : b = a ∨ b = a' ∨ (b ≠ a ∧ b ≠ a') := by tauto
  all_goals by_cases h_even : T.isEven s <;>
    simp [rootVar, rootVector, deepIndicator, hlt.ne, hlt.ne', hlt.not_ge, *]

/-- A polynomial has level `t` in the Gauss filtration over the `w`-adic filtration if and only if
its coefficient at each monomial `μ` is divisible by `w ^ ⌈t - weight ω μ⌉₊`. -/
lemma _root_.New.mem_gaussFiltration_adicFiltration_iff {σ : Type*} {w : O} {ω : σ → ℝ} {t : ℝ}
    {f : MvPolynomial σ O} :
    f ∈ gaussFiltration (adicFiltration w) ω t ↔
      ∀ μ : σ →₀ ℕ, w ^ ⌈t - weight ω μ⌉₊ ∣ f.coeff μ :=
  Iff.rfl

/-- If `f` lies at level `t` of the Gauss filtration with variable weights `ω` over
`adicFiltration 0`, then every monomial `μ` with `f.coeff μ ≠ 0` has `t ≤ weight ω μ`. -/
lemma _root_.New.le_weight_of_mem_gaussFiltration_zero {σ : Type*} {ω : σ → ℝ} {t : ℝ}
    {f : MvPolynomial σ O} (hf : f ∈ gaussFiltration (adicFiltration (0 : O)) ω t) {μ : σ →₀ ℕ}
    (hμ : f.coeff μ ≠ 0) : t ≤ weight ω μ := by
  by_contra! h_lt
  exact hμ (by simpa [zero_pow (ceil_pos.2 (sub_pos.2 h_lt)).ne'] using hf μ)

/-- The variable `X v` has level `ω v` in the Gauss filtration with variable weights `ω` over the
`w`-adic filtration. -/
lemma X_mem_gaussFiltration {σ : Type*} {w : O} {ω : σ → ℝ} {v : σ} :
    (X v : MvPolynomial σ O) ∈ gaussFiltration (adicFiltration w) ω (ω v) :=
  monomial_mem_gaussFiltration (by simp [weight_single])

/-! ### Change of frame -/

section

omit [NeZero N]

/-- The matrix `T.frobGenericMatrix s d` with a change of frame by `h`: the generic matrix of the
copy `s - d` is conjugated by `h⁻¹` through `T.embedding (s - d)`, its entries are raised to the
power `P ^ d`, and the result is conjugated by `h` through `T.embedding s`. -/
def conjFrobGenericMatrix (h : GL (Fin k) W) (s : ZMod N) (d : ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (ZMod N × Fin k × Fin k) O) :=
  (T.map C).letterConj h s
    (((T.map C).letterConj h⁻¹ (s - d) (of fun b c : Fin k ↦ X (s - d, b, c))).map (· ^ T.P ^ d))

lemma conjFrobGenericMatrix_one :
    T.conjFrobGenericMatrix (1 : GL (Fin k) W) = T.frobGenericMatrix := by
  ext s d b c : 4
  simp [conjFrobGenericMatrix, letterConj]

private lemma mem_gaussFiltration_adicFiltration_toTauCeti {σ : Type*} {w : O} {ω : σ → ℝ}
    {t : ℝ} {f : MvPolynomial σ O} :
    f ∈ gaussFiltration (adicFiltration w) ω t ↔
      f ∈ TauCeti.gaussFiltration (TauCeti.adicFiltration w) ω t :=
  (mem_gaussFiltration_iff.trans
    (forall_congr' fun _ ↦ mem_adicFiltration_iff.trans TauCeti.mem_adicFiltration_iff.symm)).trans
    TauCeti.mem_gaussFiltration_iff.symm

/-- Let all variable weights `ω v` have size at most `1 / T.P ^ d`. Then the entry `(b, c)` of
`T.conjFrobGenericMatrix h s d` has the level `t = T.P ^ d • ω (s - d, b, c)` of the same entry
`X (s - d, b, c) ^ T.P ^ d` without the conjugations: its coefficient at a monomial `μ` is divisible
by `T.sqrtPrime ^ ⌈t - weight ω μ⌉₊`. -/
lemma conjFrobGenericMatrix_mem_gaussFiltration {ω : ZMod N × Fin k × Fin k → ℝ}
    (hω : ∀ v : ZMod N × Fin k × Fin k, |ω v| ≤ 1 / T.P ^ d) (b c : Fin k) :
    T.conjFrobGenericMatrix h s d b c ∈
      gaussFiltration (adicFiltration T.sqrtPrime) ω (T.P ^ d • ω (s - d, b, c)) := by
  -- Delegate to Tau Ceti's `conjFrobFactor_mem_gaussFiltration` with lower bound `-1 / P ^ d`.
  have h_eq : T.conjFrobGenericMatrix h s d =
      T.toTauCeti.conjFrobFactor s d h (of fun i j : Fin k ↦ X (s - d, i, j)) := by
    simp only [conjFrobGenericMatrix, letterConj, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv,
      TauCeti.FrobeniusCycle.conjFrobFactor_def, toTauCeti, TauCeti.FrobeniusCycle.P_def,
      FrobeniusCycle.map]
    rfl
  have h_gap : ((T.toTauCeti.P ^ d : ℕ) : ℝ) * (ω (s - d, b, c) - -(1 / T.P ^ d)) ≤ 2 := by
    rw [TauCeti.FrobeniusCycle.P_def, toTauCeti, Nat.cast_pow]
    have hP : (0 : ℝ) < (T.P : ℝ) ^ d := pow_pos (zero_lt_one.trans T.one_lt_P) d
    nlinarith [le_of_abs_le (hω (s - d, b, c)), mul_one_div_cancel hP.ne']
  have h_tau := T.toTauCeti.conjFrobFactor_mem_gaussFiltration s d h
    (fun i j : Fin k ↦ (s - d, i, j)) b c (fun i j ↦ neg_le_of_abs_le (hω _)) h_gap
  rw [h_eq, nsmul_eq_mul, mem_gaussFiltration_adicFiltration_toTauCeti]
  rwa [TauCeti.FrobeniusCycle.P_def] at h_tau

end

/-- Let `ν` be a monomial in the variables `(j, b, c)`, the entries of `N` generic `k × k` matrices,
let `P = T.P`, `q = P ^ N` and `ρ = rootVector a a' = e_{a'} - e_a`. The weight
`T.entryWeight ℓ a a' i (j, b, c)` is `ρ b / P ^ ℓ` if `j = i` and else
`P ^ ((j - i) mod N) / q * (ρ b - ρ c) / P ^ ℓ`. Its sum over the variables of `ν` equals
`T.copyWeight ℓ a a' i ν`, which is defined copy by copy from the sums of `ρ` over the row indices
and over the column indices. -/
lemma weight_entryWeight (i : ZMod N) (ν : ZMod N × Fin k × Fin k →₀ ℕ) :
    weight (T.entryWeight ℓ a a' i) ν = T.copyWeight ℓ a a' i ν := by
  rw [weight_eq_sum, sum_prod_type (α₁ := ZMod N), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    copyWeight, add_div, Finset.sum_div]
  congr 1
  · simp [entryWeight, indexWeight, weight_eq_sum, Finsupp.curry_apply, Finset.sum_div,
      mul_div_assoc]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [entryWeight, scaledIndexWeight, ite_eq_right (Finset.ne_of_mem_erase hj),
      indexWeight, weight_eq_sum, Finsupp.curry_apply, Int.cast_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_div, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- The scaled index weight of an index at an exponent `m ≤ N` has size at most `1 / P ^ ℓ`. -/
lemma abs_scaledIndexWeight_le {m : ℕ} (hm : m ≤ N) (b : Fin k) :
    |T.scaledIndexWeight ℓ a a' m b| ≤ 1 / T.P ^ ℓ := by
  rw [scaledIndexWeight, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (T.abs_indexWeight_le b)
  rw [abs_of_nonneg (by positivity), div_le_one (zero_lt_one.trans T.one_lt_q), cast_pow T.P N]
  exact pow_le_pow_right₀ T.one_lt_P.le hm

/-- For every copy `i` and every entry `v` (a copy together with a row and a column index), the
weight `T.entryWeight ℓ a a' i v` has absolute value at most `2 / T.P ^ ℓ`. -/
lemma abs_entryWeight_le (i : ZMod N) (v : ZMod N × Fin k × Fin k) :
    |T.entryWeight ℓ a a' i v| ≤ 2 / T.P ^ ℓ := by
  rw [entryWeight, show (2 / T.P ^ ℓ : ℝ) = 1 / T.P ^ ℓ + 1 / T.P ^ ℓ by ring]
  split_ifs
  · exact (T.abs_indexWeight_le _).trans (le_add_of_nonneg_left (by positivity))
  · have hm : (v.1 - i).val ≤ N := (v.1 - i).val_lt.le
    grw [abs_sub, T.abs_scaledIndexWeight_le hm, T.abs_scaledIndexWeight_le hm]

/-- Let `P = T.P`. The entry `(b, c)` of
`T.frobGenericMatrix s d` is the variable `(s - d, b, c)` to the power `P ^ d`, so its weight at the
copy `i` is `P ^ d` times `T.entryWeight`. For `d ≤ N` this weight differs by at most `1 / P ^ ℓ`
from the scaled index weight of `b` at the exponent `d + 1 + (s - (d + 1) - i) mod N` less that of
`c` at the exponent `d + (s - d - i) mod N`. -/
lemma abs_scaledIndexWeight_sub_scaledIndexWeight_sub_entryWeight_le (hd : d ≤ N) (i : ZMod N)
    (b c : Fin k) :
    |T.scaledIndexWeight ℓ a a' (d + 1 + (s - (d + 1 : ℕ) - i).val) b -
        T.scaledIndexWeight ℓ a a' (d + (s - d - i).val) c -
      T.P ^ d * T.entryWeight ℓ a a' i (s - d, b, c)| ≤ 1 / T.P ^ ℓ := by
  have h_shift (m : ℕ) (b : Fin k) :
      T.scaledIndexWeight ℓ a a' (d + m) b = T.P ^ d * T.scaledIndexWeight ℓ a a' m b := by
    unfold scaledIndexWeight
    ring
  have h_succ : d + 1 + (s - (d + 1 : ℕ) - i).val =
      d + if s - d = i then N else (s - d - i).val := by
    rw [add_assoc, cast_succ, ← sub_sub, one_add_val_sub_one_sub]
  rw [h_succ, entryWeight]
  split_ifs with h_copy
  · -- Only the scaled index weight of `c` is left.
    have h_full : T.scaledIndexWeight ℓ a a' N b = T.indexWeight ℓ a a' b := by
      rw [scaledIndexWeight, ← cast_pow T.P N, div_self (zero_lt_one.trans T.one_lt_q).ne', mul_one]
    simpa [h_copy, h_shift, h_full] using T.abs_scaledIndexWeight_le hd c
  · -- The difference of the scaled index weights is exactly the weight of the entry.
    simp [h_shift, mul_sub]

end

variable {r ℓ n : ℕ} {a a' : Fin k}

/-- Let `T` be a Frobenius cycle, with letters `s : ZMod N`, prime power `P = T.P`, `q = P ^ N` and
`w = T.sqrtPrime`, `w ^ 2 = p`. Let `a' = a + 1`, `ℓ ≤ N`, `|ε| ≤ 1 / 2` and `ρ = e_{a'} - e_a`.
Take a generic matrix `X_j` for each `j : ZMod N`, and give its entry `(b, c)` the weight `ε` times
`T.entryWeight ℓ a a' i (j, b, c)`, which is `ρ b / P ^ ℓ` if `j = i` and else
`P ^ ((j - i) mod N) / q * (ρ b - ρ c) / P ^ ℓ`. The matrix `T.substitutionOperator` is the
Kronecker product over `s` of `n`-th symmetric powers of products (transposed adjugates of products
for odd `s`) of the entrywise powers `P ^ d`, `d ≤ ℓ` in deep rows and `d < ℓ` in the others, of the
`X_{s - d}`, taken between conjugations by `h⁻¹` and `h`; its rows `β` are monomials of degree `n`
in the variables `(b, s)` of each letter `s`. The defect of `β` at `i + ℓ` is the sum over its
variables of `T.defectWeight`, which is `± P ^ ((s - i - ℓ) mod N) / (q - 1)` for `b = a, a'` (`+`
at `a'` for even and at `a` for odd `s`, plus `1` there if `s = i + ℓ`) and else `0`. Then the
entries of row `β` have level `t = ε (1 - 1 / q) defect - N n k (ℓ + 2) / (2 P ^ ℓ)`: the
coefficient of a monomial `ν` is divisible by `w ^ ⌈t - weight of ν⌉₊`. -/
lemma substitutionOperator_conj_mem_gaussFiltration (ha : (a : ℕ) + 1 = (a' : ℕ)) (i : ZMod N)
    (hℓ_le : ℓ ≤ N) (h : GL (Fin k) W) {ε : ℝ} (hε : |ε| ≤ 2⁻¹) (β γ : Exponents N k n) :
    T.substitutionOperator a' ℓ n (T.conjFrobGenericMatrix h) β γ ∈
      gaussFiltration (adicFiltration T.sqrtPrime) (ε • T.entryWeight ℓ a a' i)
        (weight ((ε * (1 - 1 / T.q)) • T.defectWeight (i + ℓ) a a') (exponentOf β) -
          N * n * k * (ℓ + 2) / (2 * T.P ^ ℓ)) := by
  set ω : ZMod N × Fin k × Fin k → ℝ := ε • T.entryWeight ℓ a a' i
  set u : ℝ := 2⁻¹ * (1 / T.P ^ ℓ)
  have h_scale {y z : ℝ} (hy : |y| ≤ z) : |ε * y| ≤ 2⁻¹ * z :=
    (abs_mul ε y).trans_le (mul_le_mul hε hy (abs_nonneg y) (by norm_num))
  have h_small {d : ℕ} (hd : d ≤ ℓ) (v : ZMod N × Fin k × Fin k) : |ω v| ≤ 1 / T.P ^ d :=
    calc |ω v| ≤ 2⁻¹ * (2 / T.P ^ ℓ) := h_scale (T.abs_entryWeight_le i v)
      _ = 1 / T.P ^ ℓ := by ring
      _ ≤ 1 / T.P ^ d := one_div_pow_le_one_div_pow_of_le T.one_lt_P.le hd
  -- The potential of the factor `d` at the letter `s` has the exponent `d + m`, where
  -- `s - d = i + m` and `m < N`.
  let α (s : ZMod N) (d : ℕ) (b : Fin k) : ℝ :=
    ε * T.scaledIndexWeight ℓ a a' (d + (s - d - i).val) b
  have hα_zero (s : ZMod N) (b : Fin k) : |α s 0 b| ≤ u :=
    h_scale (T.abs_scaledIndexWeight_le (by simpa using (ZMod.val_lt _).le) b)
  have hα_sum (s : ZMod N) (d : ℕ) : ∑ b : Fin k, α s d b = 0 := by
    simp [α, scaledIndexWeight, indexWeight, rootVector, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.sum_div]
  have h_last (b : Fin k) (s : ZMod N) :
      ((ε * (1 - 1 / T.q)) • T.defectWeight (i + ℓ) a a') (b, s) =
        (if T.isEven s then 1 else -1) * α s (ℓ + T.deepIndicator a' (b, s)) b := by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, T.mul_defectWeight_eq_indexWeight_mul ha i]
    simp only [α, scaledIndexWeight]
    ring
  have h_step (s : ZMod N) (d : ℕ) (hd : d ≤ ℓ) (b c : Fin k) :
      α s (d + 1) b - α s d c - u ≤ T.P ^ d • ω (s - d, b, c) := by
    have h_close : |α s (d + 1) b - α s d c - T.P ^ d • ω (s - d, b, c)| ≤ u := by
      simpa only [α, ω, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, cast_pow T.P d, mul_sub,
        mul_left_comm ε] using
        h_scale (T.abs_scaledIndexWeight_sub_scaledIndexWeight_sub_entryWeight_le
          (hd.trans hℓ_le) i b c)
    linarith [le_of_abs_le h_close]
  have h_factor (s : ZMod N) (d : ℕ) (hd : d ≤ ℓ) (b c : Fin k) :
      T.conjFrobGenericMatrix h s d b c ∈
        gaussFiltration (adicFiltration T.sqrtPrime) ω (α s (d + 1) b - α s d c - u) :=
    antitone (h_step s d hd b c) (T.conjFrobGenericMatrix_mem_gaussFiltration (h_small hd) b c)
  rw [show (N * n * k * (ℓ + 2) / (2 * T.P ^ ℓ) : ℝ) = N * n * k * (ℓ + 2) * u by ring]
  exact T.substitutionOperator_mem _ α _ u hα_zero hα_sum h_last h_factor (by positivity)

/-- If `2 n ≤ T.q`, the defect `Δ` at the letter `i` along the root `(a, a')` of a monomial `β` of
degree `n` in each letter (the sum of `T.defectWeight i a a'` over `exponentOf β`) satisfies
`|Δ - (1 - 1 / T.q) Δ| ≤ 1`. -/
lemma abs_defect_sub_mul_le_one (i : ZMod N) (β : Exponents N k n) (hn : 2 * n ≤ T.q) :
    |weight (T.defectWeight i a a') (exponentOf β) -
      (1 - 1 / T.q) * weight (T.defectWeight i a a') (exponentOf β)| ≤ 1 := by
  set Δ : ℝ := weight (T.defectWeight i a a') (exponentOf β)
  have hq : (0 : ℝ) < T.q := zero_lt_one.trans T.one_lt_q
  have h_size : |Δ| ≤ 2 * n := T.abs_weight_defectWeight_le fun s ↦ by
    simpa [exponentOf, degree_eq_sum, ← cast_sum] using (β s).degree_eq.le
  rw [show Δ - (1 - 1 / T.q) * Δ = Δ / T.q by ring, abs_div, abs_of_pos hq, div_le_one hq]
  exact h_size.trans (by exact_mod_cast hn)

/-- Weight and defect. Let `T` be a Frobenius cycle, with letters `s : ZMod N` (even or odd), ring
maps `W → O`, prime `p`, the power `P = T.P` of `p`, `q = P ^ N` and `w = T.sqrtPrime` in `O` with
`w ^ 2 = p`. Let `a' = a + 1`, `N n k (ℓ + 2) ≤ P ^ ℓ`, `ℓ ≤ N` and `h` in `GL_k(W)`. Take a generic
matrix `X_j` for each `j : ZMod N` (a copy). The matrix `T.substitutionOperator a' ℓ n` is the
Kronecker product over `s` of `n`-th symmetric powers of products (transposed adjugates of products
for odd `s`) of the entrywise powers `P ^ d` of the `X_{s - d}`, taken between conjugations by `h⁻¹`
and `h` (`T.conjFrobGenericMatrix h`); here `d ≤ ℓ` in the rows `b ≥ a'` for even and `b < a'` for
odd `s`, and `d < ℓ` in the others. Its rows `β` are monomials of degree `n` in the variables
`(b, s)` of each letter `s`.

* The defect of `β` at `i + ℓ` is the sum over its variables of `T.defectWeight`, which is
  `± P ^ ((s - i - ℓ) mod N) / (q - 1)` for `b = a, a'` (`+` at `a'` for even and at `a` for odd
  `s`, plus `1` there if `s = i + ℓ`) and else `0`.
* The weight `T.copyWeight` at the copy `i` of a monomial `ν` in the entries of the `X_j` is the sum
  over its variables `(j, b, c)` of `ρ b / P ^ ℓ` if `j = i` and else of
  `P ^ ((j - i) mod N) / q * (ρ b - ρ c) / P ^ ℓ`, where `ρ = e_{a'} - e_a`.

If the coefficient of `ν` in the entry `(β, γ)` is not divisible by `w ^ c`, then the weight of `ν`
is within `defectThreshold k c = 3 k c` of the defect of `β`. -/
lemma abs_defect_sub_copyWeight_le (ha : (a : ℕ) + 1 = (a' : ℕ)) (i : ZMod N)
    (hn_le : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ) (hℓ_le : ℓ ≤ N) (h : GL (Fin k) W) {c : ℕ}
    {β γ : Exponents N k n} {ν : ZMod N × Fin k × Fin k →₀ ℕ}
    (h_coeff : ¬T.sqrtPrime ^ c ∣
      (T.substitutionOperator a' ℓ n (T.conjFrobGenericMatrix h) β γ).coeff ν) :
    |weight (T.defectWeight (i + ℓ) a a') (exponentOf β) - T.copyWeight ℓ a a' i ν| ≤
      defectThreshold k c := by
  -- Apply `TauCeti.abs_weight_sub_le_of_not_dvd_coeff` with opposite weights `± 2⁻¹ • ω` to
  -- bound `|E - D| ≤ 2 c - 1`; together with `|Δ - E| ≤ 1`, this gives `|Δ - D| ≤ 2 c ≤ 3 k c`.
  set Δ : ℝ := weight (T.defectWeight (i + ℓ) a a') (exponentOf β)
  let E : ℝ := (1 - 1 / T.q) * Δ
  set D : ℝ := T.copyWeight ℓ a a' i ν
  let L : ℝ := N * n * k * (ℓ + 2) / (2 * T.P ^ ℓ)
  have h_gauss (ε : ℝ) (hε : |ε| ≤ 2⁻¹) :=
    mem_gaussFiltration_adicFiltration_toTauCeti.1
      (T.substitutionOperator_conj_mem_gaussFiltration ha i hℓ_le h hε β γ)
  have h_pos := h_gauss 2⁻¹ (by norm_num)
  have h_neg := h_gauss (-2⁻¹) (by norm_num)
  rw [weight_smul_left, smul_eq_mul, mul_assoc] at h_pos h_neg
  rw [neg_smul, neg_mul] at h_neg
  have h_two := TauCeti.abs_weight_sub_le_of_not_dvd_coeff h_pos h_neg h_coeff
  rw [weight_smul_left, smul_eq_mul, T.weight_entryWeight, ← mul_sub] at h_two
  obtain ⟨h_lower, h_upper⟩ := abs_le.1 h_two
  have h_loss : L ≤ 2⁻¹ := by
    have h_cast : (N * n * k * (ℓ + 2) : ℝ) ≤ T.P ^ ℓ := by exact_mod_cast hn_le
    rw [div_le_iff₀ (mul_pos two_pos (pow_pos (zero_lt_one.trans T.one_lt_P) ℓ))]
    linarith
  have hn_le_q : 2 * n ≤ T.q :=
    calc 2 * n = 1 * n * 1 * 2 := by ring
      _ ≤ N * n * k * (ℓ + 2) := by
        gcongr
        exacts [NeZero.pos N, a.pos, Nat.le_add_left 2 ℓ]
      _ ≤ T.q := hn_le.trans (Nat.pow_le_pow_right (pow_pos T.prime.pos T.frobExp) hℓ_le)
  obtain ⟨h_rest_lower, h_rest_upper⟩ : -1 ≤ Δ - E ∧ Δ - E ≤ 1 :=
    abs_le.1 (T.abs_defect_sub_mul_le_one (i + ℓ) β hn_le_q)
  have h_threshold : (2 * c : ℝ) ≤ defectThreshold k c := by
    exact_mod_cast (by nlinarith [show 2 ≤ k by lia] : 2 * c ≤ 3 * k * c)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Degrees -/

/-- Let `T` be a Frobenius cycle with letters `s : ZMod N` and prime power `P = T.P`. Take a generic
matrix with entries `X (j, b, c)` for each `j : ZMod N` (a copy); `T.frobGenericMatrix s d` is the
entrywise power `P ^ d` of the copy `s - d`. The matrix `T.substitutionOperator r ℓ n` is the
Kronecker product over `s` of `n`-th symmetric powers of products (transposed adjugates of products
for odd `s`) of these for `d < ℓ + 1` or `d < ℓ`, as the side of `r` on which the row lies and the
parity of `s` decide. Its rows and columns `β`, `γ` are families of exponent vectors of degree `n`,
one for each letter. A monomial `ν` that occurs in an entry has degree at most
`N n k (ℓ + 2) P ^ ℓ` in the variables of each copy `j`. -/
lemma degree_le_of_coeff_substitutionOperator {β γ : Exponents N k n}
    {ν : ZMod N × Fin k × Fin k →₀ ℕ}
    (hν : (T.substitutionOperator r ℓ n T.frobGenericMatrix β γ).coeff ν ≠ 0) (j : ZMod N) :
    degree (ν.curry j) ≤ N * n * k * (ℓ + 2) * T.P ^ ℓ := by
  -- Give the variables of the copy `j` weight `-1`. Level `-t` of the Gauss filtration over
  -- `adicFiltration 0` consists of the polynomials of degree at most `t` in the copy `j`.
  let ω (v : ZMod N × Fin k × Fin k) : ℝ := if v.1 = j then -1 else 0
  have h_mem := T.substitutionOperator_mem (gaussFiltration (adicFiltration (0 : O)) ω)
    (α := 0) (x := 0) (u := T.P ^ ℓ) (β := β) (γ := γ) (r := r) (ℓ := ℓ) (n := n)
    (ψ := T.frobGenericMatrix) (hα_zero := by simp) (hα_sum := by simp) (hx := by simp)
    (hu := by positivity) (hψ := fun s d hd b c => by
      refine antitone (le_trans ?_ (nsmul_le_nsmul_right (a := (-1 : ℝ)) (by aesop) _))
        (pow_mem_graded _ X_mem_gaussFiltration)
      simpa using pow_le_pow_right₀ T.one_lt_P.le hd)
  rify
  simpa [ω, degree_eq_sum, sum_prod_type_right, weight_eq_sum] using
    le_weight_of_mem_gaussFiltration_zero h_mem hν

end New.FrobeniusCycle

end
