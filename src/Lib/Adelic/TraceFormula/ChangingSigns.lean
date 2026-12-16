module

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Hermitian.Similitude
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ChangeOfSigns
public import Lib.Shimura.HeckeTower.HeckeData
import Lib.General.LinearAlgebra.Eigenvalues
import Lib.General.LinearAlgebra.MatrixPolynomials

/-!
# Types of frames with a similitude, and the permutation of orbits that changes signs

Let E be a CM field with CM type Φ and y ∈ GL_n(E). If the characteristic polynomial of y is
separable, its roots under an embedding into ℂ are numbered by `New.Variety.numberedRoots`.
`New.Variety.MarkedTriple` K Z is the set of triples (xK, y, μ), x ∈ GL_n(𝔸_f), y ∈ GL_n(E) and
μ ∈ Z; z ∈ GL_n(E) acts on it by (xK, y, μ) ↦ (zxK, zyz⁻¹, μ).

* `New.Variety.IsEllipticSimilitude`: y has irreducible characteristic polynomial and is a
  similitude of a form β with multiplier ν, all of whose eigenvalues r satisfy r r̄ = ν.
* `New.Variety.HasSignType`: y is an elliptic similitude of a form β whose Gram matrix in the finite
  frame x satisfies a given condition, with signs ε on the eigenvectors of y at each infinite place.
* `New.Variety.exists_hasSignType_mul_iff`: for signs η of product 1, moving the frame by a suitable
  finite adelic matrix U changes the signs by η, and these moves permute the orbits of marked
  triples.

Notions from other files:
* `Φ w`: the embedding of E into ℂ that the CM type chooses at the infinite place w.
* `𝔸f E`: the ring of finite adeles of E.

## Relation to the literature

Known; see `Lib.Adelic.TraceFormula.TraceComparison` for sources.
-/

@[expose] public section

open Equiv NumberField Matrix Polynomial ComplexOrder Algebra InfinitePlace MulAction
  Finset RingHom Lagrange IsAlgClosed Function

namespace New.Variety

variable {E n Z : Type} [Field E] [Fintype n] [DecidableEq n] {y : GL n E}

variable [CMType E]

/-- The element y is an elliptic similitude of β with multiplier ν: its characteristic polynomial is
irreducible, ν ≠ 0, yᴴβy = νβ, and under each embedding of the CM type every complex root r of the
characteristic polynomial satisfies r r̄ = ν. -/
structure IsEllipticSimilitude (ν : ℚ) (y : GL n E) (β : Matrix n n E) : Prop where
  /-- The characteristic polynomial of y is irreducible. -/
  irreducible_charpoly : Irreducible y.val.charpoly
  /-- The multiplier is not zero. -/
  ne_zero : ν ≠ 0
  /-- The element y multiplies the form β by ν. -/
  conjTranspose_mul_mul : y.valᴴ * β * y.val = (ν : E) • β
  /-- Under each embedding of the CM type, every complex root r satisfies r r̄ = ν. -/
  root_mul_star_Φ (w : InfinitePlace E) (r : ℂ) (hr : r ∈ (y.val.charpoly.map (Φ w)).roots) :
    r * star r = ν

/-- The pair (y, x) has type ε for the multiplier ν and the condition F if there is a matrix β over
E such that (a) y is an elliptic similitude of β with multiplier ν
(`New.Variety.IsEllipticSimilitude`); (b) F holds for the Gram matrix xᴴβx over the finite adeles;
(c) at each infinite place w, βp_w(y) is positive definite, p_w the polynomial interpolating the
signs ε_w at the roots numbered by `New.Variety.numberedRoots`. -/
def HasSignType (ε : InfinitePlace E → n → ℤˣ) (ν : ℚ) (y : GL n E) (F : Set (Matrix n n (𝔸f E)))
    (x : GL n (𝔸f E)) : Prop :=
  ∃ β : Matrix n n E,
    IsEllipticSimilitude ν y β ∧
    x.valᴴ * β.map (↑) * x.val ∈ F ∧
    ∀ w : InfinitePlace E,
      (β.map (Φ w) * (interpolate univ (numberedRoots (Φ w) y.val.charpoly)
        fun i : n ↦ (ε w i : ℂ)).aeval (y.val.map (Φ w))).PosDef

/-- Given `B, g : Matrix n n ℂ`, an invertible matrix `k` with `k * diagonal x = g * k` and
`kᴴ * B * k = diagonal d`, and signs `t : n → ℤˣ` with `0 < d i * t i` for every `i`, rescaling
the columns of `k` by `t i / c i` (where `d i * t i = star (c i) * c i`) produces an invertible
matrix `k'` with `k'ᴴ * B * k' = signMatrix t` and `k'⁻¹ * g * k' = diagonal x`. -/
private lemma exists_gram_eq_signMatrix_and_conj_diagonal {B g : Matrix n n ℂ} {x d : n → ℂ}
    {k : GL n ℂ} (hk : k.val * diagonal x = g * k) (hd : k.valᴴ * B * k = diagonal d)
    {t : n → ℤˣ} (ht : ∀ i : n, 0 < d i * t i) :
    ∃ k' : GL n ℂ, k'.valᴴ * B * k' = signMatrix t ∧ k'⁻¹.val * g * k' = diagonal x := by
  -- rescale the eigenvectors by `t / c`, where `d t = c̄ c`
  have h_sq (i : n) : ∃ c : ℂ, d i * t i = star c * c :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (ht i).le
  choose c hc using h_sq
  have hc_ne (i : n) : c i ≠ 0 := fun h_zero ↦ by simpa [hc, h_zero] using ht i
  let s : GL n ℂ := diagGL fun i ↦ .mk0 (t i / c i) (by simp [hc_ne])
  refine ⟨k * s, gram_mul_of_gram_eq hd ?_, ?_⟩
  · -- entrywise `t / c̄ * (d * t / c) = t / c̄ * (c̄ * c / c) = t`
    simp only [coe_diagGL, Units.val_mk0, diagonal_conjTranspose, diagonal_mul_diagonal,
      Pi.star_apply, star_div₀, star_intCast, Complex.star_def, ← mul_div_assoc, mul_assoc,
      hc, signMatrix, diagonal_eq_diagonal_iff, s]
    intro i
    field [hc_ne]
  · -- Rescaling the eigenbasis by a diagonal matrix preserves the eigenvalues.
    rw [mul_assoc, (k * s).inv_mul_eq_iff_eq_mul]
    simp only [Units.val_mul, ← mul_assoc g, ← hk, mul_assoc]
    exact congrArg (k.val * ·) (Matrix.commute_diagonal _ _).eq

section EllipticSimilitude

variable {ν : ℚ} {β : Matrix n n E} (h : IsEllipticSimilitude ν y β)

include h

/-- Let `y` be an elliptic similitude of `β` with multiplier `ν`: its characteristic polynomial is
irreducible, `ν ≠ 0`, `yᴴβy = νβ`, and under each embedding of the CM type every root `r` satisfies
`r r̄ = ν`. Let `w` be an infinite place and `σ` a permutation of the index set. Write `g` and `B`
for the images of `y` and `β` under the embedding of the CM type at `w`. Write `x_i` for the root
numbered `σ(i)` by `New.Variety.numberedRoots`. There are an invertible `k` and numbers `d_i` with
three properties. (a) `kᴴBk = diag(d)`. (b) For every polynomial `q`, `B·q(g)` is positive definite
iff all `d_i q(x_i) > 0`. (c) For signs `t` with all `d_i t_i > 0`, some invertible `k` has
`kᴴBk = diag(t)` and `k⁻¹gk = diag(x)`. -/
lemma exists_eigenbasis_diag_form (w : InfinitePlace E) (σ : Perm n) :
    let x (i : n) := numberedRoots (Φ w) y.val.charpoly (σ i)
    let g := y.val.map (Φ w)
    let B := β.map (Φ w)
    ∃ (k : GL n ℂ) (d : n → ℂ),
      k.valᴴ * B * k = diagonal d ∧
      (∀ q : ℂ[X], (B * aeval g q).PosDef ↔ ∀ i : n, 0 < d i * q.eval (x i)) ∧
      ∀ t : n → ℤˣ, (∀ i : n, 0 < d i * t i) → ∃ k : GL n ℂ,
        k.valᴴ * B * k = signMatrix t ∧ k⁻¹.val * g * k = diagonal x := by
  intro x g B
  obtain ⟨k, hk⟩ : ∃ k : GL n ℂ, k.val * diagonal x = g * k :=
    isConj_diagonal_of_isRoot_charpoly (x := σ.toEmbedding.trans _) fun i ↦
      isRoot_numberedRoots h.irreducible_charpoly.separable _ (σ i)
  have hx (i : n) : x i * star (x i) = ν := h.root_mul_star_Φ w (x i)
    (by simp [x, roots_eq_map_numberedRoots h.irreducible_charpoly.separable])
  have hx_inj : x.Injective := (numberedRoots (Φ w) y.val.charpoly).injective.comp σ.injective
  -- In the eigenbasis `k` the similitude relation reads `x̄ i * G i j * x j = ν * G i j` for the
  -- Gram matrix `G`. As `x̄ i * x i = ν` and the roots are distinct, `G` is diagonal.
  have h_map : gᴴ * B * g = (ν : ℂ) • B := by
    simp [g, B, ← map_conjTranspose_mul_mul, h.conjTranspose_mul_mul, map_smul']
  have hne : Pairwise fun i j ↦ star (x i) * x j ≠ ν := fun i j hij heq ↦
    hx_inj.ne hij <| mul_left_cancel₀
      (right_ne_zero_of_mul ((hx i).trans_ne (Rat.cast_ne_zero.2 h.ne_zero)))
      ((mul_comm _ _).trans ((hx i).trans heq.symm))
  let d : n → ℂ := (k.valᴴ * B * k).diag
  have hd : k.valᴴ * B * k = diagonal d :=
    (isDiag_conjTranspose_mul_mul_of_mul_eq_mul_diagonal h_map hk.symm hne).diagonal_diag.symm
  exact ⟨k, d, hd, posDef_mul_aeval_iff hk.symm hd,
    fun _ ht ↦ exists_gram_eq_signMatrix_and_conj_diagonal hk hd ht⟩

end EllipticSimilitude

/-- The Tau Ceti CM type given by the chosen embeddings `Φ w` of `E`. -/
private def toTauCetiCMType (E : Type) [Field E] [CMType E] : TauCeti.CMType E where
  carrier := {φ | Φ (.mk φ) = φ}
  star_mem_iff' φ := by
    rcases Φ_mk_eq_or_star_eq φ with h | h <;> rw [← h] <;>
      simp [InfinitePlace.mk_conjugate_eq, Ne.symm (IsTotallyComplex.complexEmbedding_not_isReal _)]

/-- Permutation relating Tau Ceti's `Polynomial.rootEnumeration` to `numberedRoots`. -/
private noncomputable def rootPerm (P : E[X]) (w : InfinitePlace E) : Perm n :=
  Classical.epsilon fun π : Perm n ↦
    (P.map (Φ w)).rootEnumeration ℂ n = numberedRoots (Φ w) P ∘ π

/-- `HasSignType` agrees with Tau Ceti's `Matrix.HasSignType` after reindexing by `rootPerm`. -/
private lemma hasSignType_iff_matrix_hasSignType (ε : InfinitePlace E → n → ℤˣ) (ν : ℚ)
    (y : GL n E) (F : Set (Matrix n n (𝔸f E))) (x : GL n (𝔸f E)) :
    letI := IsCMField.instStarRingFiniteAdeleRing (E := E)
    HasSignType ε ν y F x ↔
      y.val.HasSignType x (toTauCetiCMType E)
        (fun w i ↦ SignType.sign (ε w (rootPerm y.val.charpoly w i) : ℤ)) ν F := by
  let := IsCMField.instStarRingFiniteAdeleRing (E := E)
  -- Both star structures on `𝔸f E` are the unique continuous extension of conjugation on `E`.
  have h_conj : @conjTranspose _ _ _ New.instStarRing𝔸f.toStar x.val = x.valᴴ :=
    Matrix.ext fun i j ↦ congrFun (adeleMap_eq_of_continuous (starRingEnd E) star
      (hf := fun a ↦ (IsDedekindDomain.FiniteAdeleRing.algebraMap_complexConj a).symm)) (x.val j i)
  have hΦ (w : InfinitePlace E) : Φ w ∈ toTauCetiCMType E := congrArg Φ (mk_Φ w)
  rw [HasSignType, Matrix.hasSignType_iff]
  refine exists_congr fun β ↦ ?_
  have h_ell : IsEllipticSimilitude ν y β ↔ y.val.IsEllipticSimilitude β ν := by
    rw [Matrix.isEllipticSimilitude_iff_forall_mem_cmType (toTauCetiCMType E)]
    exact ⟨fun h ↦ ⟨h.ne_zero, h.irreducible_charpoly, h.conjTranspose_mul_mul,
        fun φ (hφ : Φ (.mk φ) = φ) r hr ↦
          (mul_comm _ _).trans (h.root_mul_star_Φ (.mk φ) r (hφ.symm ▸ hr))⟩,
      fun ⟨hν, hirr, hβ, hΦ'⟩ ↦ ⟨hirr, hν, hβ,
        fun w r hr ↦ (mul_comm _ _).trans (hΦ' (Φ w) (hΦ w) r hr)⟩⟩
  rw [h_ell, h_conj]
  refine and_congr_right fun h ↦ and_congr_right fun _ ↦ forall_congr' fun w ↦ ?_
  rw [(toTauCetiCMType E).embedding_eq_iff.2 ⟨hΦ w, mk_Φ w⟩]
  -- Both `numberedRoots` and `rootEnumeration` list the distinct complex roots under `Φ w`, so
  -- reindexing by `rootPerm` identifies the two Lagrange sign polynomials.
  let r₁ : n ↪ ℂ := numberedRoots (Φ w) y.val.charpoly
  have hsep := h.separable_charpoly
  have hπ : (y.val.charpoly.map (Φ w)).rootEnumeration ℂ n = r₁ ∘ rootPerm y.val.charpoly w :=
    Classical.epsilon_spec (p := fun π : Perm n ↦ _ = r₁ ∘ π) <| by
      have h₁ : (y.val.charpoly.map (Φ w)).IsRootEnumeration r₁ := by
        rw [isRootEnumeration_iff, Algebra.algebraMap_self, Polynomial.map_id]
        exact roots_eq_map_numberedRoots hsep (Φ w)
      have hrange : Set.range ((y.val.charpoly.map (Φ w)).rootEnumeration ℂ n) = Set.range r₁ :=
        (isRootEnumeration_rootEnumeration_charpoly_map (IsAlgClosed.splits _)).range_eq_rootSet
          |>.trans h₁.range_eq_rootSet.symm
      exact ⟨(Equiv.ofInjective _
          (injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _) hsep.map)).trans
        ((Equiv.subtypeEquivRight fun _ ↦ by rw [hrange]).trans
          (Equiv.ofInjective _ r₁.injective).symm),
        funext fun i ↦ by simp [Equiv.apply_ofInjective_symm]⟩
  refine iff_of_eq (congrArg (fun p ↦ (β.map (Φ w) * p.aeval (y.val.map (Φ w))).PosDef)
    (Matrix.eq_signPolynomial_of_eval_eq hsep.map
      (card_univ (α := n) ▸ Lagrange.degree_interpolate_lt _ r₁.injective.injOn) fun i ↦ ?_))
  rw [congrFun hπ i, Function.comp_apply, eval_interpolate_univ_node]
  rcases Int.units_eq_one_or (ε w (rootPerm y.val.charpoly w i)) with hu | hu <;> simp [hu]

/-- Change of signs. Let η assign a sign to each mark μ, infinite place w and index i, with product
1 for each μ. A marked triple (q, y, μ) is a coset q ∈ GL_n(𝔸_f)/`K`, y ∈ GL_n(E) and a mark μ;
GL_n(E) acts by left translation on q and by conjugation on y. There is a permutation e of the
orbits such that for every y ∈ GL_n(E) and mark μ some U ∈ GL_n(𝔸_f) satisfies: (a) for all ν, ε, F
and x, the pair (y, x) has type εη_μ iff (y, Ux) has type ε (`New.Variety.HasSignType`: for some β,
y is an elliptic similitude of β with multiplier ν, F holds for xᴴβx, and signs ε hold at infinity);
(b) U commutes with the image of every z ∈ GL_n(E) that commutes with y; (c) e sends the orbit of
(q, y, μ) to the orbit of (Uq, y, μ). -/
lemma exists_hasSignType_mul_iff (η : Z → InfinitePlace E → n → ℤˣ)
    (hη : ∀ μ : Z, ∏ w : InfinitePlace E, ∏ i : n, η μ w i = 1) (K : Subgroup (GL n (𝔸f E))) :
    ∃ e : Perm (orbitRel.Quotient (GL n E) (MarkedTriple K Z)), ∀ (y : GL n E) (μ : Z),
      ∃ U : GL n (𝔸f E),
      (∀ (ν : ℚ) (ε : InfinitePlace E → n → ℤˣ) (F : Set (Matrix n n (𝔸f E))) (x : GL n (𝔸f E)),
        HasSignType (ε * η μ) ν y F x ↔ HasSignType ε ν y F (U * x)) ∧
      (∀ z : GL n E, Commute y z → Commute (toFinGL z) U) ∧
      ∀ q : GL n (𝔸f E) ⧸ K, e ⟦(q, y, μ)⟧ = ⟦(U • q, y, μ)⟧ := by
  -- For each polynomial `P` and each `μ` one polynomial `υ` gives `U = υ(y)` for all `y` with
  -- characteristic polynomial `P`.
  choose υ hυ using fun (P : E[X]) (μ : Z) ↦
    Matrix.exists_hasSignType_mul_iff_hasSignType_mul_and_commute P (toTauCetiCMType E)
      (η := fun w i ↦ SignType.sign (η μ w (rootPerm P w i) : ℤ))
      (by simp only [← signHom_apply, ← map_prod, ← Units.coe_prod,
        Equiv.prod_comp (rootPerm P _), hη μ, Units.val_one, map_one])
  choose U hU h_typ _ using hυ
  let V (μ : Z) (y : GL n E) : GL n (𝔸f E) := U y.val.charpoly μ y.val rfl
  -- so `U` is compatible with conjugation by rational matrices
  have h_conj (z y : GL n E) (μ : Z) : SemiconjBy (toFinGL z) (V μ y) (V μ (z * y * z⁻¹)) := by
    have h_semiconj : SemiconjBy (toFinGL z) (toFinGL y) (toFinGL (z * y * z⁻¹)) :=
      (SemiconjBy.conj_mk z y).map toFinGL
    -- `V μ y` and `V μ (z * y * z⁻¹)` are values of one polynomial
    have h_charpoly : (z * y * z⁻¹).val.charpoly = y.val.charpoly := by simp
    refine .units_of_val ?_
    simp only [V, hU, h_charpoly]
    exact aeval_semiconj h_semiconj.units_val (υ y.val.charpoly μ)
  -- hence `(q, y, μ) ↦ (U • q, y, μ)` is equivariant and passes to the orbits
  let σ : Perm (MarkedTriple K Z) := prodCongrLeft fun (y, μ) ↦ toPerm (V μ y)
  have h_equiv (z : GL n E) : ∀ p : MarkedTriple K Z, σ (z • p) = z • σ p := fun (q, y, μ) ↦ by
    change (V μ (z * y * z⁻¹) • toFinGL z • q, z * y * z⁻¹, μ) =
      (toFinGL z • V μ y • q, z * y * z⁻¹, μ)
    rw [← mul_smul, ← mul_smul, (h_conj z y μ).eq]
  have h_orbit (p q) : orbitRel (GL n E) _ p q ↔ orbitRel (GL n E) _ (σ p) (σ q) := by
    simp only [orbitRel_apply, MulAction.mem_orbit_iff, ← h_equiv, σ.apply_eq_iff_eq]
  refine ⟨Quotient.congr σ h_orbit, fun y μ ↦ ⟨V μ y, fun ν ε F x ↦ by
      rw [hasSignType_iff_matrix_hasSignType, hasSignType_iff_matrix_hasSignType]
      convert h_typ y.val.charpoly μ y.val rfl ν _ F x using 2
      exact funext₂ fun w i ↦ sign_mul _ _, fun z h_comm ↦ ?_, fun q ↦ rfl⟩⟩
  -- commutation is `h_conj` for a `z` with `z * y * z⁻¹ = y`
  simpa [← h_comm.eq, Commute] using h_conj z y μ

end New.Variety
