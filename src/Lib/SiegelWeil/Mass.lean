module

import TauCeti.MeasureTheory.Integral.Lebesgue.SubmoduleZeta
import TauCeti.NumberTheory.NumberField.CMField.AdelicGaussSum
import TauCeti.NumberTheory.NumberField.Global.Adeles.IdealZeta
public import Lib.Weil.Construction.FiniteMultiplier
public import Lib.Adelic.Adeles.LocalFactors
public import Lib.Adelic.Adeles.StrongApproximation
import all Lib.Adelic.Adeles.AdditiveCharacter
import Lib.Adelic.Reduction.DefiniteClassSums
import Lib.Adelic.Unitary.RationalPoints
import Lib.Adelic.Witt.WittTheorem

/-!
# Masses of definite hermitian lattices and ideal zeta bounds for adelic Gauss sums

The mass `New.mass E l` is the sum of `1 / #Aut` over the double cosets `Γ \ G_f / K₀` of the
definite space `New.stdSpace E (Fin l)`. Here `G_f` is the unitary group over the finite adeles, `Γ`
(`New.stdRatPoints`) its rational points, `K₀` (`New.stdLevel`) the stabiliser of the standard
lattice, and `New.classSum` the weighted sum over these double cosets. If `E` is stably unramified,
the class sum in rank `j + 1` of the number of vectors of norm `1` is the mass in rank `j`. The file
also bounds adelic Gauss sums, integrated over the characters, by a value of the ideal zeta function
of a ring.

## Main definitions and results

* `New.classSum_card_norm_one_eq_mass`: let `E` be stably unramified
  (`HasEnoughRootsOfUnity E 5040`: `E` contains a primitive root of unity of order `5040`, so it is
  unramified over its maximal real subfield at all finite places). Then the class sum in rank
  `j + 1` of the number of lattice vectors of norm `1` is the mass in rank `j`.
* `New.lintegral_le_idealZeta_mul`: let ζ_R(μ) be finite. An integral is at most ζ_R(μ)·V
  if almost every point x of the domain lies in some set S(I), for an ideal I of finite index, with
  [R : I]^μ · f(x) · (measure of S(I)) ≤ V, for the integrand f.
* `New.lintegral_gauss_sum_le_idealZeta`: if 2(μ + 1) ≤ n, the integral over b of
  |∫_{Ô^n} ψ_f(b(w*w − Γ)/2) dw| is at most ζ_Ô(μ)·vol(Ô^n).

Notions from other files:
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.idealZeta`: the sum ζ_R(s) of [R : I]^(−s) over the ideals I of finite index of a ring R.

## Relation to the literature

Part of a known result, the mass formula for unimodular hermitian lattices: masses in consecutive
ranks are compared through the class sums of norm one vectors. See
`Lib.SiegelWeil.OneVector.SiegelClassSum`.

Part of a known result, Siegel's formula for representing a number by a hermitian form, with
bounds on the local densities: the Gauss sums are bounded at all finite places at once, by sorting
the characters by their conductor ideal. See `Lib.SiegelWeil.OneVector.SiegelClassSum`.
-/

@[expose] public section

/-!
## Positivity of masses and class sums of norm one vectors

Both class sums are computed by `New.classSum_card_orbit`, the second with Witt's theorem.
-/

section MassBasic

open Matrix New.U Fintype Function

namespace New

variable {E : Type*} [Field E] [CMType E] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- An element `g` of the finite adelic unitary group lies in `stdRatPoints`, the image of the
unitary group over `E`, if and only if all its matrix entries come from `E`. -/
lemma mem_stdRatPoints_iff {g : Gf E κ} :
    g ∈ (stdRatPoints : Subgroup (Gf E κ)) ↔
      ∀ i j : κ, g.val i j ∈ (algebraMap E (𝔸f E)).range := by
  refine ⟨?_, fun h_entries ↦ ?_⟩
  · rintro ⟨γ, rfl⟩ i j
    simp [stdSpace_embFin]
  · obtain ⟨γ, hγ⟩ := exists_map_eq_of_entries (by simp) (algebraMap E (𝔸f E)).injective
      isUnit_one (by simp) g h_entries
    exact ⟨γ, (Subtype.ext (stdSpace_embFin γ)).trans hγ⟩

variable (E κ)

open Pointwise in
/-- For a finite type `κ`, the class sum of `1` over the rational points of the standard definite
space of basis `κ` and the stabiliser `stdLevel E κ` of its standard lattice is the mass in rank
`card κ`, the class sum of `1` for the basis `Fin (card κ)`. -/
lemma classSum_stdRatPoints_eq_mass :
    classSum stdRatPoints (stdLevel E κ) (1 : Gf E κ → ℝ) = mass E (card κ) := by
  -- Renumbering the basis is an isomorphism that matches both pairs of subgroups. We apply the
  -- orbit count to the action on a single point.
  let ι : Gf E (Fin (card κ)) ≃* Gf E κ :=
    reindex (equivFin κ).symm (submatrix_one_equiv (equivFin κ))
  have ι_apply (g : Gf E (Fin (card κ))) (i j : κ) :
      (ι g).val i j = g.val (equivFin κ i) (equivFin κ j) := rfl
  have h_rat : stdRatPoints = stdRatPoints.comap ι.toMonoidHom := Subgroup.ext fun g ↦ by
    rw [Subgroup.mem_comap, mem_stdRatPoints_iff, mem_stdRatPoints_iff]
    simp [ι_apply, reindex_equiv (equivFin κ)]
  have h_int : stdLevel E (Fin (card κ)) = (stdLevel E κ).comap ι.toMonoidHom := by
    simp [SetLike.ext_iff, mem_stdLevel, ι_apply, reindex_equiv (equivFin κ)]
  have h_stab : MulAction.stabilizer (Gf E κ) () = ι.toMonoidHom.range := by simp [SetLike.ext_iff]
  -- Both orbits of the point are the whole one-point set.
  have h_count : (1 : Gf E κ → ℝ) = fun g : Gf E κ ↦
      ((MulAction.orbit (stdRatPoints : Subgroup (Gf E κ)) () ∩
        g • MulAction.orbit (stdLevel E κ) ()).ncard : ℝ) := by
    simp [funext_iff, MulAction.orbit, Set.range_const, Set.inter_self, Set.ncard_singleton]
  rw [mass, h_count]
  exact classSum_card_orbit _ _ () ι.toMonoidHom ι.injective h_stab h_rat h_int

/-- For a CM field `E` and every `l`, the mass `mass E l` of the genus of `O_E^l` is positive. This
mass is the sum of `1/#(Γ ∩ g K₀ g⁻¹)` over the classes `Γ g K₀` in the finite adelic unitary group
of rank `l`, where `Γ` is the image of `U_l(E)` and `K₀` the stabiliser of `Ô^l`. -/
lemma mass_pos (l : ℕ) : 0 < mass E l := classSum_one_pos

variable {E κ}
/-- The vectors of norm `1` in the lattice of `g`: the `y` in `E^κ` with `star y ⬝ᵥ y = 1` that
`g⁻¹` maps into the integral lattice `Ô^κ`, for a finite adelic unitary matrix `g`. -/
def normOneLatticeVectors (g : Gf E κ) : Set (κ → E) :=
  {y : κ → E | star y ⬝ᵥ y = 1 ∧ ∀ i : κ, (g⁻¹.val.val *ᵥ algebraMap E (𝔸f E) ∘ y) i ∈ Ô E}

/-- A vector of norm `1` is a column with Gram matrix `1` for the standard form. -/
private lemma replicateCol_gram_eq_one {R : Type*} [Semiring R] [Star R] {x : κ → R}
    (hx : star x ⬝ᵥ x = 1) :
    (replicateCol Unit x)ᴴ * (1 : Matrix κ κ R) * replicateCol Unit x = 1 := by
  rw [gram_replicateCol, one_mulVec, hx, map_one]

/-- Witt's theorem for vectors: the unitary group over `E` moves any vector of norm `1` to any
other. -/
private lemma exists_mulVec_eq_of_star_dotProduct_eq_one {x y : κ → E} (hx : star x ⬝ᵥ x = 1)
    (hy : star y ⬝ᵥ y = 1) : ∃ γ : U (1 : Matrix κ κ E), γ.val.val *ᵥ x = y := by
  exact witt_vec exists_isUnit_sub_star (by simp) isUnit_one
    (fun h ↦ by simp [h] at hx) (fun h ↦ by simp [h] at hy) (by simp [hx, hy])

/-- Witt's theorem for integral vectors, with `E` stably unramified: the stabiliser `stdLevel E κ`
of the standard lattice moves any integral vector of norm `1` to any other. -/
private lemma exists_mem_stdLevel_mulVec_eq_of_norm_one [HasEnoughRootsOfUnity E 5040]
    {x y : κ → 𝔸f E} (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) (hx_int : ∀ i : κ, x i ∈ Ô E)
    (hy_int : ∀ i : κ, y i ∈ Ô E) : ∃ k ∈ stdLevel E κ, k.val.val *ᵥ x = y := by
  obtain ⟨k, hk, hkxy⟩ := witt_Ô_of_orthonormal (replicateCol_gram_eq_one hx)
    (replicateCol_gram_eq_one hy) (fun i _ ↦ hx_int i) fun i _ ↦ hy_int i
  exact ⟨k, hk, congrFun (congrArg transpose hkxy) ()⟩

variable (E)

open MulAction Pointwise in
/-- Let `e` be the last basis vector of `E^(j+1)` and `g` a finite adelic unitary matrix, with `E`
containing a primitive root of unity of order `5040` (`HasEnoughRootsOfUnity E 5040`). The vectors
of norm `1` in the lattice of `g` (`normOneLatticeVectors`) have as image in the adelic vectors
`Γ e ∩ g K₀ e`, for the rational points `Γ` and the stabiliser `K₀` of the standard lattice. -/
lemma image_normOneLatticeVectors_eq_orbit_inter [HasEnoughRootsOfUnity E 5040] {j : ℕ}
    (g : Gf E (Fin j ⊕ Unit)) :
    (fun y : Fin j ⊕ Unit → E ↦ algebraMap E (𝔸f E) ∘ y) '' normOneLatticeVectors g =
      orbit (stdRatPoints : Subgroup (Gf E (Fin j ⊕ Unit)))
          (Pi.single (.inr ()) 1 : Fin j ⊕ Unit → 𝔸f E) ∩
        g • orbit (stdLevel E (Fin j ⊕ Unit)) (Pi.single (.inr ()) 1 : Fin j ⊕ Unit → 𝔸f E) := by
  let e {R : Type _} [CommRing R] : Fin j ⊕ Unit → R := Pi.single (.inr ()) 1
  have norm_col {R : Type _} [CommRing R] [StarRing R] (u : U (1 : Matrix (Fin j ⊕ Unit) _ R)) :
      star (u.val.val *ᵥ e) ⬝ᵥ u.val.val *ᵥ e = 1 := by simpa [e] using U.form_mulVec_mulVec u e e
  let emb : U (stdSpace E (Fin j ⊕ Unit)).J →* Gf E _ := (stdSpace E (Fin j ⊕ Unit)).embFin
  have embFin_smul (γ : U (stdSpace E (Fin j ⊕ Unit)).J) :
      emb γ • e = algebraMap E (𝔸f E) ∘ (γ.val.val *ᵥ e) :=
    show _ *ᵥ e = _ by simp [funext_iff, e, emb]
  ext y
  rw [Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · -- Witt's theorem over `E` moves `e` to `y`, and over `Ô E` it moves `e` to `g⁻¹ • y`.
    rintro ⟨y, ⟨h_norm, h_int⟩, rfl⟩
    obtain ⟨γ, rfl⟩ := exists_mulVec_eq_of_star_dotProduct_eq_one (x := e) (by simp [e]) h_norm
    -- `g⁻¹ y` is the image of `e` under a unitary matrix, so it has norm `1`.
    have h_norm' : star ((g⁻¹ * emb γ) • e) ⬝ᵥ (g⁻¹ * emb γ) • e = (1 : 𝔸f E) := norm_col _
    rw [mul_smul, embFin_smul γ] at h_norm'
    obtain ⟨k, hk, hke⟩ := exists_mem_stdLevel_mulVec_eq_of_norm_one (x := e) (by simp [e]) h_norm'
      (by simp [e, Pi.single_apply, apply_ite]) h_int
    exact ⟨⟨⟨_, γ, rfl⟩, embFin_smul γ⟩, ⟨k, hk⟩, hke⟩
  · -- Conversely `y` is the last column of `γ`, so of norm `1`, and `g⁻¹ • y` is the last
    -- column of `k`, so integral.
    rintro ⟨⟨⟨_, γ, rfl⟩, hγ⟩, ⟨k, hk_mem⟩, hk : k.val.val *ᵥ e = g⁻¹.val.val *ᵥ y⟩
    obtain rfl : algebraMap E (𝔸f E) ∘ (γ.val.val *ᵥ e) = y := (embFin_smul γ).symm.trans hγ
    refine ⟨γ.val.val *ᵥ e, ⟨norm_col γ, fun i ↦ ?_⟩, rfl⟩
    rw [← hk]
    simpa [e] using mem_stdLevel.1 hk_mem i (.inr ())

open MulAction Pointwise in
/-- Let `E` be a CM field containing a primitive root of unity of order `5040`
(`HasEnoughRootsOfUnity E 5040`). Let `Γ` be the image of the rational unitary group `U_{j+1}(E)` in
the finite adelic unitary group `G_f`, and let `K₀ = stdLevel` be the stabiliser of the standard
lattice `Ô^(j+1)`. Summing over the double cosets `Γ g K₀`, with weights `1 / #(Γ ∩ g K₀ g⁻¹)`, the
number of `y` in `E^(j+1)` with `star y ⬝ᵥ y = 1` and `g⁻¹ y ∈ Ô^(j+1)` (`normOneLatticeVectors`)
gives `mass E j`, the same weighted count of classes in rank `j`. -/
lemma classSum_card_norm_one_eq_mass [HasEnoughRootsOfUnity E 5040] (j : ℕ) :
    classSum stdRatPoints (stdLevel E (Fin j ⊕ Unit))
        (fun g : Gf E (Fin j ⊕ Unit) ↦ ((normOneLatticeVectors g).ncard : ℝ)) =
      mass E j := by
  -- The vectors counted form `Γ e ∩ g K₀ e` for the last basis vector `e`, whose stabiliser is the
  -- group of rank `j`.
  let e : Fin j ⊕ Unit → 𝔸f E := Pi.single (.inr ()) 1
  have h_count (g : Gf E (Fin j ⊕ Unit)) : (normOneLatticeVectors g).ncard =
      (orbit (stdRatPoints : Subgroup (Gf E (Fin j ⊕ Unit))) e ∩
        g • orbit (stdLevel E (Fin j ⊕ Unit)) e).ncard := by
    rw [← image_normOneLatticeVectors_eq_orbit_inter,
      (algebraMap E (𝔸f E)).injective.comp_left.injOn.ncard_image]
  -- The embedding `a ↦ diag(a, 1)` of the group of rank `j`.
  let ι : Gf E (Fin j) →* Gf E (Fin j ⊕ Unit) := blockSumOne.comp (.inl _ (Gf E Unit))
  -- A unitary matrix fixes `e` if and only if it is a block sum with `1`.
  have h_stab : stabilizer (Gf E (Fin j ⊕ Unit)) e = ι.range := by
    ext g
    rw [show g ∈ ι.range ↔ g.val.val.toCols₂ = fromRows 0 1 from
      mem_range_sum_left (fromBlocks_one (l := Fin j) (m := Unit)) isUnit_one]
    change g.val.val *ᵥ e = e ↔ _
    -- Both sides prescribe the entries of the last column of `g`.
    simp [e, funext_iff, ← ext_iff, Unique.forall_iff]
  -- `diag(a, 1)` is rational, or integral, exactly when `a` is.
  have h_rat : stdRatPoints = stdRatPoints.comap ι := Subgroup.ext fun g ↦ by
    rw [Subgroup.mem_comap, mem_stdRatPoints_iff, mem_stdRatPoints_iff]
    simp [ι, sum]
  have h_int : stdLevel E (Fin j) = (stdLevel E (Fin j ⊕ Unit)).comap ι := by
    simp [ι, mem_stdLevel, sum, SetLike.ext_iff]
  simpa only [h_count, mass] using classSum_card_orbit (Gf E (Fin j ⊕ Unit)) (Gf E (Fin j)) e ι
    (by simp [ι, sum, Injective, Gf, Units.ext_iff]) h_stab h_rat h_int

end New

end MassBasic

/-!
## Ideal zeta functions and integrals of adelic Gauss sums

`New.Ô` is the ring of integral finite adeles, `New.stdLattice` the lattice Ô^n, `New.ψf` the
standard additive character, and `New.volÔ` the volume of Ô.
-/

namespace New

open MeasureTheory Measure ENNReal Fintype AddSubgroup Set NumberField AddChar Circle stdLattice

variable {A n : Type} [CommRing A] {R : Subring A} {μ e : ℕ} {E : Type _} [Field E] [NumberField E]

/-- A number whose positive power is at most `1 + 2⁻¹ ^ e` is at most `2`. -/
lemma le_two_of_pow_le_ofReal {x : ℝ≥0∞}
    (h_pow : x ^ (μ + 1) ≤ ENNReal.ofReal (1 + 2⁻¹ ^ e)) : x ≤ 2 := by
  rw [← ENNReal.pow_le_pow_left_iff μ.succ_ne_zero]
  calc x ^ (μ + 1) ≤ ENNReal.ofReal (1 + 1) := by grw [h_pow, pow_le_one₀ (by simp) (by norm_num)]
    _ ≤ 2 ^ (μ + 1) := by simpa [one_add_one_eq_two] using le_self_pow₀ one_le_two μ.succ_ne_zero

/-- Summation over ideals: suppose that `idealZeta R μ` is finite. If almost every `x` in `s` lies
in a set `S I`, `I` an ideal of finite index, with `[R : I] ^ μ * f x * ρ (S I) ≤ V`, then the
integral of `f` over `s` is at most `idealZeta R μ * V`. -/
lemma lintegral_le_idealZeta_mul (hμ : idealZeta R μ ≠ ∞) {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {f : α → ℝ≥0∞} {V : ℝ≥0∞} {s : Set α} (S : Ideal R → Set α)
    (h_cover : ∀ᵐ x : α ∂ρ, x ∈ s → ∃ I : Ideal R,
      I.cardQuot ≠ 0 ∧ x ∈ S I ∧ I.cardQuot ^ μ * (f x * ρ (S I)) ≤ V) :
    ∫⁻ x : α in s, f x ∂ρ ≤ idealZeta R μ * V := by
  have : Countable {I : Submodule R R // I.cardQuot ≠ 0} :=
    Module.countable_of_submoduleZeta_ne_top hμ
  exact Module.setLIntegral_le_submoduleZeta_mul (S := S)
    (h_cover.mono fun x hx hxs ↦ by simpa only [mul_assoc] using hx hxs)

/-- As a set, the standard lattice is the product of copies of `Ô E`, one for each coordinate. -/
lemma coe_stdLattice :
    (stdLattice E n : Set (n → 𝔸f E)) = univ.pi fun _ : n ↦ (Ô E : Set (𝔸f E)) :=
  Set.ext fun _ ↦ Set.mem_univ_pi.symm

section GaussSums

variable {E : Type _} [Field E] [CMType E]

/-- The complex conjugation of the finite adeles used here is that of Tau Ceti: both extend the
conjugation of `E` continuously, and `E` is dense. -/
private lemma instStarRing𝔸f_eq :
    (instStarRing𝔸f : StarRing (𝔸f E)) = IsCMField.instStarRingFiniteAdeleRing := by
  have h_conj : ⇑(adeleMap (starRingEnd E)) = ⇑(IsCMField.finiteAdeleConj E) := by
    refine adeleMap_eq_of_continuous (starRingEnd E) _ ?_ IsCMField.finiteAdeleConj_algebraMap
    rw [IsCMField.finiteAdeleConj_def]
    fun_prop
  -- A star ring structure is determined by its map `star`.
  have h_ext {s t : StarRing (𝔸f E)} (h : s.star = t.star) : s = t := by
    rcases s with @⟨@⟨@⟨⟨_⟩, _⟩, _⟩, _⟩
    rcases t with @⟨@⟨@⟨⟨_⟩, _⟩, _⟩, _⟩
    congr
  exact h_ext h_conj

/-- The character `ψf E` is by definition Tau Ceti's character of the finite adeles. -/
private lemma ψf_eq_finiteAdeleAddChar :
    ψf E = TauCeti.GlobalNumberFields.finiteAdeleAddChar E := rfl

/-- The bound `lintegral_gauss_sum_le_idealZeta`, for a conjugation `s` equal to that of Tau Ceti
and an invariant measure `ν` that gives the self-adjoint `z` with `ψ_f(z Ô) = 1` mass one. -/
private lemma lintegral_gauss_sum_le_of_starRing_eq [Fintype n] (hd : 2 * (μ + 1) ≤ card n)
    (Γ : 𝔸f E) {s : StarRing (𝔸f E)} (hs : s = IsCMField.instStarRingFiniteAdeleRing)
    (ν : Measure (selfAdjoint (𝔸f E))) [ν.IsAddLeftInvariant]
    (hν : ν {z | ∀ x ∈ Ô E, ψf E (z * x) = 1} = 1) :
    ∫⁻ b, ‖∫ w : n → 𝔸f E in (stdLattice E n : Set (n → 𝔸f E)),
        (ψf E ((2⁻¹ : E) * (b.val * (star w ⬝ᵥ w - Γ))) : ℂ)‖ₑ ∂ν ≤
      idealZeta (Ô E) μ * volÔ E ^ card n := by
  subst hs
  rw [← volume_Ô, coe_stdLattice, ψf_eq_finiteAdeleAddChar] at *
  have h_dual : ν (TauCeti.selfAdjointFiniteAdeleDual E) = 1 := by
    rw [← hν]
    exact congrArg ν (Set.ext fun _ ↦ TauCeti.mem_selfAdjointFiniteAdeleDual_iff)
  rw [eq_selfAdjointFiniteAdeleHaar_of_apply_selfAdjointFiniteAdeleDual_eq_one ν h_dual]
  simpa only [TauCeti.adelicGaussSum_def, Algebra.smul_def] using!
    TauCeti.lintegral_enorm_adelicGaussSum_le_submoduleZeta (E := E) (ι := n) volume Γ hd

/-- Let `E` be a CM field, and let `ζ_Ô(μ) = idealZeta (Ô E) μ = Σ_I [Ô : I]^(−μ)`, summed over the
ideals `I` of finite index in `Ô`. If the rank `card n` is at least `2 (μ + 1)`, then for every
finite adele `Γ` the lower integral over the self-adjoint finite adeles `b` (for the volume under
which each coset of `selfAdjointCodifferent E 1` has measure one) of
`|∫_{Ô^n} ψ_f(b (w* w - Γ) / 2) dw|` is at most `ζ_Ô(μ) · volÔ ^ card n`. Here `ψ_f` is the standard
additive character and `volÔ = 2^{r₂}/√|disc E|`. This is the convergence bound for the finite part
of the singular series.

The proof is Tau Ceti's: sort the `b` by the largest ideal `I` of `Ô` on which `v ↦ ψ_f(b v)` is
trivial. By Weyl differencing the Gauss sum at `b` is at most `[Ô : I] ^ (-card n / 2)` times
`volÔ ^ card n`, and the `b` with a given `I` have measure at most `[Ô : I]`. -/
lemma lintegral_gauss_sum_le_idealZeta [Fintype n] (hd : 2 * (μ + 1) ≤ card n) (Γ : 𝔸f E) :
    ∫⁻ b : selfAdjoint (𝔸f E), ‖∫ w : n → 𝔸f E in (stdLattice E n : Set (n → 𝔸f E)),
        (ψf E ((2⁻¹ : E) * (b.val * (star w ⬝ᵥ w - Γ))) : ℂ)‖ₑ ≤
      idealZeta (Ô E) μ * volÔ E ^ card n :=
  lintegral_gauss_sum_le_of_starRing_eq hd Γ instStarRing𝔸f_eq (ν := volume)
    (by simpa [selfAdjointCodifferent] using! volume_selfAdjointCodifferent_one E)

end GaussSums

/-- For a number field `E` and natural numbers `u, v, n` with `n · [E : ℚ] ≤ 2^v`, the `n`-th power
of the ideal zeta sum `idealZeta (Ô E) (u + v + 4) = Σ_I [Ô : I]^(−(u+v+4))` is at most
`1 + 2^(−u)`. The sum runs over the ideals `I` of finite index in the integral finite adeles `Ô` of
`E`. -/
lemma idealZeta_intAdeles_pow_le (u : ℕ) {v n : ℕ} (h_le : n * Module.finrank ℚ E ≤ 2 ^ v) :
    idealZeta (Ô E) (u + v + 4) ^ n ≤ ENNReal.ofReal (1 + 2⁻¹ ^ u) := by
  have h_eq : (1 : ℝ≥0∞) + 2⁻¹ ^ u = ENNReal.ofReal (1 + 2⁻¹ ^ u) := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [← h_eq]
  exact TauCeti.submoduleZeta_integralAdeles_pow_le h_le

end New
