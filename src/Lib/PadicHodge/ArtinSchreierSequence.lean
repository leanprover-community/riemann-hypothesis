module

public import Mathlib.RepresentationTheory.Coinduced
import TauCeti.FieldTheory.Galois.IsometricAction
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.RingTheory.WittVector.ArtinSchreier.TensorModPow
import TauCeti.RingTheory.WittVector.Ideal.Topology
public import Lib.PadicHodge.Kisin.KummerChartExistence
public import Lib.General.Algebra.FittingIdealsAndLengths

/-!
# W(𝔪^♭), the diagonal tensor module W(C^♭) ⊗ T and the Artin–Schreier sequence

`New.Period.OFlat = O^♭` is the tilt of the ring of integers of `ℂ_p`, and `New.Period.CFlat = C^♭`
is its fraction field. We write `New.Period.WittCFlat = W(C^♭)` and `A_inf = W(O^♭)`; the prime is
fixed by `[ThePrime p]`, and `New.Gp p` is the Galois group of `ℚ̄_p` over `ℚ_p`. The ideal
`W(𝔪) = W(𝔪^♭)` of `A_inf` is introduced, and the sets `W(𝔪) + p ^ m W(C^♭)` serve as neighbourhoods
of `0` for which the Galois action on `W(C^♭)` is continuous. For a group Γ (`[GroupOverGp p]`,
elements of type `GroupOverGp.G`) that maps to `Gp p`, and a representation of Γ on a ℤ_p-module T,
the module W(C^♭) ⊗ T with the diagonal action of ℤ × Γ is built, together with base change of
linear and bilinear maps. For T = ℤ_p/p^m(1) this gives an Artin–Schreier sequence: φ − 1 is onto,
and its kernel modulo W(𝔪^♭)·(1 ⊗ 1) is ℤ_p/p^m.

## Main definitions and results

* `New.Lift.wittOfMaxIdeal`: the kernel of the reduction `A_inf → W(k)`; by
  `New.Lift.mem_wittOfMaxIdeal` its elements are the Witt vectors none of whose coefficients is a
  unit.
* `New.Lift.DiagTensor`: the module W(C^♭) ⊗ T with its diagonal action.
* `New.Lift.smallPart`: the A_inf-submodule W(𝔪^♭)·(1 ⊗ 1) of M = W(C^♭) ⊗ ℤ_p/p^m(1).
* `New.Lift.TateTwist.exists_eq_phi_smul_sub`,
  `New.Lift.TateTwist.exists_sub_mk_one_mem_smallPart_of_phi_smul_sub_mem` and
  `New.Lift.TateTwist.eq_zero_of_mk_one_mem_smallPart`: φ − 1 is onto M, and its kernel modulo
  W(𝔪^♭)·(1 ⊗ 1) is ℤ_p/p^m.
* `New.Lift.TateTwist.eventually_map_smul_sub_mem_smallPart`: let ρ be a representation with
  ρ(g)y − y divisible by p^m for g near 1, and let L be a linear map from W(C^♭) ⊗ ρ into M. Then
  for each v, L(gv − v) lies in W(𝔪^♭)·(1 ⊗ 1) for g near 1.

Notions from other files:
* `New.Period.toWittResidue`: the ring map `A_inf = W(O^♭) → W(k)`, `k` the residue field of `O^♭`,
  that reduces each Witt coordinate.
* `New.Lift.FrobGroup Γ`: the group `ℤ × Γ`; `FrobGroup.snd` is the projection to `Γ`, `inr g` is
  `(0, g)` and `φ` is `(1, 1)`, which acts as the Frobenius.
* `New.Period.nearOne Γ`: the filter "near `1`" on `Γ`, pulled back from the neighbourhoods of `1`
  in `Gp p`.

## Relation to the literature

Known result: The Artin–Schreier–Witt resolution over the tilt. Only the φ−1 step of Herr's complex
is treated, on Witt vectors of the tilt of C_p modulo p^m, and the Γ-step is not treated. Source: L.
Herr, Sur la cohomologie galoisienne des corps p-adiques, Bull. SMF 126 (1998) 563–600.
-/

@[expose] public section

noncomputable section

/-! ## The ideal W(𝔪^♭) and continuity of the Galois action on W(C^♭) -/

namespace New.Lift

open Period WittVector Ideal RingHom Algebra algebraMap Valued IsLocalRing IsLocalization
  MonoidWithZeroHom.ValueGroup₀ Witt Variety NeZero Metric Perfection OC nonZeroDivisors

variable {p : ℕ} [ThePrime p]

/-- The ideal W(𝔪^♭) of A_inf: the kernel of the map from A_inf to the Witt vectors of the
residue field of O^♭. -/
noncomputable def wittOfMaxIdeal : Ideal Ainf := ker toWittResidue.toRingHom

/-- An element of `A_inf` lies in `W(𝔪^♭)` exactly when none of its Witt coordinates is a unit. -/
lemma mem_wittOfMaxIdeal {a : Ainf} : a ∈ wittOfMaxIdeal ↔ ∀ n : ℕ, ¬IsUnit (a.coeff n) := by
  simp [wittOfMaxIdeal, toWittResidue, WittVector.mem_ideal_iff]

/-- The Teichmüller lift `[x]` of a non-unit `x` of `O^♭` lies in `W(𝔪^♭)`: its zeroth coordinate is
`x` and the others are `0`. -/
lemma teichmuller_mem_wittOfMaxIdeal {x : OFlat} (hx : ¬IsUnit x) :
    WittVector.teichmuller p x ∈ wittOfMaxIdeal :=
  mem_wittOfMaxIdeal.mpr fun
    | 0 => hx
    | n + 1 => by simp

/-- The `n`-th coordinate of `O^♭ = PreTilt OC p` is multiplicative (stated for `O^♭`, which is the
perfection of `O_C / p` only by definition). -/
private lemma coeff_oFlat_mul (n : ℕ) (a b : OFlat) :
    Perfection.coeff (ModP OC p) p n (a * b) =
      Perfection.coeff (ModP OC p) p n a * Perfection.coeff (ModP OC p) p n b :=
  map_mul (Perfection.coeff (ModP OC p) p n) a b

/-- For `h` near `g`, the elements `h • x` and `g • x` of the tilt have the same `n`-th coordinate
modulo `p`: it comes from the translate of `x.untiltRoot n`, whose orbit map is continuous. -/
lemma eventually_coeff_smul_eq (x : OFlat) (g : Gp p) (n : ℕ) :
    ∀ᶠ h : Gp p in nhds g, Perfection.coeff (ModP OC p) p n (h • x) =
      Perfection.coeff (ModP OC p) p n (g • x) := by
  have h_near : ∀ᶠ h : Gp p in nhds g,
      dist (h • (x.untiltRoot n).val) (g • (x.untiltRoot n).val) < ‖(p : ℂ_[p])‖ :=
    tendsto_nhds.mp (continuousAt_id.smul_const _) _ (by simp [Nat.pos_of_neZero])
  filter_upwards [h_near] with h h_dist
  -- The two classes agree as the distance is at most `‖p‖`.
  rw [OFlat.coeff_smul_eq, OFlat.coeff_smul_eq, Ideal.Quotient.eq]
  simpa [mem_span_singleton, valRingCp.dvd_iff_norm_le, dist_eq_norm] using h_dist.le

section

local instance : Valued CFlat (ValuationRing.ValueGroup OFlat CFlat) :=
  Valued.mk' (ValuationRing.valuation OFlat CFlat)

/-- For a prime `p` and the valuation topology on `C^♭`, the orbit map `g ↦ g • (x : CFlat)` of an
integral element `x : OFlat` is continuous for the action of `Gp p`. -/
private lemma continuous_smul_cFlat_of_oFlat (x : OFlat) :
    Continuous fun g : Gp p ↦ g • (x : CFlat) := by
  refine continuous_iff_continuousAt.mpr fun g s hs ↦ ?_
  -- The type of this ball is left to Lean: written out, it is too slow to elaborate.
  obtain ⟨γ, h_ball⟩ := mem_nhds.mp hs
  -- The radius `γ` is the valuation of a fraction `c / e`; some coordinate of `c` is not zero.
  obtain ⟨⟨c, e⟩, hγ⟩ : ∃ z : OFlat × OFlat⁰,
      restrict₀ (MonoidWithZeroHom.ofClass
        (Valued.v : Valuation CFlat (ValuationRing.ValueGroup OFlat CFlat)))
        (IsLocalization.mk' CFlat z.1 z.2) = γ.val :=
    ((restrict₀_surjective _).comp (mk'_surjective OFlat⁰)) γ.val
  obtain ⟨n, hn⟩ :
      ∃ n : ℕ, Perfection.coeff (ModP OC p) p n c ≠ Perfection.coeff (ModP OC p) p n 0 :=
    not_forall.mp fun h_all ↦ γ.ne_zero <|
      hγ.symm.trans (restrict₀_eq_zero_iff.2 (by simp [show c = 0 from ext h_all]))
  refine (eventually_coeff_smul_eq x g n).mono fun h h_coeff ↦ ?_
  -- Were `h • x` outside the ball, `c / e` would be an integral multiple of `h • x - g • x`,
  -- whose `n`-th coordinate is zero; so that of `c` would be zero too.
  refine h_ball ?_
  rw [← hγ]
  refine v.restrict_lt_iff.mpr (not_le.mp fun ⟨t, ht⟩ ↦ hn ?_)
  have c_eq : t * (h • x - g • x) * e = c := by
    simpa [eq_div_iff, Algebra.smul_def, ← map_mul, ← map_sub] using ht
  rw [← c_eq, coeff_oFlat_mul, coeff_oFlat_mul]
  have h_diff : Perfection.coeff (ModP OC p) p n (h • x - g • x) = 0 :=
    (map_sub (Perfection.coeff (ModP OC p) p n) _ _).trans (sub_eq_zero.mpr h_coeff)
  rw [h_diff, mul_zero, zero_mul, map_zero]

/-- For the valuation topology on `C^♭`, the orbit map `g ↦ g • y` of each `y` is continuous. -/
private lemma continuous_smul_cFlat (y : CFlat) :
    Continuous fun g : Gp p ↦ g • y := by
  -- It is enough to treat an integral `x`, since every element is a quotient of two such.
  have cont_int (x : OFlat) : Continuous fun g : Gp p ↦ g • (x : CFlat) :=
    continuous_smul_cFlat_of_oFlat x
  obtain ⟨⟨c, e⟩, rfl⟩ := mk'_surjective OFlat⁰ y
  have h_div :
      Continuous ((fun g : Gp p ↦ g • (c : CFlat)) / fun g ↦ g • ((e : OFlat) : CFlat)) :=
    (cont_int c).div (cont_int e) fun g ↦ by simp [smul_eq_zero_iff_eq]
  simpa [smul_div₀', Pi.div_def] using h_div

private abbrev oFlatMax := maximalIdeal (ValuationRing.valuation OFlat CFlat).integer

private lemma WittCFlat.eventually_smul_sub_mem_idealModPow (a d : WittVector p CFlat) (m : ℕ) :
    ∀ᶠ g : Gp p in nhds 1,
      (WittVector.map (MulSemiringAction.toRingHom (Gp p) CFlat g) a - a) * d ∈
        TauCeti.WittVector.idealModPow p oFlatMax m :=
  TauCeti.WittVector.eventually_map_sub_mul_mem_idealModPow continuous_smul_cFlat
    (Valued.mem_nhds_zero.mpr ⟨1, fun y hy ↦
      have hy' := v.restrict_lt_iff.mp (by rwa [map_one v.restrict])
      ⟨⟨y, hy'.le⟩, Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr hy', rfl⟩⟩) a d m

end

end New.Lift

/-!
## The module W(C^♭) ⊗ T with its diagonal action

Let ρ be a representation of Γ on a ℤ_p-module T. `New.Lift.DiagTensor` ρ is W(C^♭) ⊗ T over ℤ_p,
with the action of ℤ × Γ (`New.Lift.FrobGroup`) given by m(a ⊗ t) = ma ⊗ ρ(m₂)t, where m₂ is the
image of m in Γ.
-/

section DiagonalTensor

open TensorProduct New Period

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {ρ ρ' ρ'' : Rep ℤ_[p] Γ} (f : ρ →ₗ[ℤ_[p]] ρ') (b : ρ →ₗ[ℤ_[p]] ρ' →ₗ[ℤ_[p]] ρ'')
  {R R' : Type*} [Semiring R] [Module R WittCFlat] [SMulCommClass ℤ_[p] R WittCFlat] [Semiring R']
  [Module R' WittCFlat] [SMulCommClass ℤ_[p] R' WittCFlat] [SMul R R']
  [IsScalarTower R R' WittCFlat]

/-- The tensor product `W(C^♭) ⊗ T` over `ℤ_p`, for a representation `T` of `Γ`. -/
def New.Lift.DiagTensor (T : Rep ℤ_[p] Γ) : Type _ := WittCFlat ⊗[ℤ_[p]] T
  deriving AddCommGroup

namespace New.Lift.DiagTensor

instance : Module R (DiagTensor ρ) := leftModule

deriving instance IsScalarTower R R' for DiagTensor ρ

instance : DistribMulAction (FrobGroup Γ) (DiagTensor ρ) :=
  .compHom (WittCFlat ⊗[ℤ_[p]] ρ)
    ((actionRep ℤ_[p] WittCFlat (.id (FrobGroup Γ))).tprod (ρ.ρ.comp FrobGroup.snd))

instance : SMulCommClass (FrobGroup Γ) ℤ_[p] (DiagTensor ρ) :=
  ⟨fun _ c x ↦ (TensorProduct.map _ _).map_smul c x⟩

/-- For a `ℤ_p`-linear map `f : T → T'`, the `W(C^♭)`-linear map `1 ⊗ f` from `W(C^♭) ⊗ T` to
`W(C^♭) ⊗ T'`. -/
def map : DiagTensor ρ →ₗ[WittCFlat] DiagTensor ρ' := f.baseChange WittCFlat

/-- For a `ℤ_p`-bilinear map `b : T × T' → T''`, its `W(C^♭)`-bilinear extension
`(W(C^♭) ⊗ T) × (W(C^♭) ⊗ T') → W(C^♭) ⊗ T''`. -/
def pair : DiagTensor ρ →ₗ[WittCFlat] DiagTensor ρ' →ₗ[WittCFlat] DiagTensor ρ'' :=
  baseChangePairing b

/-- The map `(a, t) ↦ a ⊗ t` into `W(C^♭) ⊗ T`, linear over `W(C^♭)` in `a` and over `ℤ_p` in
`t`. -/
def mk : WittCFlat →ₗ[WittCFlat] ρ →ₗ[ℤ_[p]] DiagTensor ρ :=
  AlgebraTensorModule.mk ℤ_[p] WittCFlat WittCFlat ρ

/-- A property of the elements of `W(C^♭) ⊗ T` that holds for the pure tensors `a ⊗ t` and is
stable under addition holds for all elements. -/
@[elab_as_elim]
protected lemma induction {P : DiagTensor ρ → Prop} (x : DiagTensor ρ)
    (h_mk : ∀ (a : WittCFlat) (t : ρ), P (mk a t))
    (h_add : ∀ x y : DiagTensor ρ, P x → P y → P (x + y)) : P x :=
  TensorProduct.inductionOn (motive := P) x h_mk h_add

/-- `DiagTensor.induction` with the element last. Stability under addition has a default proof,
meant for the case where `P x` says that additive maps agree at `x`. -/
lemma _root_.New.Lift.diagTensor_induction {P : DiagTensor ρ → Prop}
    (h : ∀ (a : WittCFlat) (t : ρ), P (mk a t))
    (h_add : ∀ x y : DiagTensor ρ, P x → P y → P (x + y) := by simp +contextual <;> grind)
    (x : DiagTensor ρ) : P x :=
  DiagTensor.induction x h h_add

/-- An element `m` of `ℤ × Γ` acts on the pure tensor `a ⊗ t` by acting on `a` and, through its
second component, on `t`. -/
@[simp]
lemma smul_mk (m : FrobGroup Γ) (a : WittCFlat) (t : ρ) :
    m • no_index (mk a t) = mk (m • a) (ρ.ρ (FrobGroup.snd m) t) :=
  rfl

instance [SMul (FrobGroup Γ) R] [SMulDistribClass (FrobGroup Γ) R WittCFlat] :
    SMulDistribClass (FrobGroup Γ) R (DiagTensor ρ) where
  smul_distrib_smul m r x := by
    induction x using DiagTensor.induction with
    -- both sides are pure tensors with second factor `ρ.ρ (FrobGroup.snd m) t`
    | h_mk a t => exact congrArg (mk · _) (smul_distrib_smul m r a)
    | h_add x y hx hy => rw [smul_add, smul_add, smul_add, smul_add, hx, hy]

/-- The map `1 ⊗ f` sends the pure tensor `a ⊗ t` to `a ⊗ f t`. -/
@[simp]
lemma map_mk (a : WittCFlat) (t : ρ) : map f (no_index (mk a t)) = mk a (f t) := rfl

/-- The extension of the bilinear map `b` sends the pure tensors `a ⊗ t` and `a' ⊗ t'` to the pure
tensor `a a' ⊗ b t t'`. -/
@[simp]
lemma pair_mk (a a' : WittCFlat) (t : ρ) (t' : ρ') :
    pair b (no_index (mk a t)) (no_index (mk a' t')) = mk (a * a') (b t t') :=
  rfl

end New.Lift.DiagTensor

end DiagonalTensor

/-!
## The Artin–Schreier sequence with coefficients ℤ/p^m(1)

Let M be W(C^♭) ⊗ ℤ_p/p^m(1): the module `New.Lift.DiagTensor` of the representation of Γ on ℤ_p/p^m
through the cyclotomic character `New.Period.χ`. In Lean this is
`Rep.of (charRep (QuotSpan (p ^ m)) χ)`, where `QuotSpan` is ℤ_p modulo the span of p^m and
`charRep` makes Γ act through χ.
-/

namespace New.Lift

open Period Algebra TensorProduct Ideal Ideal.Quotient FrobGroup WittVector IsLocalRing
  TauCeti.WittVector

variable {p : ℕ} [ThePrime p]

private lemma frobenius_algebraMap_zp (r : ℤ_[p]) :
    frobenius (algebraMap ℤ_[p] (WittVector p CFlat) r) = algebraMap ℤ_[p] (WittVector p CFlat) r :=
  by rw [frobenius_eq_map_frobenius, wittVector_map_algebraMap]

variable [Γ : GroupOverGp p]

/-- The `A_inf`-submodule `W(𝔪^♭) • (1 ⊗ 1)` of `W(C^♭) ⊗ ℤ_p/p^m(1)`: the image of the ideal
`New.Lift.wittOfMaxIdeal` under `a ↦ a • (1 ⊗ 1)`. -/
noncomputable def smallPart (m : ℕ) :
    Submodule Ainf (DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))) :=
  Submodule.map
    (LinearMap.toSpanSingleton Ainf (DiagTensor (Rep.of (charRep (QuotSpan (p ^ m : ℤ_[p])) χ)))
      (DiagTensor.mk 1 1))
    wittOfMaxIdeal

/-- The second projection of `FrobGroup.inr g` in `ℤ × Γ` is `g`. -/
@[simp]
lemma FrobGroup.snd_inr (g : GroupOverGp.G) : snd (FrobGroup.inr g) = g := rfl

/-- The second projection of the Frobenius element `φ` in `ℤ × Γ` is `1`. -/
@[simp]
lemma FrobGroup.snd_phi : snd φ = 1 := rfl

/-- The Frobenius `φ` commutes with every element of `ℤ × Γ`. -/
lemma FrobGroup.commute_phi (n : FrobGroup Γ) : Commute φ n :=
  .prod (.all _ _) (.one_left _)

/-- The submodule `New.Lift.smallPart m` is stable under Γ. -/
lemma smul_mem_smallPart {m : ℕ} (g : Γ)
    {x : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))} :
    x ∈ smallPart m → inr g • x ∈ smallPart m := by
  rintro ⟨a, ha, rfl⟩
  -- `g` acts on Witt coordinates by an automorphism, so non-units stay non-units.
  have ga_mem : inr g • a ∈ wittOfMaxIdeal := mem_wittOfMaxIdeal.mpr fun i hi ↦
    mem_wittOfMaxIdeal.mp ha i (.of_map (MulDistribMulAction.toMulEquiv ..) _ hi)
  -- `g` sends `a ⊗ 1` to `g a ⊗ χ g`; move the scalar to the left factor.
  refine ⟨χ g • inr g • a, wittOfMaxIdeal.smul_of_tower_mem _ ga_mem, ?_⟩
  -- `using!`: `smul_tmul` is about `W(C^♭) ⊗ T`, which `DiagTensor` is only by definition; the
  -- plain form leaves `(charRep … χ) g 1` unread as `χ g • 1`.
  simpa [smul_distrib_smul] using! smul_tmul ..

namespace TateTwist

/-- `p ^ m` kills `W(C^♭) ⊗ ℤ_p/p^m(1)`. -/
lemma pow_smul_eq_zero {m : ℕ}
    (d : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))) : p ^ m • d = 0 := by
  induction d using DiagTensor.induction with
  | h_mk x c => rw [← map_nsmul, Selmer.nsmul_quot_eq_zero dvd_rfl, map_zero]
  | h_add d e hd he => rw [nsmul_add, hd, he, add_zero]

variable {m : ℕ}

private lemma mem_smallPart_iff
    {y : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))} :
    y ∈ smallPart m ↔ (y : WittVector p CFlat ⊗[ℤ_[p]] (ℤ_[p] ⧸ span {(p : ℤ_[p]) ^ m})) ∈
      tensorIdealModPow p ℤ_[p] oFlatMax m := by
  let e := mapEquiv (p := p) (ValuationRing.equivInteger OFlat CFlat)
  have hmap (a : Ainf) : WittVector.map (ValuationRing.valuation OFlat CFlat).integer.subtype
      (e a) = a • 1 :=
    ext fun i ↦ by simp [e, RingHom.algebraMap_toAlgebra, ← Algebra.algebraMap_eq_smul_one]
  refine Iff.trans ?_ (mem_tensorIdealModPow (y := (y : WittVector p CFlat ⊗[ℤ_[p]] _))).symm
  refine ⟨fun ⟨a, ha, h⟩ ↦ ⟨e a, by simpa [e, mem_ideal_iff, mem_wittOfMaxIdeal] using ha,
    by rw [hmap, ← TensorProduct.smul_tmul']; exact h⟩, fun ⟨w, hw, h⟩ ↦ ⟨e.symm w,
    by simpa [e, mem_ideal_iff, mem_wittOfMaxIdeal] using hw, ?_⟩⟩
  change ((e.symm w • (1 : WittCFlat)) ⊗ₜ[ℤ_[p]] (1 : ℤ_[p] ⧸ span {(p : ℤ_[p]) ^ m}) : _) = y
  rwa [← hmap, e.apply_symm_apply]

private lemma smul_eq_tensorProductMap {ρ : Rep ℤ_[p] Γ} (g : FrobGroup Γ)
    (f : WittVector p CFlat →ₗ[ℤ_[p]] WittVector p CFlat) (hf : ∀ a : WittCFlat, g • a = f a)
    (v : DiagTensor ρ) :
    (g • v : WittVector p CFlat ⊗[ℤ_[p]] ρ) = TensorProduct.map f (ρ.ρ (snd g)) v := by
  induction v using DiagTensor.induction with
  | h_mk a t =>
    exact (congrArg (· ⊗ₜ[ℤ_[p]] (ρ.ρ (snd g) t)) (hf a)).trans (TensorProduct.map_tmul ..).symm
  | h_add x y hx hy => rw [smul_add, hx, hy]; exact (map_add (TensorProduct.map f _) x y).symm

private lemma phi_smul_eq_rTensor
    (d : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))) :
    (φ • d : WittVector p CFlat ⊗[ℤ_[p]] (ℤ_[p] ⧸ span {(p : ℤ_[p]) ^ m})) =
      LinearMap.rTensor (ℤ_[p] ⧸ span {(p : ℤ_[p]) ^ m})
        (frobeniusAlgHom frobenius_algebraMap_zp).toLinearMap d := by
  simpa [LinearMap.rTensor, Module.End.one_eq_id] using smul_eq_tensorProductMap (Γ := Γ) φ _
    (fun a ↦ (phi_smul_wittCFlat a).trans (frobeniusAlgHom_apply ..).symm) d

/-- `φ - 1` is onto `W(C^♭) ⊗ ℤ_p/p^m(1)`, as it is onto `W(C^♭)`. -/
lemma exists_eq_phi_smul_sub
    (d : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))) :
    ∃ e : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ)), d = φ • e - e := by
  obtain ⟨e, he⟩ := surjective_rTensor_frobenius_sub_id frobenius_algebraMap_zp m d
  exact ⟨e, ((congrArg (· - e) (phi_smul_eq_rTensor (Γ := Γ) e)).trans he).symm⟩

/-- If `φ d - d` lies in `W(𝔪^♭) • (1 ⊗ 1)` (`New.Lift.smallPart`), then `d` is a constant `1 ⊗ k`
modulo that submodule. -/
lemma exists_sub_mk_one_mem_smallPart_of_phi_smul_sub_mem
    {d : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))}
    (hd : φ • d - d ∈ smallPart m) :
    ∃ k : (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ) : Type),
      d - DiagTensor.mk 1 k ∈ smallPart m := by
  have hO (z : CFlat) (hz : z ^ p - z ∈ (ValuationRing.valuation OFlat CFlat).integer) := by
    by_contra h
    set w := ValuationRing.valuation OFlat CFlat
    have h1 : 1 < w z := lt_of_not_ge h
    have hlt := map_pow w z p ▸ lt_self_pow₀ h1 (Fact.out : p.Prime).one_lt
    exact (w.map_sub_eq_of_lt_left hlt ▸ h1.trans hlt).not_ge hz
  obtain ⟨c, hc⟩ := exists_sub_one_tmul_intCast_mem_tensorIdealModPow
    hO frobenius_algebraMap_zp (congrArg (· - d) (phi_smul_eq_rTensor d) ▸ mem_smallPart_iff.mp hd)
  exact ⟨c, mem_smallPart_iff.mpr hc⟩

/-- A constant `1 ⊗ k` of `W(C^♭) ⊗ ℤ_p/p^m(1)` lies in `W(𝔪^♭) • (1 ⊗ 1)` (`New.Lift.smallPart`)
only for `k = 0`. -/
lemma eq_zero_of_mk_one_mem_smallPart
    {k : (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ) : Type)}
    (hk : DiagTensor.mk 1 k ∈ smallPart m) : k = 0 := by
  obtain ⟨c, rfl⟩ := mk_surjective k
  have hmk : mk (span {(p : ℤ_[p]) ^ m}) c = ((c.appr m : ℤ) : QuotSpan ((p : ℤ_[p]) ^ m)) := by
    simpa using Ideal.Quotient.eq.mpr (PadicInt.appr_spec m c)
  exact hmk ▸ intCast_eq_zero_of_one_tmul_mem_tensorIdealModPow
    (maximalIdeal.isMaximal _).ne_top (mem_smallPart_iff.mp (hmk ▸ hk))

/-- Let `ρ` be a representation of `Γ` with `g y - y` divisible by `p ^ m` for `g` near `1`, for
each `y`, and `L` a `W(C^♭)`-linear map from `W(C^♭) ⊗ ρ` to `W(C^♭) ⊗ ℤ_p/p^m(1)`. Then for each
`v`, `L (g v - v)` lies in `W(𝔪^♭) • (1 ⊗ 1)` (`New.Lift.smallPart`) for `g` near `1`. -/
lemma eventually_map_smul_sub_mem_smallPart {ρ : Rep ℤ_[p] Γ}
    (h_near : ∀ y : ρ, ∀ᶠ g : GroupOverGp.G in nearOne Γ, ∃ w : ρ, ρ.ρ g y - y = p ^ m • w)
    (L : DiagTensor ρ →ₗ[WittCFlat] DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ)))
    (v : DiagTensor ρ) :
    ∀ᶠ g : GroupOverGp.G in nearOne Γ, L (inr g • v - v) ∈ smallPart m := by
  let σ (g : Γ) := MulSemiringAction.toRingHom (Gp p) CFlat (toGp g)
  exact (eventually_apply_tensorProductMap_sub_mem_tensorIdealModPow σ
    (fun _ ↦ wittVector_map_algebraMap _) (fun g ↦ ρ.ρ g)
    (fun a d ↦ (WittCFlat.eventually_smul_sub_mem_idealModPow a d m).comap _) h_near L v).mono
    fun g hg ↦ mem_smallPart_iff.mpr <| (smul_eq_tensorProductMap (inr g)
      ((σ g).wittVectorMapAlgHom (wittVector_map_algebraMap _)).toLinearMap
      (fun _ ↦ (RingHom.wittVectorMapAlgHom_apply ..).symm) v).symm ▸ hg

end TateTwist

end New.Lift

end
