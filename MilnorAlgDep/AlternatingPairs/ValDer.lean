module

public import MilnorAlgDep.AlternatingPairs.Place
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Logarithmic derivations of valuations and the valuation-or-derivation theorem

This file belongs to the valuation-or-derivation theorem, **not** to the blueprint. The theorem
generalizes Theorem 3.1 of A. Topaz, *Algebraic dependence and Milnor K-theory*,
arXiv:2211.14665 (from prime fields to coefficients in an arbitrary field with `2 ≠ 0`) and Step B
of Blueprint Theorem A; its statement and its proof are new (they are in neither the paper nor the
blueprint). The written proof is `notes/valuation-derivation.md`; this file formalizes its §1,
§2, §6 (R7), §7 and §8.

A *logarithmic derivation of a valuation* (`ValDer K E Ω`, `notes/valuation-derivation.md` §2,
form (Log)) consists of a valuation ring `R` of `K`, a ring homomorphism `τ : R →+* E` whose
kernel is the maximal ideal (a place of `K` with values in `E`), a homomorphism `dlog : Kˣ → Ω`,
and an additive map `δ : R → Ω` with `δ x = τ x • dlog x`. Then `δ` is a derivation along `τ`
(`ValDer.δ_mul`), `dlog` kills the principal units (`ValDer.dlog_eq_zero_of_mem_principalUnitGroup`)
and `δ` kills the maximal ideal (`ValDer.δ_eq_zero_of_mem_nonunits`), so `δ` is a derivation of the
residue field along the embedding induced by `τ`; and `dlog (-1) = 0` (`ValDer.dlog_neg_one`).

Derivations are the case `R = K` (`ValDer.ofDerivation`): `δ` is a derivation of `K` along a field
embedding `τ : K → E` and `dlog = δ / τ`. A valuation is an instance only together with a place: a
valuation ring whose residue field embeds in `E` (the place `τ`), with a character of its value
group as `dlog`, is a `ValDer` with `δ = 0` (`ValDer.ofValuation`). Purely valuative data in general
(for instance `𝔽_p(t)` with the `t`-adic valuation and `E = ℚ`, which has no such place) are the
first alternative of the theorem, which is stated without `ValDer`.

## Main results

* `ValDer.isAlternating`: the `dlog` of a `ValDer` is alternating
  (`notes/valuation-derivation.md` §8).
* `exists_valDer_of_isAlternating`: **the valuation-or-derivation theorem, case (II)**: an
  alternating `Δ` with two non-rigid elements with independent values is the `dlog` of a
  `ValDer` of residual rank `≥ 2`.
* `valuation_or_derivation`: **the valuation-or-derivation theorem**: for `2 ≠ 0` in `E`, every
  alternating `Δ : Kˣ → Ω` either maps the units of a valuation ring whose principal units it
  kills into a line, or is the `dlog` of a `ValDer` of residual rank `≥ 2`; and
  `not_valuation_and_derivation`: not both. The case distinction is decided by the non-rigid
  elements (`forall_isNonrigid_mem_span_or_transverseNonrigid`).
* `isAlternating_iff_valuation_or_valDer`: the equivalence form
  (`notes/valuation-derivation.md` §1).
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

open Submodule

variable {K E Ω : Type*} [Field K] [Field E] [AddCommGroup Ω] [Module E Ω]

/-! ### Units and non-units of a valuation ring -/

lemma mem_of_mem_unitGroup {R : ValuationSubring K} {u : Kˣ} (hu : u ∈ R.unitGroup) :
    (u : K) ∈ R :=
  (R.valuation_le_one_iff _).1 ((ValuationSubring.mem_unitGroup_iff _ _).1 hu).le

lemma notMem_nonunits_of_mem_unitGroup {R : ValuationSubring K} {u : Kˣ}
    (hu : u ∈ R.unitGroup) : (u : K) ∉ R.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, not_lt]
  exact ((ValuationSubring.mem_unitGroup_iff _ _).1 hu).ge

lemma mem_unitGroup_of_mem_of_notMem_nonunits {R : ValuationSubring K} {u : Kˣ}
    (h₁ : (u : K) ∈ R) (h₂ : (u : K) ∉ R.nonunits) : u ∈ R.unitGroup := by
  rw [ValuationSubring.mem_nonunits_iff, not_lt] at h₂
  exact le_antisymm ((R.valuation_le_one_iff _).2 h₁) h₂

lemma mem_nonunits_of_mem_principalUnitGroup {R : ValuationSubring K} {u : Kˣ}
    (hu : u ∈ R.principalUnitGroup) : (u : K) - 1 ∈ R.nonunits :=
  (R.mem_nonunits_iff).2 hu

/-! ### Derivations along a place are additive -/

/-- A function `f : R → Ω` on a valuation ring which satisfies the Leibniz rule along a ring
homomorphism `τ : R →+* E`, `f (1 - x) = -f x` and `f (-x) = -f x` is additive. The proof writes
`x + y = y (1 - (-x / y))` when `x / y ∈ R` (as in `MilnorAlgDep.StepBData.δ_add`); otherwise
`y / x ∈ R`. -/
theorem map_add_of_leibniz {R : ValuationSubring K} (τ : R →+* E) (f : R → Ω)
    (hmul : ∀ x y, f (x * y) = τ x • f y + τ y • f x) (hsub : ∀ x, f (1 - x) = -f x)
    (hneg : ∀ x, f (-x) = -f x) (x y : R) : f (x + y) = f x + f y := by
  have h0 : f 0 = 0 := by simpa using hmul 0 0
  have key (x y : R) (hy : (y : K) ≠ 0) (hq : (x : K) * (y : K)⁻¹ ∈ R) :
      f (x + y) = f x + f y := by
    set q : R := ⟨(x : K) * (y : K)⁻¹, hq⟩
    have hx : x = q * y := Subtype.ext (by simp [q, hy])
    have hxy : x + y = y * (1 - -q) := by rw [hx]; ring
    rw [hxy, hmul, hsub, hneg, neg_neg, hx, hmul, map_sub, map_one, map_neg]
    module
  rcases eq_or_ne (y : K) 0 with hy | hy
  · rw [show y = 0 from Subtype.ext hy, add_zero, h0, add_zero]
  rcases eq_or_ne (x : K) 0 with hx | hx
  · rw [show x = 0 from Subtype.ext hx, zero_add, h0, zero_add]
  rcases R.mem_or_inv_mem ((x : K) * (y : K)⁻¹) with h | h
  · exact key x y hy h
  · rw [mul_inv, inv_inv, mul_comm] at h
    rw [add_comm, key y x hx h, add_comm]

/-! ### The structure -/

/-- A **logarithmic derivation of a valuation** (`notes/valuation-derivation.md` §2, form (Log);
the unified notion of valuation and derivation of the valuation-or-derivation theorem): a
valuation ring `R` of `K`, a
ring homomorphism `τ : R →+* E` whose kernel is the maximal ideal of `R` (a place of `K` with
values in `E`), a homomorphism `dlog : Kˣ → Ω`, and an additive map `δ : R → Ω` with
`δ x = τ x • dlog x` (`dlog 0 = 0`). Then `δ` is a derivation along `τ` vanishing on the maximal
ideal (`δ_mul`, `δ_eq_zero_of_mem_nonunits`) and `dlog` kills `1 + 𝔪_R`
(`dlog_eq_zero_of_mem_principalUnitGroup`). -/
structure ValDer (K E Ω : Type*) [Field K] [Field E] [AddCommGroup Ω] [Module E Ω] where
  /-- The valuation ring. -/
  R : ValuationSubring K
  /-- The place: a ring homomorphism to `E` with kernel the maximal ideal. -/
  τ : R →+* E
  ker_τ : ∀ x : R, τ x = 0 ↔ (x : K) ∈ R.nonunits
  /-- The logarithmic derivative. -/
  dlog : Additive Kˣ →+ Ω
  /-- The derivation. -/
  δ : R →+ Ω
  δ_eq : ∀ x : R, δ x = τ x • toFun dlog (x : K)

namespace ValDer

variable (D : ValDer K E Ω)

lemma τ_ne_zero_of_mem_unitGroup {u : Kˣ} (hu : u ∈ D.R.unitGroup) :
    D.τ ⟨u, mem_of_mem_unitGroup hu⟩ ≠ 0 := fun h ↦
  notMem_nonunits_of_mem_unitGroup hu ((D.ker_τ _).1 h)

lemma δ_unit {u : Kˣ} (hu : u ∈ D.R.unitGroup) :
    D.δ ⟨u, mem_of_mem_unitGroup hu⟩ = D.τ ⟨u, mem_of_mem_unitGroup hu⟩ • D.dlog (.ofMul u) := by
  rw [D.δ_eq, toFun_coe]

@[simp]
lemma δ_one : D.δ 1 = 0 := by
  rw [D.δ_eq, map_one, one_smul, OneMemClass.coe_one, toFun_one]

/-- The Leibniz rule: `δ` is a derivation along `τ`. -/
theorem δ_mul (x y : D.R) : D.δ (x * y) = D.τ x • D.δ y + D.τ y • D.δ x := by
  rcases eq_or_ne (x : K) 0 with hx | hx
  · rw [show x = 0 from Subtype.ext hx]
    simp
  rcases eq_or_ne (y : K) 0 with hy | hy
  · rw [show y = 0 from Subtype.ext hy]
    simp
  rw [D.δ_eq, D.δ_eq, D.δ_eq, map_mul, MulMemClass.coe_mul, toFun_mul _ hx hy]
  module

/-- `δ` vanishes on the maximal ideal. -/
theorem δ_eq_zero_of_mem_nonunits (x : D.R) (hx : (x : K) ∈ D.R.nonunits) : D.δ x = 0 := by
  rw [D.δ_eq, (D.ker_τ x).2 hx, zero_smul]

/-- `dlog` kills the principal units `1 + 𝔪_R`. -/
theorem dlog_eq_zero_of_mem_principalUnitGroup {u : Kˣ} (hu : u ∈ D.R.principalUnitGroup) :
    D.dlog (.ofMul u) = 0 := by
  have hm := mem_nonunits_of_mem_principalUnitGroup hu
  set m : D.R := ⟨(u : K) - 1, D.R.nonunits_subset hm⟩
  have hu' : (u : K) ∈ D.R := by
    rw [show (u : K) = ((u : K) - 1) + 1 by ring]
    exact add_mem m.property (one_mem D.R)
  set v : D.R := ⟨u, hu'⟩
  have hvm : v = 1 + m := Subtype.ext (by simp [v, m])
  have hτm : D.τ m = 0 := (D.ker_τ m).2 hm
  have hδ : D.δ v = 0 := by
    rw [hvm, map_add, D.δ_one, D.δ_eq_zero_of_mem_nonunits m hm, add_zero]
  rw [D.δ_eq, hvm, map_add, map_one, hτm, add_zero, one_smul, ← hvm] at hδ
  simpa [v] using hδ

/-- `δ (1 - x) = -δ x`. -/
lemma δ_one_sub (x : D.R) : D.δ (1 - x) = -D.δ x := by
  rw [map_sub, δ_one, zero_sub]

/-- `dlog (-1) = 0` for every logarithmic derivation of a valuation, with no hypothesis on `E`
(`notes/valuation-derivation.md` §2): `δ (-1) = -δ 1 = 0` and
`δ (-1) = τ (-1) • dlog (-1) = -dlog (-1)`. -/
theorem dlog_neg_one : D.dlog (.ofMul (-1)) = 0 := by
  have hm : ((-1 : D.R) : K) = ((-1 : Kˣ) : K) := by simp
  have h1 : D.δ (-1) = -D.δ 1 := map_neg _ _
  rw [D.δ_one, neg_zero, D.δ_eq, map_neg, map_one, hm, toFun_coe, neg_one_smul,
    neg_eq_zero] at h1
  exact h1

/-- The **residual rank is at least two**: two units of `R` have linearly independent
logarithmic derivatives. -/
def ResidualRankTwo : Prop :=
  ∃ x ∈ D.R.unitGroup, ∃ y ∈ D.R.unitGroup,
    LinearIndependent E ![D.dlog (.ofMul x), D.dlog (.ofMul y)]

/-- **Converse of the valuation-or-derivation theorem** (`notes/valuation-derivation.md` §8): the
`dlog` of a logarithmic derivation of a valuation is alternating: `dlog x`, `dlog (1 - x)` are
linearly dependent. For units `x, 1 - x` of `R` this is
`τ x • dlog x + τ (1 - x) • dlog (1 - x) = δ 1 = 0`;
otherwise it is the ultrametric case distinction of the map form. -/
theorem isAlternating : IsAlternating E D.dlog := by
  have hneg := D.dlog_neg_one
  intro x y hxy hlin
  rcases principalUnitGroup_or_of_add_eq_one D.R hxy with h | h | h | ⟨hx, hy⟩
  · exact hlin.ne_zero 1 (by simpa using D.dlog_eq_zero_of_mem_principalUnitGroup h)
  · exact hlin.ne_zero 0 (by simpa using D.dlog_eq_zero_of_mem_principalUnitGroup h)
  · have e : D.dlog (.ofMul y) = D.dlog (.ofMul x) := by
      have := D.dlog_eq_zero_of_mem_principalUnitGroup h
      rw [ofMul_mul, map_add, ofMul_inv, map_neg, ← neg_one_mul, ofMul_mul, map_add, hneg,
        zero_add, neg_add_eq_zero] at this
      exact this.symm
    rw [e] at hlin
    exact not_linearIndependent_of_mem_span_singleton (mem_span_singleton_self _)
      (mem_span_singleton_self _) hlin
  · set x' : D.R := ⟨x, mem_of_mem_unitGroup hx⟩
    set y' : D.R := ⟨y, mem_of_mem_unitGroup hy⟩
    have hsum : x' + y' = 1 := Subtype.ext (by simpa using hxy)
    have h := congrArg D.δ hsum
    rw [map_add, D.δ_one, D.δ_unit hx, D.δ_unit hy] at h
    exact D.τ_ne_zero_of_mem_unitGroup hx (LinearIndependent.pair_iff.1 hlin _ _ h).1

/-- A unit `u` of `R` with `dlog u ≠ 0` is non-rigid (`notes/valuation-derivation.md` §7):
`dlog (1 + u)` is
`τ u / (1 + τ u)` times `dlog u`, a factor `≠ 0, 1`. -/
theorem isNonrigid_of_mem_unitGroup {u : Kˣ} (hu : u ∈ D.R.unitGroup)
    (h : D.dlog (.ofMul u) ≠ 0) : IsNonrigid D.dlog u := by
  have hneg := D.dlog_neg_one
  refine ⟨h, fun y hy ↦ ?_⟩
  set u' : D.R := ⟨u, mem_of_mem_unitGroup hu⟩
  have hyR : (y : K) ∈ D.R := by
    rw [hy]
    exact add_mem (one_mem _) u'.property
  set y' : D.R := ⟨y, hyR⟩
  have hyu : y' = 1 + u' := Subtype.ext (by simp [y', u', hy])
  have hτu := D.τ_ne_zero_of_mem_unitGroup hu
  -- `τ (1 + u) ≠ 0`: otherwise `-u ∈ 1 + 𝔪`
  have hτy : D.τ y' ≠ 0 := by
    intro h0
    have hy0 := (D.ker_τ y').1 h0
    have hp : -u ∈ D.R.principalUnitGroup := by
      rw [ValuationSubring.mem_principalUnitGroup_iff, ← ValuationSubring.mem_nonunits_iff]
      have : ((-u : Kˣ) : K) - 1 = -(y : K) := by rw [Units.val_neg, hy]; ring
      rw [this]
      exact neg_mem hy0
    have := D.dlog_eq_zero_of_mem_principalUnitGroup hp
    rw [← neg_one_mul, ofMul_mul, map_add, hneg, zero_add] at this
    exact h this
  -- `τ (1 + u) • dlog (1 + u) = τ u • dlog u`
  have hδ : D.τ y' • D.dlog (.ofMul y) = D.τ u' • D.dlog (.ofMul u) := by
    have := congrArg D.δ hyu
    rw [map_add, D.δ_one, zero_add, D.δ_eq, D.δ_eq, toFun_coe, toFun_coe] at this
    exact this
  have hτyu : D.τ y' = 1 + D.τ u' := by rw [hyu, map_add, map_one]
  have hval : D.dlog (.ofMul y) = (D.τ u' / D.τ y') • D.dlog (.ofMul u) := by
    rw [div_eq_inv_mul, mul_smul, ← hδ, smul_smul, inv_mul_cancel₀ hτy, one_smul]
  refine ⟨?_, ?_⟩
  · rw [hval]
    exact smul_ne_zero (div_ne_zero hτu hτy) h
  · rw [hval]
    intro e
    have : (D.τ u' / D.τ y' - 1) • D.dlog (.ofMul u) = 0 := by rw [sub_smul, e, one_smul, sub_self]
    have h1 := (smul_eq_zero.1 this).resolve_right h
    rw [sub_eq_zero, div_eq_one_iff_eq hτy, hτyu] at h1
    exact one_ne_zero (by linear_combination -h1)

/-- The two cases of the valuation-or-derivation theorem exclude each other
(`notes/valuation-derivation.md` §7): if the images of the non-rigid elements lie on a line, the
residual rank is `≤ 1`. -/
theorem not_residualRankTwo_of_forall_mem_span (w : Ω)
    (hw : ∀ x : Kˣ, IsNonrigid D.dlog x → D.dlog (.ofMul x) ∈ E ∙ w) : ¬ D.ResidualRankTwo := by
  rintro ⟨x, hx, y, hy, hlin⟩
  exact not_linearIndependent_of_mem_span_singleton
    (hw x (D.isNonrigid_of_mem_unitGroup hx (hlin.ne_zero 0)))
    (hw y (D.isNonrigid_of_mem_unitGroup hy (by simpa using hlin.ne_zero 1))) hlin

end ValDer

/-! ### The main theorem -/

/-- **The valuation-or-derivation theorem, case (II)** (`notes/valuation-derivation.md` §1 and
§4–§6; generalizes Theorem 3.1 of arXiv:2211.14665 and Step B of Blueprint Theorem A): let `E` be
a field with `2 ≠ 0` and `Δ : Kˣ → Ω` a homomorphism into an `E`-vector space such that `Δ x`,
`Δ (1 - x)` are linearly dependent for all `x`. If two non-rigid elements have linearly
independent images, then `Δ` is the logarithmic derivative of a logarithmic derivation of a
valuation of residual rank `≥ 2`: there are a valuation ring `R` with `Δ (1 + 𝔪_R) = 0`, a place
`τ : R →+* E` with kernel `𝔪_R`, and `δ x = τ x • Δ x` is additive (a derivation along `τ`). -/
theorem exists_valDer_of_isAlternating (h2 : (2 : E) ≠ 0) {Δ : Additive Kˣ →+ Ω}
    (hΔ : IsAlternating E Δ) (hII : TransverseNonrigid E Δ) :
    ∃ D : ValDer K E Ω, D.dlog = Δ ∧ D.ResidualRankTwo := by
  obtain ⟨R, τ, hker, -, hmult, x, y, hx, hy, hlin⟩ := exists_ringHom_of_isAlternating h2 hΔ hII
  have hneg := map_neg_one_eq_zero h2 Δ
  set f : R → Ω := fun x ↦ τ x • toFun Δ (x : K) with hf
  have hmul (x y : R) : f (x * y) = τ x • f y + τ y • f x := by
    rcases eq_or_ne (x : K) 0 with hx | hx
    · rw [show x = 0 from Subtype.ext hx]
      simp [hf]
    rcases eq_or_ne (y : K) 0 with hy | hy
    · rw [show y = 0 from Subtype.ext hy]
      simp [hf]
    simp only [hf, map_mul, MulMemClass.coe_mul, toFun_mul _ hx hy]
    module
  have hsub (x : R) : f (1 - x) = -f x := by
    simp only [hf, map_sub, map_one, AddSubgroupClass.coe_sub, OneMemClass.coe_one]
    rw [← hmult x]
    module
  have hneg' (x : R) : f (-x) = -f x := by
    simp only [hf, map_neg, NegMemClass.coe_neg, toFun_neg Δ hneg, neg_smul]
  let δ : R →+ Ω :=
    { toFun := f
      map_zero' := by simp [hf]
      map_add' := map_add_of_leibniz τ f hmul hsub hneg' }
  exact ⟨⟨R, τ, hker, Δ, δ, fun _ ↦ rfl⟩, rfl, x, hx, y, hy, hlin⟩

/-- The case distinction of the valuation-or-derivation theorem: either the images of all
non-rigid elements lie on one line (case (I)), or two non-rigid elements have linearly
independent images (case (II)). -/
theorem forall_isNonrigid_mem_span_or_transverseNonrigid (Δ : Additive Kˣ →+ Ω) :
    (∃ w : Ω, ∀ x : Kˣ, IsNonrigid Δ x → Δ (.ofMul x) ∈ E ∙ w) ∨ TransverseNonrigid E Δ := by
  by_cases h : ∃ x₀ : Kˣ, IsNonrigid Δ x₀
  · obtain ⟨x₀, hx₀⟩ := h
    by_cases h' : ∀ x : Kˣ, IsNonrigid Δ x → Δ (.ofMul x) ∈ E ∙ Δ (.ofMul x₀)
    · exact Or.inl ⟨_, h'⟩
    · push Not at h'
      obtain ⟨y, hy, hy'⟩ := h'
      refine Or.inr ⟨x₀, y, hx₀, hy, (LinearIndependent.pair_iff' hx₀.1).2 fun c hc ↦ hy' ?_⟩
      rw [← hc]
      exact smul_mem _ _ (mem_span_singleton_self _)
  · push Not at h
    exact Or.inl ⟨0, fun x hx ↦ absurd hx (h x)⟩

/-- The two cases of the valuation-or-derivation theorem exclude each other. -/
theorem not_forall_isNonrigid_mem_span_and_transverseNonrigid (Δ : Additive Kˣ →+ Ω) :
    ¬ ((∃ w : Ω, ∀ x : Kˣ, IsNonrigid Δ x → Δ (.ofMul x) ∈ E ∙ w) ∧ TransverseNonrigid E Δ) := by
  rintro ⟨⟨w, hw⟩, x, y, hx, hy, hlin⟩
  exact not_linearIndependent_of_mem_span_singleton (hw x hx) (hw y hy) hlin

/-- **The valuation-or-derivation theorem** (`notes/valuation-derivation.md` §1; new; generalizes
Theorem 3.1 of
arXiv:2211.14665, which needs the Key Claim, and Step B of Blueprint Theorem A): let `E` be a
field with `2 ≠ 0` and `Δ : Kˣ → Ω` a homomorphism into an `E`-vector space such that `Δ x`,
`Δ (1 - x)` are linearly dependent for all `x`. Then

* (I) either there is a valuation ring `R` of `K` such that `Δ` kills `1 + 𝔪_R` and maps `Rˣ`
  into a line (this happens iff the images of the non-rigid elements lie on a line,
  `exists_valuationSubring_of_forall_isNonrigid_mem_span`),
* (II) or `Δ` is the `dlog` of a logarithmic derivation of a valuation of residual rank `≥ 2`
  (this happens iff two non-rigid elements have independent images,
  `exists_valDer_of_isAlternating`),

and not both (`not_valuation_and_derivation`, which needs no hypothesis on `E`). -/
theorem valuation_or_derivation (h2 : (2 : E) ≠ 0) {Δ : Additive Kˣ →+ Ω}
    (hΔ : IsAlternating E Δ) :
    (∃ R : ValuationSubring K, (∀ u ∈ R.principalUnitGroup, Δ (.ofMul u) = 0) ∧
        ∃ w : Ω, ∀ u ∈ R.unitGroup, Δ (.ofMul u) ∈ E ∙ w) ∨
      ∃ D : ValDer K E Ω, D.dlog = Δ ∧ D.ResidualRankTwo := by
  rcases forall_isNonrigid_mem_span_or_transverseNonrigid (E := E) Δ with ⟨w, hw⟩ | hII
  · obtain ⟨R, h1, hU⟩ := exists_valuationSubring_of_forall_isNonrigid_mem_span h2 Δ w hw
    exact Or.inl ⟨R, h1, w, hU⟩
  · exact Or.inr (exists_valDer_of_isAlternating h2 hΔ hII)

/-- The two conclusions of the valuation-or-derivation theorem exclude each other, for every
coefficient field (`notes/valuation-derivation.md` §7): the units of a
`ValDer` of residual rank `≥ 2` with independent images are non-rigid, hence units of every
valuation ring whose principal units are killed (`IsNonrigid.mem_unitGroup`). -/
theorem not_valuation_and_derivation {Δ : Additive Kˣ →+ Ω} :
    ¬ ((∃ R : ValuationSubring K, (∀ u ∈ R.principalUnitGroup, Δ (.ofMul u) = 0) ∧
        ∃ w : Ω, ∀ u ∈ R.unitGroup, Δ (.ofMul u) ∈ E ∙ w) ∧
      ∃ D : ValDer K E Ω, D.dlog = Δ ∧ D.ResidualRankTwo) := by
  rintro ⟨⟨R, h1, w, hU⟩, D, rfl, hD⟩
  exact D.not_residualRankTwo_of_forall_mem_span w (fun x hx ↦ hU x (hx.mem_unitGroup R h1)) hD

/-- **The valuation-or-derivation theorem, equivalence form** (`notes/valuation-derivation.md`
§1): for a
field `E` with `2 ≠ 0`, a homomorphism `Δ : Kˣ → Ω` is alternating iff it maps the units of some
valuation ring whose principal units it kills into a line, or it is the `dlog` of a logarithmic
derivation of a valuation. -/
theorem isAlternating_iff_valuation_or_valDer (h2 : (2 : E) ≠ 0) (Δ : Additive Kˣ →+ Ω) :
    IsAlternating E Δ ↔
      (∃ R : ValuationSubring K, (∀ u ∈ R.principalUnitGroup, Δ (.ofMul u) = 0) ∧
        ∃ w : Ω, ∀ u ∈ R.unitGroup, Δ (.ofMul u) ∈ E ∙ w) ∨
      ∃ D : ValDer K E Ω, D.dlog = Δ := by
  refine ⟨fun hΔ ↦ (valuation_or_derivation h2 hΔ).imp_right fun ⟨D, hD, _⟩ ↦ ⟨D, hD⟩, ?_⟩
  rintro (⟨R, h1, w, hU⟩ | ⟨D, rfl⟩)
  · exact isAlternating_of_valuationSubring (map_neg_one_eq_zero h2 Δ) R h1 w hU
  · exact D.isAlternating

end MilnorAlgDep.AlternatingPairs
