module

public import MilnorAlgDep.AlternatingPairs.ValDerUnique
public import MilnorAlgDep.Kronecker.NoGo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Valuations, derivations and Step B as logarithmic derivations of valuations

This file belongs to the valuation-or-derivation theorem (generalizing Theorem 3.1 of
A. Topaz, *Algebraic dependence and Milnor K-theory*, arXiv:2211.14665, and Step B of Blueprint
Theorem A), **not** to the blueprint. It formalizes the examples of §2 of
`notes/valuation-derivation.md` (derivations, valuations with a place) and the specialization of
the theorem to the blueprint's Step B.

## Main results

* `ValDer.ofDerivation`: a derivation `δ : K → Ω` along a field embedding `τ : K → E` is a
  logarithmic derivation of the trivial valuation (`R = ⊤`, `dlog = δ / τ`).
* `ValDer.ofValuation`: a valuation ring `R` whose residue field embeds in `E` (a place
  `τ : R →+* E`), with a homomorphism `χ : Kˣ → Ω` trivial on `Rˣ` (a homomorphism of the value
  group), is a logarithmic derivation with `δ = 0`. Without a place there is no `ValDer`; purely
  valuative data in general are the first alternative of the valuation-or-derivation theorem.
* `ValDer.ofStepBData`: the data of the blueprint's abstract Step B give a logarithmic
  derivation of the trivial valuation (through `MilnorAlgDep.StepBData.δ`, `Kronecker/NoGo.lean`).
* `ValDer.eq_top_of_forall`: if `dlog x = 0 ↔ dlog (1 - x) = 0` for all `x` (hypothesis (H1) of
  Step B) and the residual rank is `≥ 2`, the valuation ring is trivial.
* `exists_ringHom_of_stepB`: Blueprint Proposition 6.9 (`StepBData.exists_ringHom`) for `2 ≠ 0`,
  re-proved from the valuation-or-derivation theorem.
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

open Submodule

variable {K E Ω : Type*} [Field K] [Field E] [AddCommGroup Ω] [Module E Ω]

lemma mem_nonunits_top_iff {x : K} : x ∈ (⊤ : ValuationSubring K).nonunits ↔ x = 0 := by
  rw [ValuationSubring.mem_nonunits_iff_or]
  simp [ValuationSubring.mem_top]

namespace ValDer

/-! ### Derivations -/

/-- **A derivation is a logarithmic derivation of the trivial valuation**
(`notes/valuation-derivation.md` §2): if
`τ : K →+* E` is a field embedding and `δ : K → Ω` is additive with
`δ (x y) = τ x • δ y + τ y • δ x`, then `R = K`, `τ`, `dlog x = τ x⁻¹ • δ x` and `δ` form a
`ValDer`. -/
noncomputable def ofDerivation (τ : K →+* E) (δ : K →+ Ω)
    (hδ : ∀ x y, δ (x * y) = τ x • δ y + τ y • δ x) : ValDer K E Ω where
  R := ⊤
  τ := τ.comp (⊤ : ValuationSubring K).subtype
  ker_τ x := by
    rw [mem_nonunits_top_iff, RingHom.comp_apply, map_eq_zero]
    rfl
  dlog :=
    { toFun := fun x ↦ (τ x.toMul)⁻¹ • δ x.toMul
      map_zero' := by
        simp only [toMul_zero, Units.val_one, map_one, inv_one, one_smul]
        simpa using hδ 1 1
      map_add' := fun x y ↦ by
        have hx := (map_ne_zero τ).2 x.toMul.ne_zero
        have hy := (map_ne_zero τ).2 y.toMul.ne_zero
        simp only [toMul_add, Units.val_mul, map_mul, hδ, smul_add, smul_smul]
        rw [show (τ x.toMul * τ y.toMul)⁻¹ * τ x.toMul = (τ y.toMul)⁻¹ by field_simp,
          show (τ x.toMul * τ y.toMul)⁻¹ * τ y.toMul = (τ x.toMul)⁻¹ by field_simp, add_comm] }
  δ := δ.comp (⊤ : ValuationSubring K).subtype.toAddMonoidHom
  δ_eq x := by
    rcases eq_or_ne (x : K) 0 with hx | hx
    · have : x = 0 := Subtype.ext hx
      subst this
      simp
    · rw [toFun_of_ne_zero _ hx]
      change δ (x : K) = τ x • ((τ x)⁻¹ • δ x)
      rw [smul_smul, mul_inv_cancel₀ ((map_ne_zero τ).2 hx), one_smul]

lemma ofDerivation_R (τ : K →+* E) (δ : K →+ Ω) (hδ : ∀ x y, δ (x * y) = τ x • δ y + τ y • δ x) :
    (ofDerivation τ δ hδ).R = ⊤ := rfl

lemma ofDerivation_dlog (τ : K →+* E) (δ : K →+ Ω)
    (hδ : ∀ x y, δ (x * y) = τ x • δ y + τ y • δ x) (x : Kˣ) :
    (ofDerivation τ δ hδ).dlog (.ofMul x) = (τ x)⁻¹ • δ x := rfl

/-! ### Valuations -/

/-- **A valuation with a place is a logarithmic derivation with `δ = 0`**
(`notes/valuation-derivation.md` §2): a valuation ring `R` with a place `τ : R →+* E` (a ring
homomorphism with kernel the maximal ideal, i.e. an embedding of the residue field in `E`) and a
homomorphism `χ : Kˣ → Ω` which is trivial on `Rˣ`, i.e. a homomorphism of the value group, form a
`ValDer` with `δ = 0` and `dlog = χ`. (A valuation whose residue field does not embed in `E`, for
instance `𝔽_p(t)` with the `t`-adic valuation and `E = ℚ`, gives no `ValDer`.) -/
noncomputable def ofValuation (R : ValuationSubring K) (τ : R →+* E)
    (hτ : ∀ x : R, τ x = 0 ↔ (x : K) ∈ R.nonunits) (χ : Additive Kˣ →+ Ω)
    (hχ : ∀ u ∈ R.unitGroup, χ (.ofMul u) = 0) : ValDer K E Ω where
  R := R
  τ := τ
  ker_τ := hτ
  dlog := χ
  δ := 0
  δ_eq x := by
    rw [AddMonoidHom.zero_apply, eq_comm]
    by_cases h : τ x = 0
    · rw [h, zero_smul]
    · have hx : (x : K) ≠ 0 := fun h0 ↦ h ((hτ x).2 (by rw [h0]; exact zero_mem _))
      rw [toFun_of_ne_zero _ hx, hχ _ (mem_unitGroup_of_mem_of_notMem_nonunits x.property
        (fun hn ↦ h ((hτ x).2 hn))), smul_zero]

lemma ofValuation_δ (R : ValuationSubring K) (τ : R →+* E)
    (hτ : ∀ x : R, τ x = 0 ↔ (x : K) ∈ R.nonunits) (χ : Additive Kˣ →+ Ω)
    (hχ : ∀ u ∈ R.unitGroup, χ (.ofMul u) = 0) : (ofValuation R τ hτ χ hχ).δ = 0 := rfl

lemma ofValuation_dlog (R : ValuationSubring K) (τ : R →+* E)
    (hτ : ∀ x : R, τ x = 0 ↔ (x : K) ∈ R.nonunits) (χ : Additive Kˣ →+ Ω)
    (hχ : ∀ u ∈ R.unitGroup, χ (.ofMul u) = 0) : (ofValuation R τ hτ χ hχ).dlog = χ := rfl

/-! ### Step B -/

/-- **The abstract Step B of the blueprint as a logarithmic derivation of the trivial valuation**:
the ring homomorphism `τ` of Blueprint Proposition 6.9 (`StepBData.τ`) and the derivation
`StepBData.δ` of `Kronecker/NoGo.lean` (notes Proposition 3.1) form a `ValDer` with `R = ⊤` and
`dlog = Δ`. -/
noncomputable def ofStepBData (D : StepBData K E Ω) : ValDer K E Ω :=
  ofDerivation D.τ D.δHom D.δ_mul

lemma ofStepBData_dlog (D : StepBData K E Ω) (x : Kˣ) :
    (ofStepBData D).dlog (.ofMul x) = D.Δ x := by
  change (D.τ x)⁻¹ • (D.τ x • D.Δ x) = D.Δ x
  rw [smul_smul, inv_mul_cancel₀ ((map_ne_zero D.τ).2 x.ne_zero), one_smul]

/-- **Trivial valuation ring under (H1)**: if `dlog x = 0 ↔ dlog (1 - x) = 0` for
every `x ≠ 0, 1` (hypothesis (H1) of Step B) and `D` has residual rank `≥ 2`, then `R = K`. -/
theorem eq_top_of_forall (D : ValDer K E Ω) (hD : D.ResidualRankTwo)
    (h1 : ∀ (x : Kˣ) (hx : (1 : K) - x ≠ 0),
      D.dlog (.ofMul x) = 0 ↔ D.dlog (.ofMul (Units.mk0 _ hx)) = 0) : D.R = ⊤ := by
  -- every non-zero element of the maximal ideal has `dlog = 0`
  have hm (m : Kˣ) (hm : (m : K) ∈ D.R.nonunits) : D.dlog (.ofMul m) = 0 := by
    have hv : D.R.valuation (m : K) < 1 := (D.R.mem_nonunits_iff).1 hm
    have h1m : (1 : K) - m ≠ 0 := by
      intro h
      rw [show (m : K) = 1 by linear_combination -h, map_one] at hv
      exact lt_irrefl _ hv
    refine (h1 m h1m).2 (D.dlog_eq_zero_of_mem_principalUnitGroup ?_)
    rw [ValuationSubring.mem_principalUnitGroup_iff, Units.val_mk0, sub_sub_cancel_left,
      Valuation.map_neg]
    exact hv
  obtain ⟨y, hyU, _, _, hlin⟩ := hD
  have hdy : D.dlog (.ofMul y) ≠ 0 := hlin.ne_zero 0
  refine top_unique fun x _ ↦ ?_
  by_contra hx
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ zero_mem _)
  -- `x⁻¹ ∈ 𝔪_R`, hence `x⁻¹ y ∈ 𝔪_R`
  have hinv : x⁻¹ ∈ D.R.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_or, inv_inv]
    exact Or.inr hx
  set m : Kˣ := Units.mk0 x⁻¹ (inv_ne_zero hx0)
  have hmy : ((m * y : Kˣ) : K) ∈ D.R.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff, Units.val_mul, map_mul,
      (ValuationSubring.mem_unitGroup_iff _ _).1 hyU, mul_one]
    exact (D.R.mem_nonunits_iff).1 hinv
  have := hm (m * y) hmy
  rw [ofMul_mul, map_add, hm m hinv, zero_add] at this
  exact hdy this

end ValDer

/-- **Blueprint Proposition 6.9 re-proved from the valuation-or-derivation theorem** (compare
`MilnorAlgDep.exists_ringHom_of_addMonoidHom`, which needs no `2 ≠ 0`): let `F` be a field with
`2 ≠ 0` and `f : Kˣ → Ω` a homomorphism satisfying (H1) `f x = 0 ↔ f (1 - x) = 0`, (H2)
`f (1 - x) ∈ F ∙ f x` if `f x ≠ 0`, and (H3) for any three vectors some `f z` avoids the three
lines. Then there is a ring homomorphism `τ : K →+* F` with `(τ x - 1) • f (1 - x) = τ x • f x`
whenever `f x ≠ 0`. Under (H1) every `x` with `f x ≠ 0` is non-rigid, (H3) gives case (II), and (H1)
forces the valuation ring to be `K`. -/
theorem exists_ringHom_of_stepB {F : Type*} [Field F] [Module F Ω] (h2 : (2 : F) ≠ 0)
    (f : Additive Kˣ →+ Ω)
    (h1 : ∀ (x : Kˣ) (hx : (1 : K) - x ≠ 0),
      f (.ofMul x) = 0 ↔ f (.ofMul (Units.mk0 (1 - x) hx)) = 0)
    (h2' : ∀ (x : Kˣ) (hx : (1 : K) - x ≠ 0),
      f (.ofMul x) ≠ 0 → f (.ofMul (Units.mk0 (1 - x) hx)) ∈ F ∙ f (.ofMul x))
    (h3 : ∀ v₁ v₂ v₃ : Ω, ∃ z : Kˣ,
      f (.ofMul z) ∉ F ∙ v₁ ∧ f (.ofMul z) ∉ F ∙ v₂ ∧ f (.ofMul z) ∉ F ∙ v₃) :
    ∃ τ : K →+* F, ∀ (x : Kˣ) (hx : (1 : K) - x ≠ 0), f (.ofMul x) ≠ 0 →
      (τ x - 1) • f (.ofMul (Units.mk0 (1 - x) hx)) = τ x • f (.ofMul x) := by
  have hneg := map_neg_one_eq_zero h2 f
  -- `f` is alternating
  have hf : IsAlternating F f := by
    intro x y hxy hlin
    have h1x : (1 : K) - x ≠ 0 := by rw [← hxy, add_sub_cancel_left]; exact y.ne_zero
    have hy : y = Units.mk0 (1 - (x : K)) h1x := Units.ext (by simp [← hxy])
    by_cases hx : f (.ofMul x) = 0
    · exact hlin.ne_zero 0 (by simpa using hx)
    · rw [hy] at hlin
      exact not_linearIndependent_of_mem_span_singleton (mem_span_singleton_self _)
        (h2' x h1x hx) hlin
  -- every `x` with `f x ≠ 0` is non-rigid
  have hnr (x : Kˣ) (hx : f (.ofMul x) ≠ 0) : IsNonrigid f x := by
    have hfneg (u : Kˣ) : f (.ofMul (-u)) = f (.ofMul u) := by
      rw [← neg_one_mul, ofMul_mul, map_add, hneg, zero_add]
    refine ⟨hx, fun y hy ↦ ⟨fun hy0 ↦ ?_, fun hyx ↦ ?_⟩⟩
    · have hne : (1 : K) - (-x : Kˣ) ≠ 0 := by
        rw [Units.val_neg, sub_neg_eq_add, ← hy]
        exact y.ne_zero
      have : Units.mk0 _ hne = y := Units.ext (by simp [hy])
      have := (h1 (-x) hne).2 (by rw [this]; exact hy0)
      rw [hfneg] at this
      exact hx this
    · -- `f (1 + 1 / x) = 0`, hence `f (-1 / x) = 0`
      have hne : (1 : K) - (-x⁻¹ : Kˣ) ≠ 0 := by
        rw [Units.val_neg, sub_neg_eq_add, Units.val_inv_eq_inv_val]
        intro h
        have : (1 : K) + x = 0 := by
          have hx0 := x.ne_zero
          field_simp at h
          linear_combination h
        rw [this] at hy
        exact y.ne_zero hy
      have e : Units.mk0 _ hne = y * x⁻¹ := Units.ext (by
        simp only [Units.val_mk0, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val, hy]
        field_simp
        ring)
      have := (h1 (-x⁻¹) hne).2 (by rw [e, ofMul_mul, map_add, ofMul_inv, map_neg, hyx]; simp)
      rw [hfneg, ofMul_inv, map_neg, neg_eq_zero] at this
      exact hx this
  -- case (II)
  obtain ⟨z₁, hz₁, -, -⟩ := h3 0 0 0
  have hz₁0 : f (.ofMul z₁) ≠ 0 := fun h ↦ hz₁ (by rw [h]; exact zero_mem _)
  obtain ⟨z₂, hz₂, -, -⟩ := h3 (f (.ofMul z₁)) 0 0
  have hz₂0 : f (.ofMul z₂) ≠ 0 := fun h ↦ hz₂ (by rw [h]; exact zero_mem _)
  have hlin : LinearIndependent F ![f (.ofMul z₁), f (.ofMul z₂)] := by
    refine (LinearIndependent.pair_iff' hz₁0).2 fun c hc ↦ hz₂ ?_
    rw [← hc]
    exact smul_mem _ _ (mem_span_singleton_self _)
  obtain ⟨D, rfl, hD⟩ :=
    exists_valDer_of_isAlternating h2 hf ⟨z₁, z₂, hnr z₁ hz₁0, hnr z₂ hz₂0, hlin⟩
  have hR : D.R = ⊤ := D.eq_top_of_forall hD h1
  have hmem (x : K) : x ∈ D.R := hR ▸ ValuationSubring.mem_top x
  let τ : K →+* F :=
    { toFun := fun x ↦ D.τ ⟨x, hmem x⟩
      map_one' := map_one D.τ
      map_mul' := fun x y ↦ map_mul D.τ ⟨x, hmem x⟩ ⟨y, hmem y⟩
      map_zero' := map_zero D.τ
      map_add' := fun x y ↦ map_add D.τ ⟨x, hmem x⟩ ⟨y, hmem y⟩ }
  refine ⟨τ, fun x hx _ ↦ ?_⟩
  have e := D.one_sub_τ_smul ⟨x, hmem x⟩
  rw [toFun_of_ne_zero _ hx, toFun_coe] at e
  change (D.τ ⟨x, hmem x⟩ - 1) • _ = D.τ ⟨x, hmem x⟩ • _
  linear_combination (norm := module) -e

end MilnorAlgDep.AlternatingPairs
