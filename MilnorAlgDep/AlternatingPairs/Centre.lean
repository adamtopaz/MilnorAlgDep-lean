module

public import MilnorAlgDep.AlternatingPairs.Subspace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The centre of a subspace (Proposition 3.7)

This file belongs to the port of the alternating pair theorem, **not** to the blueprint. It
proves A. Topaz, *Algebraic dependence and Milnor K-theory*, arXiv:2211.14665,
**Proposition 3.7**: if `D ⊆ Hom(Kˣ, Λ)` is a subspace whose `R_K`-centre
`Z(D) = {f ∈ D | f is alternating with every g ∈ D}` is not all of `D`, there is a valuation `v`
with `D ⊆ D_v` and `Z(D) ⊆ I_v` (`proposition_3_7`). Coefficients: any field `Λ` with `2 ≠ 0`
satisfying the Key Claim (`proposition_3_7_rat` for `Λ = ℚ`).

## Proof

The paper deduces Proposition 3.7 from Theorem 3.1, the approximation theorem and Lemmas 3.3, 3.6
(the minimal valuation `v_I`). Here Lemmas 3.3 and 3.6 are not needed: we show directly that
`(T, H) = (D^⊥, Z(D)^⊥)` is a rigid pair and apply the theorem of Arason–Elman–Jacob
(`RigidPair.exists_valuationSubring`). The paper's statement adds `v = v_I`; since any `v` with
`Z(D) ⊆ I_v` refines `v_I`, the valuation found here satisfies `D ⊆ D_v ⊆ D_{v_I}` as well.

Rigidity (`false_of_mem_centre`): let `f ∈ Z(D)`, `f u ≠ 0`, and suppose `u` is non-rigid
(`f(1+u) ∉ {0, f u}`). Take `g, h ∈ D` not alternating, and apply Theorem 3.1 to
`D₁ = Z(D) + Λ g` and `D₂ = Z(D) + Λ h`, which are alternating; this gives valuation rings
`R₁, R₂`, and `u` is a unit of both (`mem_unitGroup_of_nonrigid`). On `Rᵢˣ` every element of `Dᵢ`
is a multiple of `f` (`mul_eq_mul_of_mem_unitGroup`).

* If `R₁, R₂` are incomparable, `u ∈ (1 + 𝔪₁)(1 + 𝔪₂)` (`exists_mul_of_not_le`, a weak form of the
  approximation theorem), so `f u = 0`: contradiction.
* If `R₁ ≤ R₂` (or `R₂ ≤ R₁`), all of `g, h` kill `1 + 𝔪₁` and are multiples of `f` on `R₁ˣ`, so
  `g, h` are alternating by the converse of Theorem 3.1 (Lemma 3.2): contradiction.

## Main results

* `MilnorAlgDep.AlternatingPairs.centre`: `Z_K(D)`.
* `MilnorAlgDep.AlternatingPairs.exists_mul_of_not_le`: weak approximation for two incomparable
  valuation rings.
* `MilnorAlgDep.AlternatingPairs.proposition_3_7`, `proposition_3_7_rat`.
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

variable {K Λ : Type*} [Field K] [Field Λ]

/-! ### Weak approximation for two incomparable valuation rings -/

/-- For incomparable valuation rings `R₁, R₂` there is `e ∈ 𝔪₁` with `1 - e ∈ 𝔪₂`: with
`s ∈ R₁ ∖ R₂` and `t ∈ R₂ ∖ R₁`, take `e = t⁻¹ / (t⁻¹ + s⁻¹)`. -/
theorem exists_valuation_lt_one_of_not_le {R₁ R₂ : ValuationSubring K} (h₁₂ : ¬ R₁ ≤ R₂)
    (h₂₁ : ¬ R₂ ≤ R₁) : ∃ e : K, R₁.valuation e < 1 ∧ R₂.valuation (1 - e) < 1 := by
  obtain ⟨s, hs₁, hs₂⟩ := IsConcreteLE.not_le_iff_exists.1 h₁₂
  obtain ⟨t, ht₂, ht₁⟩ := IsConcreteLE.not_le_iff_exists.1 h₂₁
  have hs0 : s ≠ 0 := fun h ↦ hs₂ (h ▸ R₂.zero_mem)
  have ht0 : t ≠ 0 := fun h ↦ ht₁ (h ▸ R₁.zero_mem)
  set v₁ := R₁.valuation
  set v₂ := R₂.valuation
  -- valuations of `α = t⁻¹` and `β = s⁻¹`
  have hα₁ : v₁ t⁻¹ < 1 := by
    rw [← Valuation.one_lt_val_iff _ ht0]
    exact lt_of_not_ge fun h ↦ ht₁ ((R₁.valuation_le_one_iff t).1 h)
  have hβ₂ : v₂ s⁻¹ < 1 := by
    rw [← Valuation.one_lt_val_iff _ hs0]
    exact lt_of_not_ge fun h ↦ hs₂ ((R₂.valuation_le_one_iff s).1 h)
  have hβ₁ : 1 ≤ v₁ s⁻¹ := by
    rw [map_inv₀]
    exact one_le_inv₀ ((Valuation.pos_iff _).2 hs0) |>.2 ((R₁.valuation_le_one_iff s).2 hs₁)
  have hα₂ : 1 ≤ v₂ t⁻¹ := by
    rw [map_inv₀]
    exact one_le_inv₀ ((Valuation.pos_iff _).2 ht0) |>.2 ((R₂.valuation_le_one_iff t).2 ht₂)
  have h₁ : v₁ (t⁻¹ + s⁻¹) = v₁ s⁻¹ := Valuation.map_add_eq_of_lt_right _ (hα₁.trans_le hβ₁)
  have h₂ : v₂ (t⁻¹ + s⁻¹) = v₂ t⁻¹ := Valuation.map_add_eq_of_lt_left _ (hβ₂.trans_le hα₂)
  have hsum : t⁻¹ + s⁻¹ ≠ 0 := by
    intro h
    rw [h, map_zero] at h₁
    exact zero_lt_one.not_ge (h₁ ▸ hβ₁)
  refine ⟨t⁻¹ / (t⁻¹ + s⁻¹), ?_, ?_⟩
  · rw [map_div₀, h₁, div_lt_one₀ (zero_lt_one.trans_le hβ₁)]
    exact hα₁.trans_le hβ₁
  · have e : 1 - t⁻¹ / (t⁻¹ + s⁻¹) = s⁻¹ / (t⁻¹ + s⁻¹) := by
      rw [eq_div_iff hsum, sub_mul, one_mul, div_mul_cancel₀ _ hsum]
      ring
    rw [e, map_div₀, h₂, div_lt_one₀ (zero_lt_one.trans_le hα₂)]
    exact hβ₂.trans_le hα₂

/-- **Weak approximation** for incomparable valuation rings: a common unit `x` of `R₁` and `R₂`
is a product of a principal unit of `R₁` and a principal unit of `R₂` (the case of 2211.14665,
proof of Proposition 3.7, where `U¹_{v₁} U¹_{v₂} = U_v` for incomparable `v₁, v₂`). -/
theorem exists_mul_of_not_le {R₁ R₂ : ValuationSubring K} (h₁₂ : ¬ R₁ ≤ R₂) (h₂₁ : ¬ R₂ ≤ R₁)
    {x : Kˣ} (hx₁ : x ∈ R₁.unitGroup) (hx₂ : x ∈ R₂.unitGroup) :
    ∃ a ∈ R₁.principalUnitGroup, ∃ b ∈ R₂.principalUnitGroup, x = a * b := by
  obtain ⟨e, he₁, he₂⟩ := exists_valuation_lt_one_of_not_le h₁₂ h₂₁
  rw [ValuationSubring.mem_unitGroup_iff] at hx₁ hx₂
  set v₁ := R₁.valuation
  set v₂ := R₂.valuation
  have hx1₁ : v₁ ((x : K) - 1) ≤ 1 := Valuation.map_sub_le _ hx₁.le (by rw [map_one])
  have hx1₂ : v₂ ((x : K) - 1) ≤ 1 := Valuation.map_sub_le _ hx₂.le (by rw [map_one])
  set a : K := 1 + e * ((x : K) - 1) with ha
  have ha₁ : v₁ (a - 1) < 1 := by
    rw [ha, add_sub_cancel_left, map_mul]
    exact (mul_le_of_le_one_right' hx1₁).trans_lt he₁
  have ha0 : a ≠ 0 := by
    intro h
    have := Valuation.map_one_add_of_lt v₁ ha₁
    rw [add_sub_cancel, h, map_zero] at this
    exact zero_ne_one this
  have hxa : (x : K) - a = (1 - e) * ((x : K) - 1) := by rw [ha]; ring
  have hxa₂ : v₂ ((x : K) - a) < 1 := by
    rw [hxa, map_mul]
    exact (mul_le_of_le_one_right' hx1₂).trans_lt he₂
  have hva₂ : v₂ a = 1 := by
    have : a = (x : K) - ((x : K) - a) := by ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ (hxa₂.trans_eq hx₂.symm), hx₂]
  refine ⟨Units.mk0 a ha0, ?_, (Units.mk0 a ha0)⁻¹ * x, ?_, by rw [mul_inv_cancel_left]⟩
  · rw [ValuationSubring.mem_principalUnitGroup_iff, Units.val_mk0]
    exact ha₁
  · rw [ValuationSubring.mem_principalUnitGroup_iff, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    rw [show a⁻¹ * (x : K) - 1 = ((x : K) - a) / a by field_simp, map_div₀, hva₂, div_one]
    exact hxa₂

/-! ### The centre -/

/-- 2211.14665 §2.3: the `R_K`-centre `Z_K(D) = {f ∈ D | ∀ g ∈ D, R_K(f, g)}` of a subspace
`D ⊆ Hom(Kˣ, Λ)`. -/
def centre (D : Submodule Λ (Additive Kˣ →+ Λ)) : Submodule Λ (Additive Kˣ →+ Λ) where
  carrier := {f | f ∈ D ∧ ∀ g ∈ D, IsAlternatingPair f g}
  add_mem' hf hg := ⟨D.add_mem hf.1 hg.1, fun k hk ↦ (hf.2 k hk).add_left (hg.2 k hk)⟩
  zero_mem' := ⟨D.zero_mem, fun g _ ↦ IsAlternatingPair.zero_left g⟩
  smul_mem' c _ hf := ⟨D.smul_mem c hf.1, fun g hg ↦ (hf.2 g hg).smul_left c⟩

variable {D : Submodule Λ (Additive Kˣ →+ Λ)}

lemma mem_centre {f : Additive Kˣ →+ Λ} :
    f ∈ centre D ↔ f ∈ D ∧ ∀ g ∈ D, IsAlternatingPair f g := Iff.rfl

lemma centre_le : centre D ≤ D := fun _ hf ↦ hf.1

/-- `Z(D) + Λ g` is alternating for `g ∈ D`. -/
lemma isAlternatingPair_of_mem_centre_sup {g : Additive Kˣ →+ Λ} (hg : g ∈ D)
    {φ χ : Additive Kˣ →+ Λ} (hφ : φ ∈ centre D ⊔ Λ ∙ g) (hχ : χ ∈ centre D ⊔ Λ ∙ g) :
    IsAlternatingPair φ χ := by
  obtain ⟨z, hz, a, ha, rfl⟩ := Submodule.mem_sup.1 hφ
  obtain ⟨z', hz', a', ha', rfl⟩ := Submodule.mem_sup.1 hχ
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 ha'
  have hz'D : z' + c' • g ∈ D := D.add_mem hz'.1 (D.smul_mem c' hg)
  refine (hz.2 _ hz'D).add_left (IsAlternatingPair.smul_left c ?_)
  exact (hz'.2 g hg).symm.add_right ((IsAlternatingPair.refl g).smul_right c')

/-! ### Rigidity of the centre -/

section Rigidity

variable {f : Additive Kˣ →+ Λ} {u y : Kˣ}

/-- If `f` kills `1 + 𝔪_R`, `f u ≠ 0` and `f(1 + u) ∉ {0, f u}`, then `u` is a unit of `R`. -/
lemma mem_unitGroup_of_nonrigid (R : ValuationSubring K)
    (hf1 : ∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0) (hy : (y : K) = 1 + u)
    (hy0 : f (.ofMul y) ≠ 0) (hy1 : f (.ofMul y) ≠ f (.ofMul u)) : u ∈ R.unitGroup := by
  rw [ValuationSubring.mem_unitGroup_iff]
  rcases lt_trichotomy (R.valuation u) 1 with h | h | h
  · refine absurd (hf1 y ?_) hy0
    rw [ValuationSubring.mem_principalUnitGroup_iff, hy, add_sub_cancel_left]
    exact h
  · exact h
  · refine absurd ?_ hy1
    have := hf1 (y * u⁻¹) (by
      rw [ValuationSubring.mem_principalUnitGroup_iff, Units.val_mul, Units.val_inv_eq_inv_val,
        show (y : K) * (u : K)⁻¹ - 1 = (u : K)⁻¹ by rw [hy]; field_simp; ring]
      exact (Valuation.one_lt_val_iff _ u.ne_zero).1 h)
    rw [ofMul_mul, map_add, ofMul_inv, map_neg, add_neg_eq_zero] at this
    exact this

/-- If, on `Rˣ`, every `φ ∈ E` with `φ x₁ = 0` vanishes, `f ∈ E`, and `u ∈ Rˣ` with `f u ≠ 0`,
then every `φ ∈ E` is the multiple `(φ u / f u) f` on `Rˣ`. -/
lemma mul_eq_mul_of_mem_unitGroup {E : Submodule Λ (Additive Kˣ →+ Λ)} (R : ValuationSubring K)
    {x₁ : Kˣ} (hU : ∀ φ ∈ E, φ (.ofMul x₁) = 0 → ∀ x ∈ R.unitGroup, φ (.ofMul x) = 0)
    (hfE : f ∈ E) (hu : u ∈ R.unitGroup) (hfu : f (.ofMul u) ≠ 0) :
    ∀ φ ∈ E, ∀ z ∈ R.unitGroup, f (.ofMul u) * φ (.ofMul z) = φ (.ofMul u) * f (.ofMul z) := by
  have hfx : f (.ofMul x₁) ≠ 0 := fun h ↦ hfu (hU f hfE h u hu)
  have key : ∀ φ ∈ E, ∀ z ∈ R.unitGroup,
      f (.ofMul x₁) * φ (.ofMul z) - φ (.ofMul x₁) * f (.ofMul z) = 0 := by
    intro φ hφ z hz
    have := hU (f (.ofMul x₁) • φ - φ (.ofMul x₁) • f)
      (E.sub_mem (E.smul_mem _ hφ) (E.smul_mem _ hfE)) (by simp; ring) z hz
    simpa using this
  intro φ hφ z hz
  have h1 := key φ hφ z hz
  have h2 := key φ hφ u hu
  have : f (.ofMul x₁) * (f (.ofMul u) * φ (.ofMul z) - φ (.ofMul u) * f (.ofMul z)) = 0 := by
    linear_combination f (.ofMul u) * h1 - f (.ofMul z) * h2
  linear_combination (mul_eq_zero.1 this).resolve_left hfx

/-- The comparable case: if `R ≤ R'`, `f` kills `1 + 𝔪_R`, `φ` kills `1 + 𝔪_R` and is a multiple of
`f` on `Rˣ`, and `χ` is a multiple of `f` on `R'ˣ`, then `φ, χ` are alternating. -/
lemma isAlternatingPair_of_le (h2 : (2 : Λ) ≠ 0) {R R' : ValuationSubring K} (hRR' : R ≤ R')
    (hfu : f (.ofMul u) ≠ 0) (hf1 : ∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0)
    {φ χ : Additive Kˣ →+ Λ} (hφ1 : ∀ x ∈ R.principalUnitGroup, φ (.ofMul x) = 0)
    (hφU : ∀ z ∈ R.unitGroup, f (.ofMul u) * φ (.ofMul z) = φ (.ofMul u) * f (.ofMul z))
    (hχU : ∀ z ∈ R'.unitGroup, f (.ofMul u) * χ (.ofMul z) = χ (.ofMul u) * f (.ofMul z)) :
    IsAlternatingPair φ χ := by
  have hUU : ∀ z ∈ R.unitGroup, z ∈ R'.unitGroup := fun z hz ↦
    ValuationSubring.unitGroup_le_unitGroup.2 hRR' hz
  refine isAlternatingPair_of_valuationSubring R (map_neg_one_eq_zero h2 φ)
    (map_neg_one_eq_zero h2 χ) hφ1 (fun x hx ↦ ?_) f (φ (.ofMul u) / f (.ofMul u))
    (χ (.ofMul u) / f (.ofMul u)) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have := hχU x (hUU x (R.principal_units_le_units hx))
    rw [hf1 x hx, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hfu
  · field_simp
    linear_combination hφU z hz
  · field_simp
    linear_combination hχU z (hUU z hz)

/-- **Rigidity of the centre** (the heart of Proposition 3.7): if `D` contains a non-alternating
pair `g₀, h₀`, `f ∈ Z(D)` and `f u ≠ 0`, then `f(1 + u) ∈ {0, f u}`. -/
theorem false_of_mem_centre (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ)
    {g₀ h₀ : Additive Kˣ →+ Λ} (hg₀ : g₀ ∈ D) (hh₀ : h₀ ∈ D) (hgh : ¬ IsAlternatingPair g₀ h₀)
    (hf : f ∈ centre D) (hy : (y : K) = 1 + u) (hfu : f (.ofMul u) ≠ 0)
    (hy0 : f (.ofMul y) ≠ 0) (hy1 : f (.ofMul y) ≠ f (.ofMul u)) : False := by
  obtain ⟨R₁, x₁, -, hP₁, hU₁⟩ := exists_valuationSubring_of_forall_isAlternatingPair h2 hkey
    (D := centre D ⊔ Λ ∙ g₀) fun φ hφ χ hχ ↦ isAlternatingPair_of_mem_centre_sup hg₀ hφ hχ
  obtain ⟨R₂, x₂, -, hP₂, hU₂⟩ := exists_valuationSubring_of_forall_isAlternatingPair h2 hkey
    (D := centre D ⊔ Λ ∙ h₀) fun φ hφ χ hχ ↦ isAlternatingPair_of_mem_centre_sup hh₀ hφ hχ
  have hf₁ : f ∈ centre D ⊔ Λ ∙ g₀ := Submodule.mem_sup_left hf
  have hf₂ : f ∈ centre D ⊔ Λ ∙ h₀ := Submodule.mem_sup_left hf
  have hg₀₁ : g₀ ∈ centre D ⊔ Λ ∙ g₀ :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hh₀₂ : h₀ ∈ centre D ⊔ Λ ∙ h₀ :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hu₁ := mem_unitGroup_of_nonrigid R₁ (hP₁ f hf₁) hy hy0 hy1
  have hu₂ := mem_unitGroup_of_nonrigid R₂ (hP₂ f hf₂) hy hy0 hy1
  have hM₁ := mul_eq_mul_of_mem_unitGroup R₁ hU₁ hf₁ hu₁ hfu
  have hM₂ := mul_eq_mul_of_mem_unitGroup R₂ hU₂ hf₂ hu₂ hfu
  by_cases h₁₂ : R₁ ≤ R₂
  · exact hgh (isAlternatingPair_of_le h2 h₁₂ hfu (hP₁ f hf₁) (hP₁ g₀ hg₀₁) (hM₁ g₀ hg₀₁)
      (hM₂ h₀ hh₀₂))
  by_cases h₂₁ : R₂ ≤ R₁
  · exact hgh (isAlternatingPair_of_le h2 h₂₁ hfu (hP₂ f hf₂) (hP₂ h₀ hh₀₂) (hM₂ h₀ hh₀₂)
      (hM₁ g₀ hg₀₁)).symm
  obtain ⟨a, ha, b, hb, hab⟩ := exists_mul_of_not_le h₁₂ h₂₁ hu₁ hu₂
  apply hfu
  rw [hab, ofMul_mul, map_add, hP₁ f hf₁ a ha, hP₂ f hf₂ b hb, add_zero]

end Rigidity

/-! ### Proposition 3.7 -/

/-- **Proposition 3.7** of 2211.14665: if the centre `Z(D)` of a subspace `D ⊆ Hom(Kˣ, Λ)` is not
all of `D`, there is a valuation ring `R` such that `D` kills `1 + 𝔪_R` (`D ⊆ D_R`) and `Z(D)`
kills `Rˣ` (`Z(D) ⊆ I_R`, i.e. `Z(D)` is valuative). Coefficients: `2 ≠ 0` and the Key Claim.

Differences from the paper: the paper asserts `D ⊆ D_v` for the specific coarsest valuation
`v = v_I` with `I = Z(D) ⊆ I_v` (Lemma 3.3), while this statement gives *some* valuation ring `R`.
The paper's form follows once Lemma 3.3 (not formalized) is available: `R` refines `v_I`, so
`D ⊆ D_R ⊆ D_{v_I}`. Also, `D` may be any subspace, not only a closed one. -/
theorem proposition_3_7 (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ) (hD : centre D ≠ D) :
    ∃ R : ValuationSubring K, (∀ f ∈ D, ∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0) ∧
      ∀ f ∈ centre D, ∀ x ∈ R.unitGroup, f (.ofMul x) = 0 := by
  obtain ⟨g₀, hg₀, hg₀c⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne centre_le hD)
  obtain ⟨h₀, hh₀, hgh⟩ : ∃ h₀ ∈ D, ¬ IsAlternatingPair g₀ h₀ := by
    by_contra! hc
    exact hg₀c ⟨hg₀, hc⟩
  set T : Set K := {x | x ≠ 0 ∧ ∀ f ∈ D, toFun f x = 0}
  set H : Set K := {x | x ≠ 0 ∧ ∀ f ∈ centre D, toFun f x = 0}
  have hT : IsMulSubgroup T :=
    { zero_notMem := fun h ↦ h.1 rfl
      one_mem := ⟨one_ne_zero, fun f _ ↦ toFun_one f⟩
      mul_mem := fun hx hy ↦ ⟨mul_ne_zero hx.1 hy.1, fun f hf ↦ by
        rw [toFun_mul f hx.1 hy.1, hx.2 f hf, hy.2 f hf, add_zero]⟩
      inv_mem := fun hx ↦ ⟨inv_ne_zero hx.1, fun f hf ↦ by
        rw [toFun_inv f hx.1, hx.2 f hf, neg_zero]⟩ }
  have hH : IsMulSubgroup H :=
    { zero_notMem := fun h ↦ h.1 rfl
      one_mem := ⟨one_ne_zero, fun f _ ↦ toFun_one f⟩
      mul_mem := fun hx hy ↦ ⟨mul_ne_zero hx.1 hy.1, fun f hf ↦ by
        rw [toFun_mul f hx.1 hy.1, hx.2 f hf, hy.2 f hf, add_zero]⟩
      inv_mem := fun hx ↦ ⟨inv_ne_zero hx.1, fun f hf ↦ by
        rw [toFun_inv f hx.1, hx.2 f hf, neg_zero]⟩ }
  have rp : RigidPair T H :=
    { isMulSubgroup_T := hT
      isMulSubgroup_H := hH
      subset := fun x hx ↦ ⟨hx.1, fun f hf ↦ hx.2 f (centre_le hf)⟩
      neg_one_mem := ⟨neg_ne_zero.2 one_ne_zero, fun f _ ↦ by
        rw [toFun_neg f (map_neg_one_eq_zero h2 f), toFun_one]⟩
      rigid := fun x hx0 hxH ↦ by
        obtain ⟨f, hf, hfx⟩ : ∃ f ∈ centre D, toFun f x ≠ 0 := by
          by_contra! hc
          exact hxH ⟨hx0, hc⟩
        set u := Units.mk0 x hx0
        have hux : toFun f x = f (.ofMul u) := toFun_of_ne_zero f hx0
        rw [hux] at hfx
        have h1x : 1 + x ≠ 0 := by
          intro h
          have : u = -1 := Units.ext (by simp [u]; linear_combination h)
          rw [this, map_neg_one_eq_zero h2 f] at hfx
          exact hfx rfl
        set y := Units.mk0 (1 + x) h1x
        have hy : (y : K) = 1 + u := rfl
        -- `g y = (f y / f u) g u` for all `g ∈ D`
        have hrel : ∀ g ∈ D, f (.ofMul u) * g (.ofMul y) = f (.ofMul y) * g (.ofMul u) := by
          intro g hg
          have := hf.2 g hg (-u) y (by rw [hy, Units.val_neg]; ring)
          have hneg : ∀ φ : Additive Kˣ →+ Λ, φ (.ofMul (-u)) = φ (.ofMul u) := fun φ ↦ by
            rw [← neg_one_mul, ofMul_mul, map_add, map_neg_one_eq_zero h2 φ, zero_add]
          rwa [hneg f, hneg g] at this
        by_cases hy0 : f (.ofMul y) = 0
        · left
          refine ⟨h1x, fun g hg ↦ ?_⟩
          have := hrel g hg
          rw [hy0, zero_mul] at this
          rw [show 1 + x = (y : K) from rfl, toFun_coe]
          exact (mul_eq_zero.1 this).resolve_left hfx
        by_cases hy1 : f (.ofMul y) = f (.ofMul u)
        · right
          have e : 1 + x⁻¹ = (y : K) / x := by
            simp only [y, Units.val_mk0]
            field_simp
            ring
          refine ⟨by rw [e]; exact div_ne_zero y.ne_zero hx0, fun g hg ↦ ?_⟩
          have := hrel g hg
          rw [hy1] at this
          rw [e, toFun_div g y.ne_zero hx0, toFun_coe, toFun_of_ne_zero g hx0,
            mul_left_cancel₀ hfx this, sub_self]
        · exact (false_of_mem_centre h2 hkey hg₀ hh₀ hgh hf hy hfx hy0 hy1).elim }
  have hsat : ∀ x : K, x * x ∈ H → x ∈ H := by
    intro x hx
    have hx0 : x ≠ 0 := fun h ↦ hx.1 (by rw [h, mul_zero])
    refine ⟨hx0, fun f hf ↦ ?_⟩
    have := hx.2 f hf
    rw [toFun_mul f hx0 hx0, ← two_smul Λ] at this
    exact (smul_eq_zero.1 this).resolve_left h2
  obtain ⟨R, hRU, hRP⟩ := rp.exists_valuationSubring hsat
  refine ⟨R, fun f hf x hx ↦ ?_, fun f hf x hx ↦ ?_⟩
  · have := (hRP x hx).2 f hf
    rwa [toFun_coe] at this
  · have := (hRU x hx).2 f hf
    rwa [toFun_coe] at this

/-- **Proposition 3.7** of 2211.14665 for `Λ = ℚ`. -/
theorem proposition_3_7_rat {D : Submodule ℚ (Additive Kˣ →+ ℚ)} (hD : centre D ≠ D) :
    ∃ R : ValuationSubring K, (∀ f ∈ D, ∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0) ∧
      ∀ f ∈ centre D, ∀ x ∈ R.unitGroup, f (.ofMul x) = 0 :=
  proposition_3_7 (by norm_num) keyClaim_of_isPrimeField hD

end MilnorAlgDep.AlternatingPairs
