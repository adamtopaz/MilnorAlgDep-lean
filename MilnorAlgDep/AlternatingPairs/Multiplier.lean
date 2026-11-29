module

public import MilnorAlgDep.AlternatingPairs.Main
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The multiplier of an alternating map

This file belongs to the valuation-or-derivation theorem (generalizing Theorem 3.1 of A. Topaz,
*Algebraic dependence and Milnor K-theory*, arXiv:2211.14665, and Step B of Blueprint Theorem A),
**not** to the blueprint. It formalizes the lemmas (L0)–(L3) of the proof
(`notes/valuation-derivation.md` §3), valid for every alternating homomorphism `Δ : Kˣ → Ω` into a
vector space over an arbitrary field `E`.

Let `Δ : K → Ω` be multiplicative on `Kˣ`, with `Δ 0 = 0`, `Δ (-1) = 0`, and `Δ (1 - x)`
proportional to `Δ x` whenever `Δ x ≠ 0` (`AltData`; `AltData.ofIsAlternating` builds it from an
alternating `Additive Kˣ →+ Ω`). The *multiplier* `μ x` is the scalar with
`Δ (1 - x) = μ x • Δ x` (`μ x = 0` if `Δ x = 0`). In the notes the multiplier is recorded by the
point `t x = [μ x : μ x - 1]` of `ℙ¹(E)`; here no projective line is used: `t x = 0`, `t x = ∞`,
`t x ∈ Eˣ` are `μ x = 0`, `μ x = 1`, `μ x ∉ {0, 1}`, and the multiplicativity of `t` is a
polynomial identity.

Unlike the abstract Step B of the blueprint (`MilnorAlgDep.StepBData`), the hypothesis
(H1) `Δ x = 0 ↔ Δ (1 - x) = 0` is **not** assumed: its failure is what produces a valuation.

## Main results

* `AltData.μ_inv`, `AltData.μ_one_sub`: (L1), `μ (1 / x) = 1 - μ x`, and `μ (1 - x) = 1 / μ x`
  if `μ x ≠ 0`.
* `AltData.Transverse.μ_mul`: (L2), `μ (x y) (μ x + μ y - 1) = μ x μ y` for transverse `x, y`
  (`Δ x, Δ y` linearly independent); `AltData.Transverse.μ_mul_cross` is the same identity in
  the form `t (x y) = t x t y` (cross-multiplied).
* `AltData.μ_mul_of_Δ_eq_zero`: (L3), `μ (c z) = μ z` if `Δ c = 0` and `Δ z, Δ (1 - c)` are
  linearly independent.
* `AltData.isNonrigid_iff`: (L0), `x` is non-rigid iff `-x ∈ N`, where
  `N = {x | Δ x ≠ 0, μ x ≠ 0, μ x ≠ 1}` (`AltData.N`, `AltData.N_iff`).
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

open Submodule

/-- The data of an alternating homomorphism `Δ : Kˣ → Ω` into a vector space over a field `E`,
extended to `K` by `Δ 0 = 0`: `Δ` is multiplicative on `Kˣ`, `Δ (-1) = 0`, and `Δ (1 - x)` is
proportional to `Δ x` whenever `Δ x ≠ 0`. Compared with `MilnorAlgDep.StepBData`, the hypotheses
(H1) and (H3) are dropped. -/
structure AltData (K E Ω : Type*) [Field K] [Field E] [AddCommGroup Ω] [Module E Ω] where
  /-- The homomorphism `Δ`, extended to `K` by `Δ 0 = 0`. -/
  Δ : K → Ω
  Δ_zero : Δ 0 = 0
  Δ_mul : ∀ x y, x ≠ 0 → y ≠ 0 → Δ (x * y) = Δ x + Δ y
  Δ_neg_one : Δ (-1) = 0
  /-- Alternation: `Δ (1 - x)` is proportional to `Δ x` if `Δ x ≠ 0`. -/
  Δ_one_sub_mem_span : ∀ x, Δ x ≠ 0 → Δ (1 - x) ∈ E ∙ Δ x

namespace AltData

variable {K E Ω : Type*} [Field K] [Field E] [AddCommGroup Ω] [Module E Ω]
variable (D : AltData K E Ω) {x y z c : K}

/-! ### Elementary properties of `Δ` -/

@[simp]
lemma Δ_one : D.Δ 1 = 0 := by
  simpa using D.Δ_mul 1 1 one_ne_zero one_ne_zero

lemma ne_zero_of_Δ_ne_zero (h : D.Δ x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h D.Δ_zero

lemma ne_one_of_Δ_ne_zero (h : D.Δ x ≠ 0) : x ≠ 1 := by
  rintro rfl
  exact h D.Δ_one

lemma one_sub_ne_zero_of_Δ_ne_zero (h : D.Δ x ≠ 0) : 1 - x ≠ 0 :=
  sub_ne_zero.2 (D.ne_one_of_Δ_ne_zero h).symm

lemma Δ_inv (hx : x ≠ 0) : D.Δ x⁻¹ = -D.Δ x := by
  have := D.Δ_mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, Δ_one] at this
  exact eq_neg_of_add_eq_zero_right this.symm

lemma Δ_div (hx : x ≠ 0) (hy : y ≠ 0) : D.Δ (x / y) = D.Δ x - D.Δ y := by
  rw [div_eq_mul_inv, D.Δ_mul _ _ hx (inv_ne_zero hy), D.Δ_inv hy, sub_eq_add_neg]

@[simp]
lemma Δ_neg (x : K) : D.Δ (-x) = D.Δ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [neg_eq_neg_one_mul, D.Δ_mul _ _ (neg_ne_zero.2 one_ne_zero) hx, D.Δ_neg_one, zero_add]

lemma Δ_mul_of_Δ_eq_zero (hx0 : x ≠ 0) (hx : D.Δ x = 0) (hz0 : z ≠ 0) :
    D.Δ (x * z) = D.Δ z := by
  rw [D.Δ_mul _ _ hx0 hz0, hx, zero_add]

lemma Δ_inv_ne_zero (h : D.Δ x ≠ 0) : D.Δ x⁻¹ ≠ 0 := by
  rwa [D.Δ_inv (D.ne_zero_of_Δ_ne_zero h), neg_ne_zero]

/-! ### The multiplier `μ` -/

lemma exists_smul_eq_Δ_one_sub (h : D.Δ x ≠ 0) : ∃ c : E, c • D.Δ x = D.Δ (1 - x) :=
  mem_span_singleton.1 (D.Δ_one_sub_mem_span x h)

open Classical in
/-- The *multiplier* of `Δ` (`notes/valuation-derivation.md` §0): for `Δ x ≠ 0`, `μ x` is the unique
scalar with `Δ (1 - x) = μ x • Δ x`; `μ x = 0` if `Δ x = 0`. -/
noncomputable def μ (x : K) : E :=
  if h : D.Δ x = 0 then 0 else (D.exists_smul_eq_Δ_one_sub h).choose

lemma μ_of_Δ_eq_zero (h : D.Δ x = 0) : D.μ x = 0 := by
  simp [μ, h]

lemma Δ_one_sub (h : D.Δ x ≠ 0) : D.Δ (1 - x) = D.μ x • D.Δ x := by
  classical
  simp only [μ, h, dite_false]
  exact (D.exists_smul_eq_Δ_one_sub h).choose_spec.symm

lemma μ_eq_of_Δ_one_sub (h : D.Δ x ≠ 0) {c : E} (hc : D.Δ (1 - x) = c • D.Δ x) : D.μ x = c :=
  (smul_left_inj h).1 ((D.Δ_one_sub h).symm.trans hc)

lemma μ_eq_zero_iff (h : D.Δ x ≠ 0) : D.μ x = 0 ↔ D.Δ (1 - x) = 0 := by
  rw [D.Δ_one_sub h, smul_eq_zero, or_iff_left h]

lemma μ_eq_one_iff (h : D.Δ x ≠ 0) : D.μ x = 1 ↔ D.Δ (1 - x) = D.Δ x := by
  rw [D.Δ_one_sub h]
  constructor
  · intro h1
    rw [h1, one_smul]
  · intro h1
    exact (smul_left_inj h).1 (h1.trans (one_smul E _).symm)

/-- (L1) of `notes/valuation-derivation.md`: `μ (1 - x) = 1 / μ x` if `Δ x ≠ 0` and `μ x ≠ 0`. -/
theorem μ_one_sub (h : D.Δ x ≠ 0) (h0 : D.μ x ≠ 0) : D.μ (1 - x) = (D.μ x)⁻¹ := by
  have h' : D.Δ (1 - x) ≠ 0 := fun h' ↦ h0 ((D.μ_eq_zero_iff h).2 h')
  have key : D.Δ x = (D.μ (1 - x) * D.μ x) • D.Δ x := by
    conv_lhs => rw [← sub_sub_cancel 1 x]
    rw [D.Δ_one_sub h', D.Δ_one_sub h, smul_smul]
  have : D.μ (1 - x) * D.μ x = 1 := (smul_left_inj h).1 (key.symm.trans (one_smul E _).symm)
  exact eq_inv_of_mul_eq_one_left this

/-- (L1) of `notes/valuation-derivation.md`: `μ (1 / x) = 1 - μ x` if `Δ x ≠ 0`. -/
theorem μ_inv (h : D.Δ x ≠ 0) : D.μ x⁻¹ = 1 - D.μ x := by
  have hx0 := D.ne_zero_of_Δ_ne_zero h
  have h1x := D.one_sub_ne_zero_of_Δ_ne_zero h
  have hinv := D.Δ_inv_ne_zero h
  have e : 1 - x⁻¹ = -((1 - x) / x) := by field_simp; ring
  have key : (-D.μ x⁻¹) • D.Δ x = (D.μ x - 1) • D.Δ x := by
    rw [neg_smul, ← smul_neg, ← D.Δ_inv hx0, ← D.Δ_one_sub hinv, e, Δ_neg, D.Δ_div h1x hx0,
      D.Δ_one_sub h, sub_smul, one_smul]
  have := (smul_left_inj h).1 key
  linear_combination -this

/-! ### Transverse pairs -/

/-- Two elements `x, y` are *transverse* if `Δ x, Δ y` are linearly independent. -/
def Transverse (x y : K) : Prop := LinearIndependent E ![D.Δ x, D.Δ y]

variable {D}

lemma Transverse.smul_add_smul_eq_zero (h : D.Transverse x y) {a b : E}
    (hab : a • D.Δ x + b • D.Δ y = 0) : a = 0 ∧ b = 0 :=
  LinearIndependent.pair_iff.1 h a b hab

lemma Transverse.smul_add_smul_inj (h : D.Transverse x y) {a b c d : E}
    (he : a • D.Δ x + b • D.Δ y = c • D.Δ x + d • D.Δ y) : a = c ∧ b = d := by
  have := h.smul_add_smul_eq_zero (a := a - c) (b := b - d) (by
    rw [sub_smul, sub_smul, ← sub_eq_zero.2 he]
    abel)
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

lemma Transverse.smul_add_smul_ne_zero (h : D.Transverse x y) {a b : E} (hab : a ≠ 0 ∨ b ≠ 0) :
    a • D.Δ x + b • D.Δ y ≠ 0 := fun e ↦ by
  have := h.smul_add_smul_eq_zero e
  tauto

lemma Transverse.symm (h : D.Transverse x y) : D.Transverse y x :=
  LinearIndependent.pair_symm_iff.1 h

lemma Transverse.Δ_ne_zero_left (h : D.Transverse x y) : D.Δ x ≠ 0 :=
  h.ne_zero 0

lemma Transverse.Δ_ne_zero_right (h : D.Transverse x y) : D.Δ y ≠ 0 :=
  h.symm.Δ_ne_zero_left

lemma Transverse.ne_zero_left (h : D.Transverse x y) : x ≠ 0 :=
  D.ne_zero_of_Δ_ne_zero h.Δ_ne_zero_left

lemma Transverse.ne_zero_right (h : D.Transverse x y) : y ≠ 0 :=
  D.ne_zero_of_Δ_ne_zero h.Δ_ne_zero_right

variable (D) in
lemma transverse_iff : D.Transverse x y ↔ D.Δ x ≠ 0 ∧ D.Δ y ∉ E ∙ D.Δ x := by
  refine ⟨fun h ↦ ⟨h.Δ_ne_zero_left, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  · rw [mem_span_singleton]
    exact not_exists.2 ((LinearIndependent.pair_iff' h.Δ_ne_zero_left).1 h)
  · rw [mem_span_singleton, not_exists] at hy
    exact (LinearIndependent.pair_iff' hx).2 hy

/-- Change of basis: if `x, y` are transverse and `Δ x', Δ y'` are obtained from `Δ x, Δ y` by an
invertible matrix, then `x', y'` are transverse. -/
lemma Transverse.of_eq {x' y' : K} (h : D.Transverse x y) {a b c d : E}
    (hx' : D.Δ x' = a • D.Δ x + b • D.Δ y) (hy' : D.Δ y' = c • D.Δ x + d • D.Δ y)
    (hdet : a * d - b * c ≠ 0) : D.Transverse x' y' := by
  rw [Transverse, LinearIndependent.pair_iff]
  intro s t hst
  rw [hx', hy'] at hst
  obtain ⟨h₁, h₂⟩ := h.smul_add_smul_eq_zero (a := s * a + t * c) (b := s * b + t * d) (by
    rw [← hst]
    simp only [add_smul, mul_smul, smul_add]
    abel)
  have hs : s * (a * d - b * c) = 0 := by linear_combination d * h₁ - c * h₂
  have ht : t * (a * d - b * c) = 0 := by linear_combination a * h₂ - b * h₁
  exact ⟨(mul_eq_zero.1 hs).resolve_right hdet, (mul_eq_zero.1 ht).resolve_right hdet⟩

/-- If `Δ x' = Δ x` and `x, y` are transverse, then so are `x', y`. -/
lemma Transverse.of_Δ_eq_left {x' : K} (h : D.Transverse x y) (hx' : D.Δ x' = D.Δ x) :
    D.Transverse x' y :=
  h.of_eq (a := 1) (b := 0) (c := 0) (d := 1) (by simp [hx']) (by simp) (by simp)

/-- If `Δ y' = Δ y` and `x, y` are transverse, then so are `x, y'`. -/
lemma Transverse.of_Δ_eq_right {y' : K} (h : D.Transverse x y) (hy' : D.Δ y' = D.Δ y) :
    D.Transverse x y' :=
  (h.symm.of_Δ_eq_left hy').symm

lemma Transverse.Δ_mul (h : D.Transverse x y) : D.Δ (x * y) = D.Δ x + D.Δ y :=
  D.Δ_mul _ _ h.ne_zero_left h.ne_zero_right

/-- If `x, y` are transverse then `Δ (x y) ≠ 0`. -/
lemma Transverse.Δ_mul_ne_zero (h : D.Transverse x y) : D.Δ (x * y) ≠ 0 := by
  rw [h.Δ_mul]
  simpa using h.smul_add_smul_ne_zero (a := 1) (b := 1) (Or.inl one_ne_zero)

/-- `x, x y` are transverse if `x, y` are. -/
lemma Transverse.mul_right (h : D.Transverse x y) : D.Transverse x (x * y) :=
  h.of_eq (a := 1) (b := 0) (c := 1) (d := 1) (by simp) (by simp [h.Δ_mul]) (by simp)

/-- `x, 1 / y` are transverse if `x, y` are. -/
lemma Transverse.inv_right (h : D.Transverse x y) : D.Transverse x y⁻¹ :=
  h.of_eq (a := 1) (b := 0) (c := 0) (d := -1) (by simp)
    (by simp [D.Δ_inv h.ne_zero_right]) (by simp)

/-! ### Two variables: (L2) -/

/-- (L2) of `notes/valuation-derivation.md`: for transverse `x, y`,
`μ (x y) (μ x + μ y - 1) = μ x μ y`. (In terms of `t = [μ : μ - 1]` this is `t (x y) = t x t y`
whenever the product is defined.)

The proof uses `1 - x y = (1 - x) (1 - u)` with `u = x (1 - y) / (x - 1)`. -/
theorem Transverse.μ_mul (h : D.Transverse x y) :
    D.μ (x * y) * (D.μ x + D.μ y - 1) = D.μ x * D.μ y := by
  have hx := h.Δ_ne_zero_left
  have hy := h.Δ_ne_zero_right
  have hxy := h.Δ_mul_ne_zero
  have hx0 := h.ne_zero_left
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.2 (D.ne_one_of_Δ_ne_zero hx)
  have h1x := D.one_sub_ne_zero_of_Δ_ne_zero hx
  have h1y := D.one_sub_ne_zero_of_Δ_ne_zero hy
  set u := x * (1 - y) / (x - 1) with hu_def
  have hΔu : D.Δ u = (1 - D.μ x) • D.Δ x + D.μ y • D.Δ y := by
    have e : x - 1 = -(1 - x) := (neg_sub _ _).symm
    rw [hu_def, D.Δ_div (mul_ne_zero hx0 h1y) hx1, D.Δ_mul _ _ hx0 h1y, e, Δ_neg,
      D.Δ_one_sub hx, D.Δ_one_sub hy, sub_smul, one_smul]
    abel
  by_cases hu : D.Δ u = 0
  · -- then `μ x = 1` and `μ y = 0`
    rw [hΔu] at hu
    obtain ⟨h₁, h₂⟩ := h.smul_add_smul_eq_zero hu
    have : D.μ x = 1 := by linear_combination -h₁
    rw [this, h₂]
    ring
  have h1u := D.one_sub_ne_zero_of_Δ_ne_zero hu
  have key : 1 - x * y = (1 - x) * (1 - u) := by
    rw [hu_def]
    field_simp
    ring
  have hΔ : D.μ (x * y) • D.Δ x + D.μ (x * y) • D.Δ y =
      (D.μ x + D.μ u * (1 - D.μ x)) • D.Δ x + (D.μ u * D.μ y) • D.Δ y := by
    rw [← smul_add, ← h.Δ_mul, ← D.Δ_one_sub hxy, key, D.Δ_mul _ _ h1x h1u, D.Δ_one_sub hx,
      D.Δ_one_sub hu, hΔu]
    simp only [add_smul, mul_smul, smul_add]
    abel
  obtain ⟨e₁, e₂⟩ := h.smul_add_smul_inj hΔ
  linear_combination D.μ y * e₁ + (D.μ x - 1) * e₂

/-- (L2) of `notes/valuation-derivation.md`, cross-multiplied: `t (x y) = t x t y` for transverse
`x, y`, where `t = [μ : μ - 1]`, in the form `μ (x y) (μ x - 1) (μ y - 1) = (μ (x y) - 1) μ x μ y`.
-/
theorem Transverse.μ_mul_cross (h : D.Transverse x y) :
    D.μ (x * y) * ((D.μ x - 1) * (D.μ y - 1)) = (D.μ (x * y) - 1) * (D.μ x * D.μ y) := by
  linear_combination -h.μ_mul

/-! ### (L3) -/

variable (D) in
/-- (L3) of `notes/valuation-derivation.md`: if `Δ c = 0` and `Δ (1 - c)`, `Δ z` are linearly
independent, then `μ (c z) = μ z`. The proof uses `1 - c z = (1 - z) (1 + q)` with
`q = z (1 - c) / (1 - z)`. -/
theorem μ_mul_of_Δ_eq_zero (hc0 : c ≠ 0) (hc : D.Δ c = 0) (h : D.Transverse (1 - c) z) :
    D.μ (c * z) = D.μ z := by
  have hz := h.Δ_ne_zero_right
  have hz0 := h.ne_zero_right
  have h1c := h.ne_zero_left
  have h1z := D.one_sub_ne_zero_of_Δ_ne_zero hz
  have hcz : D.Δ (c * z) = D.Δ z := D.Δ_mul_of_Δ_eq_zero hc0 hc hz0
  have hcz' : D.Δ (c * z) ≠ 0 := hcz ▸ hz
  set q := z * (1 - c) / (1 - z) with hq_def
  have hΔq : D.Δ q = D.Δ (1 - c) + (1 - D.μ z) • D.Δ z := by
    rw [hq_def, D.Δ_div (mul_ne_zero hz0 h1c) h1z, D.Δ_mul _ _ hz0 h1c, D.Δ_one_sub hz,
      sub_smul, one_smul]
    abel
  have hq : D.Δ q ≠ 0 := by
    rw [hΔq, ← one_smul E (D.Δ (1 - c))]
    exact h.smul_add_smul_ne_zero (Or.inl one_ne_zero)
  have hq' : D.Δ (-q) ≠ 0 := by rwa [Δ_neg]
  have h1q : 1 + q ≠ 0 := by
    have : 1 + q = (1 - c * z) / (1 - z) := by
      rw [hq_def]
      field_simp
      ring
    rw [this]
    exact div_ne_zero (D.one_sub_ne_zero_of_Δ_ne_zero hcz') h1z
  have key : 1 - c * z = (1 - z) * (1 + q) := by
    rw [hq_def]
    field_simp
    ring
  have hΔ : D.μ (c * z) • D.Δ z = D.Δ (1 - z) + D.μ (-q) • D.Δ q := by
    rw [← hcz, ← D.Δ_one_sub hcz', key, D.Δ_mul _ _ h1z h1q, ← Δ_neg D q, ← D.Δ_one_sub hq',
      sub_neg_eq_add]
  rw [D.Δ_one_sub hz, hΔq] at hΔ
  have hΔ' : (0 : E) • D.Δ (1 - c) + D.μ (c * z) • D.Δ z =
      D.μ (-q) • D.Δ (1 - c) + (D.μ z + D.μ (-q) * (1 - D.μ z)) • D.Δ z := by
    rw [zero_smul, zero_add, hΔ]
    simp only [smul_add, add_smul, mul_smul]
    abel
  obtain ⟨e₁, e₂⟩ := h.smul_add_smul_inj hΔ'
  rw [e₂, ← e₁]
  ring

/-! ### Sums of transverse elements -/

/-- For transverse `x, y`: `Δ (x / y) = Δ x - Δ y`, with `-x / y` written `x * y⁻¹ * -1`. -/
lemma Transverse.Δ_neg_div (h : D.Transverse x y) : D.Δ (x * y⁻¹ * -1) = D.Δ x - D.Δ y := by
  rw [mul_neg_one, Δ_neg, D.Δ_mul _ _ h.ne_zero_left (inv_ne_zero h.ne_zero_right),
    D.Δ_inv h.ne_zero_right, sub_eq_add_neg]

lemma Transverse.Δ_neg_div_ne_zero (h : D.Transverse x y) : D.Δ (x * y⁻¹ * -1) ≠ 0 := by
  rw [h.Δ_neg_div]
  simpa [sub_eq_add_neg] using h.smul_add_smul_ne_zero (a := 1) (b := -1) (Or.inl one_ne_zero)

lemma Transverse.add_eq_mul (h : D.Transverse x y) : x + y = y * (1 - x * y⁻¹ * -1) := by
  have := h.ne_zero_right
  field_simp
  ring

/-- `Δ (x + y) = μ r • Δ x + (1 - μ r) • Δ y` for transverse `x, y`, where `r = -x / y`. -/
lemma Transverse.Δ_add (h : D.Transverse x y) :
    D.Δ (x + y) = D.μ (x * y⁻¹ * -1) • D.Δ x + (1 - D.μ (x * y⁻¹ * -1)) • D.Δ y := by
  have hs := h.Δ_neg_div_ne_zero
  rw [h.add_eq_mul, D.Δ_mul _ _ h.ne_zero_right (D.one_sub_ne_zero_of_Δ_ne_zero hs),
    D.Δ_one_sub hs, h.Δ_neg_div]
  simp only [smul_sub, sub_smul, one_smul]
  abel

/-- `Δ (x + y) ≠ 0` for transverse `x, y`. -/
lemma Transverse.Δ_add_ne_zero (h : D.Transverse x y) : D.Δ (x + y) ≠ 0 := by
  rw [h.Δ_add]
  refine h.smul_add_smul_ne_zero ?_
  by_cases hμ : D.μ (x * y⁻¹ * -1) = 0
  · right
    rw [hμ, sub_zero]
    exact one_ne_zero
  · exact Or.inl hμ

/-! ### The function `t` -/

variable (D) in
/-- The affine coordinate `t x = μ x / (μ x - 1)` of the point `[μ x : μ x - 1]`; it is
meaningful when `μ x ≠ 1`. -/
noncomputable def t (x : K) : E := D.μ x / (D.μ x - 1)

/-! ### The set `N` and (L0) -/

/-- The set `N` of `notes/valuation-derivation.md` §0: `Δ x ≠ 0`, `Δ (1 - x) ≠ 0` and
`Δ (1 - x) ≠ Δ x`; equivalently `Δ x ≠ 0` and `μ x ∉ {0, 1}` (`N_iff`), i.e. `t x ∈ Eˣ`. -/
def N (D : AltData K E Ω) (x : K) : Prop :=
  D.Δ x ≠ 0 ∧ D.Δ (1 - x) ≠ 0 ∧ D.Δ (1 - x) ≠ D.Δ x

variable (D) in
lemma N_iff : D.N x ↔ D.Δ x ≠ 0 ∧ D.μ x ≠ 0 ∧ D.μ x ≠ 1 := by
  refine ⟨fun ⟨h, h₀, h₁⟩ ↦ ⟨h, fun e ↦ h₀ ((D.μ_eq_zero_iff h).1 e),
    fun e ↦ h₁ ((D.μ_eq_one_iff h).1 e)⟩, fun ⟨h, h₀, h₁⟩ ↦
    ⟨h, fun e ↦ h₀ ((D.μ_eq_zero_iff h).2 e), fun e ↦ h₁ ((D.μ_eq_one_iff h).2 e)⟩⟩

lemma N.Δ_ne_zero (h : D.N x) : D.Δ x ≠ 0 := h.1

lemma N.μ_ne_zero (h : D.N x) : D.μ x ≠ 0 := ((D.N_iff).1 h).2.1

lemma N.μ_ne_one (h : D.N x) : D.μ x ≠ 1 := ((D.N_iff).1 h).2.2

lemma N.μ_sub_one_ne_zero (h : D.N x) : D.μ x - 1 ≠ 0 := sub_ne_zero.2 h.μ_ne_one

lemma N.ne_zero (h : D.N x) : x ≠ 0 := D.ne_zero_of_Δ_ne_zero h.1

/-- `N` is closed under inversion (L1). -/
lemma N.inv (h : D.N x) : D.N x⁻¹ := by
  rw [N_iff, D.μ_inv h.1]
  refine ⟨D.Δ_inv_ne_zero h.1, fun e ↦ h.μ_ne_one (by linear_combination -e), fun e ↦
    h.μ_ne_zero (by linear_combination -e)⟩

/-- The product of two transverse elements of `N` is in `N` (L2). -/
lemma N.mul (hx : D.N x) (hy : D.N y) (h : D.Transverse x y) : D.N (x * y) := by
  have e := h.μ_mul
  rw [N_iff]
  refine ⟨h.Δ_mul_ne_zero, fun e₀ ↦ ?_, fun e₁ ↦ ?_⟩
  · rw [e₀, zero_mul] at e
    exact mul_ne_zero hx.μ_ne_zero hy.μ_ne_zero e.symm
  · rw [e₁, one_mul] at e
    have : (D.μ x - 1) * (D.μ y - 1) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h₁ | h₁
    · exact hx.μ_sub_one_ne_zero h₁
    · exact hy.μ_sub_one_ne_zero h₁

/-! ### Alternating homomorphisms out of `Kˣ` -/

variable (D)

/-- The data `AltData` of an alternating homomorphism `Ψ : Additive Kˣ →+ Ω` with
`Ψ (-1) = 0`: `Δ = toFun Ψ`. -/
noncomputable def ofIsAlternating (Ψ : Additive Kˣ →+ Ω) (hneg : Ψ (.ofMul (-1)) = 0)
    (hΨ : IsAlternating E Ψ) : AltData K E Ω where
  Δ := toFun Ψ
  Δ_zero := toFun_zero Ψ
  Δ_mul _ _ hx hy := toFun_mul Ψ hx hy
  Δ_neg_one := by
    have := toFun_coe Ψ (-1)
    rwa [Units.val_neg, Units.val_one, hneg] at this
  Δ_one_sub_mem_span x hx := by
    have hx0 : x ≠ 0 := by rintro rfl; exact hx (toFun_zero Ψ)
    have h1x : 1 - x ≠ 0 := by
      intro h
      rw [show x = 1 by linear_combination -h, toFun_one] at hx
      exact hx rfl
    rw [toFun_of_ne_zero Ψ hx0] at hx ⊢
    rw [toFun_of_ne_zero Ψ h1x]
    exact mem_span_singleton_of_not_linearIndependent hx
      (hΨ (Units.mk0 x hx0) (Units.mk0 (1 - x) h1x) (by simp))

@[simp]
lemma ofIsAlternating_Δ (Ψ : Additive Kˣ →+ Ω) (hneg : Ψ (.ofMul (-1)) = 0)
    (hΨ : IsAlternating E Ψ) : (ofIsAlternating Ψ hneg hΨ).Δ = toFun Ψ := rfl

/-- (L0) of `notes/valuation-derivation.md`: `x` is non-rigid iff `-x ∈ N`, i.e. `Δ x ≠ 0`,
`μ (-x) ≠ 0` and `μ (-x) ≠ 1`. -/
theorem isNonrigid_iff (Ψ : Additive Kˣ →+ Ω) (hneg : Ψ (.ofMul (-1)) = 0)
    (hΨ : IsAlternating E Ψ) (x : Kˣ) :
    IsNonrigid Ψ x ↔ (ofIsAlternating Ψ hneg hΨ).N (-(x : K)) := by
  set D := ofIsAlternating Ψ hneg hΨ
  have hΔx : D.Δ (-(x : K)) = Ψ (.ofMul x) := by
    rw [Δ_neg, ofIsAlternating_Δ, toFun_coe]
  rcases eq_or_ne ((1 : K) + x) 0 with h1 | h1
  · -- `x = -1`: neither side holds
    have hx : x = -1 := Units.ext (by simpa using (by linear_combination h1 : (x : K) = -1))
    have : Ψ (.ofMul x) = 0 := by rw [hx, hneg]
    exact ⟨fun h ↦ absurd this h.1, fun h ↦ absurd (hΔx ▸ this) h.1⟩
  have hy : D.Δ (1 - -(x : K)) = Ψ (.ofMul (Units.mk0 _ h1)) := by
    rw [sub_neg_eq_add, ofIsAlternating_Δ, toFun_of_ne_zero Ψ h1]
  rw [N, hΔx, hy]
  constructor
  · intro h
    exact ⟨h.1, (h.2 _ rfl).1, (h.2 _ rfl).2⟩
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨h₀, fun y hy' ↦ ?_⟩
    have : y = Units.mk0 _ h1 := Units.ext hy'
    subst this
    exact ⟨h₁, h₂⟩

end AltData

end MilnorAlgDep.AlternatingPairs
