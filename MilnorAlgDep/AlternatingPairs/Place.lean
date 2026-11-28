module

public import MilnorAlgDep.AlternatingPairs.Multiplier
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The place of an alternating map with two transverse non-rigid elements

This file belongs to the valuation-or-derivation theorem (generalizing Theorem 3.1 of
A. Topaz, *Algebraic dependence and Milnor K-theory*, arXiv:2211.14665, and Step B of Blueprint
Theorem A), **not** to the blueprint. It formalizes the ring part of case (II) (notes R9,
§2.3–2.5): if `Δ : Kˣ → Ω` is alternating, `2 ≠ 0` in `E`, and there are two non-rigid elements
with linearly independent values, then the multiplier of `Δ` is a place: there are a valuation
ring `R` of `K` and a ring homomorphism `τ : R →+* E` with kernel the maximal ideal, such that
`Δ` kills `1 + 𝔪_R` and `(τ x - 1) • Δ (1 - x) = τ x • Δ x` for `x ∈ R`
(`exists_ringHom_of_isAlternating`).

## The proof

We work with `PlaceData`: an `AltData` (`Multiplier.lean`) with `2 ≠ 0` and two transverse
elements `z₁, z₂ ∈ N` (`N = {x | Δ x ≠ 0, μ x ∉ {0, 1}}`). The notes define a map
`τ : Kˣ → ℙ¹(E)`; here a point of `ℙ¹(E)` is a pair `(P x, Q x) ≠ (0, 0)` up to scaling, and
equalities of points are cross-multiplied (`a * d = b * c` for `[a : b] = [c : d]`):

* `P x = μ x`, `Q x = μ x - 1` if `Δ x ≠ 0` (so `[P x : Q x] = t x`);
* `[P c : Q c] = t (c z₁) / t z₁` if `Δ c = 0`.

The steps of R9 §2.3–2.5, each as a polynomial identity:

* (P3) `exists_N_notMem_span`: some `z ∈ N` avoids three given lines (the four lines
  `E Δ z₁, E Δ z₂, E (Δ z₁ ± Δ z₂)` are distinct because `2 ≠ 0`).
* (∗) `μ_cross`: `t (x z) = τ x · t z` for `z ∈ N` with `Δ z ∉ E Δ x`.
* (L3′) `P_eq_Q`: `τ c = 1` if `Δ c = 0 ≠ Δ (1 - c)`.
* (M1) `cross_mul`: `τ (x y) = τ x τ y` if `τ y ∈ Eˣ`; (M1′) `cross_inv`: `τ (1 / y) = 1 / τ y`.
* `P_neg_one`: `τ (-1) = -1`; (B) `cross_add`: `t (a + b) = t a + t b` for transverse `a, b`,
  not both with `t = ∞`.
* (A) `cross_one_sub`: `τ (1 - x) = 1 - τ x`.
* (R1)–(R6): `R = {x | Q x ≠ 0}` is a valuation ring with maximal ideal `{x | P x = 0}`,
  `τ = P / Q` is a ring homomorphism, and `Δ (1 + 𝔪_R) = 0`.
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

open Submodule

variable {K E Ω : Type*} [Field K] [Field E] [AddCommGroup Ω] [Module E Ω]

/-! ### Points of the projective line, cross-multiplied -/

/-- Transitivity of equality of points of `ℙ¹`: if `[a : b] = [c : d]` and `[c : d] = [e : f]`
with `(c, d) ≠ 0`, then `[a : b] = [e : f]`. -/
theorem cross_trans {a b c d e f : E} (h₁ : a * d = b * c) (h₂ : c * f = d * e)
    (hcd : c ≠ 0 ∨ d ≠ 0) : a * f = b * e := by
  rcases hcd with hc | hd
  · exact mul_left_cancel₀ hc (by linear_combination e * h₁ + a * h₂)
  · exact mul_left_cancel₀ hd (by linear_combination f * h₁ + b * h₂)

/-- `m ≠ 0` or `m - 1 ≠ 0`: the pair `[m : m - 1]` is a point of `ℙ¹`. -/
theorem ne_zero_or_sub_one_ne_zero (m : E) : m ≠ 0 ∨ m - 1 ≠ 0 := by
  by_cases hm : m = 0
  · right
    simp [hm]
  · exact Or.inl hm

/-- If `m * Y = (m - 1) * X` with `Y ≠ 0`, then `m ≠ 1` and `m / (m - 1) = X / Y`. -/
theorem div_sub_one_eq_of_cross {m X Y : E} (h : m * Y = (m - 1) * X) (hY : Y ≠ 0) :
    m ≠ 1 ∧ m / (m - 1) = X / Y := by
  have hm : m ≠ 1 := by
    rintro rfl
    exact hY (by simpa using h)
  refine ⟨hm, ?_⟩
  rw [div_eq_div_iff (sub_ne_zero.2 hm) hY]
  linear_combination h

/-- Case (II) of the valuation-or-derivation theorem: an `AltData` with `2 ≠ 0` and two
transverse elements `z₁, z₂` of `N` (for an alternating homomorphism, `-z₁, -z₂` are then
non-rigid with linearly independent images). -/
structure PlaceData (K E Ω : Type*) [Field K] [Field E] [AddCommGroup Ω] [Module E Ω]
    extends AltData K E Ω where
  two_ne_zero : (2 : E) ≠ 0
  /-- The first element of `N`. -/
  z₁ : K
  /-- The second element of `N`. -/
  z₂ : K
  z₁_mem : Δ z₁ ≠ 0 ∧ Δ (1 - z₁) ≠ 0 ∧ Δ (1 - z₁) ≠ Δ z₁
  z₂_mem : Δ z₂ ≠ 0 ∧ Δ (1 - z₂) ≠ 0 ∧ Δ (1 - z₂) ≠ Δ z₂
  linearIndependent : LinearIndependent E ![Δ z₁, Δ z₂]

namespace PlaceData

variable (D : PlaceData K E Ω) {a b c x y z : K}

lemma z₁_N : D.N D.z₁ := D.z₁_mem

lemma z₂_N : D.N D.z₂ := D.z₂_mem

lemma transverse_z₁_z₂ : D.Transverse D.z₁ D.z₂ := D.linearIndependent

/-! ### (P3) -/

/-- (P3) of R9 §2.3: for any three vectors `vᵢ` there is `z ∈ N` with `Δ z ∉ E ∙ vᵢ`. The
candidates are `z₁, z₂, z₁ z₂, z₁ / z₂`, whose values lie on four distinct lines (`2 ≠ 0`). -/
theorem exists_N_notMem_span (v₁ v₂ v₃ : Ω) :
    ∃ z, D.N z ∧ D.Δ z ∉ E ∙ v₁ ∧ D.Δ z ∉ E ∙ v₂ ∧ D.Δ z ∉ E ∙ v₃ := by
  have hT := D.transverse_z₁_z₂
  have h2 := D.two_ne_zero
  have hz₁ := hT.ne_zero_left
  have hz₂ := hT.ne_zero_right
  have hΔ₃ : D.Δ (D.z₁ * D.z₂) = (1 : E) • D.Δ D.z₁ + (1 : E) • D.Δ D.z₂ := by
    simp [hT.Δ_mul]
  have hΔ₄ : D.Δ (D.z₁ * D.z₂⁻¹) = (1 : E) • D.Δ D.z₁ + (-1 : E) • D.Δ D.z₂ := by
    simp [D.Δ_mul _ _ hz₁ (inv_ne_zero hz₂), D.Δ_inv hz₂]
  have hΔ₁ : D.Δ D.z₁ = (1 : E) • D.Δ D.z₁ + (0 : E) • D.Δ D.z₂ := by simp
  have hΔ₂ : D.Δ D.z₂ = (0 : E) • D.Δ D.z₁ + (1 : E) • D.Δ D.z₂ := by simp
  have t₁₃ := hT.of_eq hΔ₁ hΔ₃ (by norm_num)
  have t₁₄ := hT.of_eq hΔ₁ hΔ₄ (by norm_num)
  have t₂₃ := hT.of_eq hΔ₂ hΔ₃ (by norm_num)
  have t₂₄ := hT.of_eq hΔ₂ hΔ₄ (by norm_num)
  have t₃₄ := hT.of_eq hΔ₃ hΔ₄ (by intro h; apply h2; linear_combination -h)
  set w : Fin 4 → K := ![D.z₁, D.z₂, D.z₁ * D.z₂, D.z₁ * D.z₂⁻¹] with hw
  have hN : ∀ j, D.N (w j) := by
    intro j
    fin_cases j
    · exact D.z₁_N
    · exact D.z₂_N
    · exact D.z₁_N.mul D.z₂_N hT
    · exact D.z₁_N.mul D.z₂_N.inv hT.inv_right
  have hpair : ∀ j k, j ≠ k → D.Transverse (w j) (w k) := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;>
      first
      | exact absurd rfl hjk
      | exact hT
      | exact hT.symm
      | exact t₁₃
      | exact t₁₃.symm
      | exact t₁₄
      | exact t₁₄.symm
      | exact t₂₃
      | exact t₂₃.symm
      | exact t₂₄
      | exact t₂₄.symm
      | exact t₃₄
      | exact t₃₄.symm
  by_contra hcon
  have hbad : ∀ j, ∃ i : Fin 3, D.Δ (w j) ∈ E ∙ ![v₁, v₂, v₃] i := by
    intro j
    by_contra h
    push Not at h
    exact hcon ⟨w j, hN j, h 0, h 1, h 2⟩
  choose f hf using hbad
  obtain ⟨j, k, hjk, hfjk⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  exact not_linearIndependent_of_mem_span_singleton (hf j) (hfjk ▸ hf k) (hpair j k hjk)

/-- Any two elements with `Δ ≠ 0` are transverse to a common element of `N`. -/
theorem exists_N_transverse (hy : D.Δ y ≠ 0) (hz : D.Δ z ≠ 0) :
    ∃ w, D.N w ∧ D.Transverse y w ∧ D.Transverse z w := by
  obtain ⟨w, hw, hwy, hwz, -⟩ := D.exists_N_notMem_span (D.Δ y) (D.Δ z) 0
  exact ⟨w, hw, (D.transverse_iff).2 ⟨hy, hwy⟩, (D.transverse_iff).2 ⟨hz, hwz⟩⟩

/-! ### The pair `(P, Q)` -/

open Classical in
/-- First homogeneous coordinate of the place `τ x` (R9 §2.3): `P x = μ x` if `Δ x ≠ 0`, and
`[P c : Q c] = t (c z₁) / t z₁` if `Δ c = 0`. -/
noncomputable def P (x : K) : E :=
  if D.Δ x = 0 then D.μ (x * D.z₁) * (D.μ D.z₁ - 1) else D.μ x

open Classical in
/-- Second homogeneous coordinate of the place `τ x` (R9 §2.3): `Q x = μ x - 1` if `Δ x ≠ 0`,
and `[P c : Q c] = t (c z₁) / t z₁` if `Δ c = 0`. -/
noncomputable def Q (x : K) : E :=
  if D.Δ x = 0 then (D.μ (x * D.z₁) - 1) * D.μ D.z₁ else D.μ x - 1

lemma P_of_Δ_ne_zero (h : D.Δ x ≠ 0) : D.P x = D.μ x := by simp [P, h]

lemma Q_of_Δ_ne_zero (h : D.Δ x ≠ 0) : D.Q x = D.μ x - 1 := by simp [Q, h]

lemma P_of_Δ_eq_zero (h : D.Δ x = 0) : D.P x = D.μ (x * D.z₁) * (D.μ D.z₁ - 1) := by
  simp [P, h]

lemma Q_of_Δ_eq_zero (h : D.Δ x = 0) : D.Q x = (D.μ (x * D.z₁) - 1) * D.μ D.z₁ := by
  simp [Q, h]

/-- `(P x, Q x) ≠ (0, 0)`. -/
lemma P_ne_zero_or_Q_ne_zero (x : K) : D.P x ≠ 0 ∨ D.Q x ≠ 0 := by
  have h01 (m : E) : m ≠ 0 ∨ m - 1 ≠ 0 := by
    by_cases hm : m = 0
    · right; simp [hm]
    · left; exact hm
  by_cases hx : D.Δ x = 0
  · rw [P_of_Δ_eq_zero D hx, Q_of_Δ_eq_zero D hx]
    rcases h01 (D.μ (x * D.z₁)) with h | h
    · exact Or.inl (mul_ne_zero h D.z₁_N.μ_sub_one_ne_zero)
    · exact Or.inr (mul_ne_zero h D.z₁_N.μ_ne_zero)
  · rw [P_of_Δ_ne_zero D hx, Q_of_Δ_ne_zero D hx]
    exact h01 _

lemma Q_ne_zero_of_P_eq_zero (h : D.P x = 0) : D.Q x ≠ 0 :=
  (D.P_ne_zero_or_Q_ne_zero x).resolve_left (not_not.2 h)

lemma P_ne_zero_of_Q_eq_zero (h : D.Q x = 0) : D.P x ≠ 0 :=
  (D.P_ne_zero_or_Q_ne_zero x).resolve_right (not_not.2 h)

@[simp]
lemma P_zero : D.P 0 = 0 := by
  rw [P_of_Δ_eq_zero D D.Δ_zero, zero_mul, D.μ_of_Δ_eq_zero D.Δ_zero, zero_mul]

lemma Q_zero_ne_zero : D.Q 0 ≠ 0 :=
  D.Q_ne_zero_of_P_eq_zero D.P_zero

lemma P_one : D.P 1 = D.Q 1 := by
  rw [P_of_Δ_eq_zero D D.Δ_one, Q_of_Δ_eq_zero D D.Δ_one, one_mul]
  ring

lemma P_one_ne_zero : D.P 1 ≠ 0 := by
  rw [P_of_Δ_eq_zero D D.Δ_one, one_mul]
  exact mul_ne_zero D.z₁_N.μ_ne_zero D.z₁_N.μ_sub_one_ne_zero

lemma Q_one_ne_zero : D.Q 1 ≠ 0 := D.P_one ▸ D.P_one_ne_zero

lemma ne_zero_of_P_ne_zero (h : D.P x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h D.P_zero

/-! ### (∗): `t (x z) = τ x · t z` -/

/-- For `Δ c = 0` and transverse `z, z' ∈ N`: `t (c z) / t z = t (c z') / t z'` (two
applications of (L2) to `c z z'`). -/
lemma cross_of_Δ_eq_zero_aux (hc0 : c ≠ 0) (hc : D.Δ c = 0) {z' : K}
    (h : D.Transverse z z') :
    D.μ (c * z) * (D.μ z - 1) * ((D.μ (c * z') - 1) * D.μ z') =
      (D.μ (c * z) - 1) * D.μ z * (D.μ (c * z') * (D.μ z' - 1)) := by
  have h₁ : D.Transverse (c * z) z' := h.of_Δ_eq_left (D.Δ_mul_of_Δ_eq_zero hc0 hc h.ne_zero_left)
  have h₂ : D.Transverse (c * z') z :=
    h.symm.of_Δ_eq_left (D.Δ_mul_of_Δ_eq_zero hc0 hc h.ne_zero_right)
  have e₁ := h₁.μ_mul_cross
  have e₂ := h₂.μ_mul_cross
  rw [show c * z' * z = c * z * z' by ring] at e₂
  have := cross_trans (a := D.μ (c * z) * D.μ z') (b := (D.μ (c * z) - 1) * (D.μ z' - 1))
    (c := D.μ (c * z * z')) (d := D.μ (c * z * z') - 1)
    (e := D.μ (c * z') * D.μ z) (f := (D.μ (c * z') - 1) * (D.μ z - 1))
    (by linear_combination -e₁) (by linear_combination e₂) (ne_zero_or_sub_one_ne_zero _)
  linear_combination this

/-- (∗) of R9 §2.3 for `Δ c = 0`: `t (c z) = τ c · t z` for `z ∈ N`, i.e.
`[μ (c z) : μ (c z) - 1] = [P c μ z : Q c (μ z - 1)]`. The definition of `τ c` does not depend on
the choice of `z₁`. -/
theorem μ_cross_of_Δ_eq_zero (hc0 : c ≠ 0) (hc : D.Δ c = 0) (hz : D.N z) :
    D.μ (c * z) * (D.Q c * (D.μ z - 1)) = (D.μ (c * z) - 1) * (D.P c * D.μ z) := by
  obtain ⟨w, hw, hzw, hz₁w⟩ := D.exists_N_transverse hz.Δ_ne_zero D.z₁_N.Δ_ne_zero
  have e₁ := D.cross_of_Δ_eq_zero_aux hc0 hc hzw
  have e₂ := D.cross_of_Δ_eq_zero_aux hc0 hc hz₁w
  rw [D.P_of_Δ_eq_zero hc, D.Q_of_Δ_eq_zero hc]
  have hne : D.μ (c * w) * (D.μ w - 1) ≠ 0 ∨ (D.μ (c * w) - 1) * D.μ w ≠ 0 := by
    by_cases hm : D.μ (c * w) = 0
    · right
      rw [hm, zero_sub]
      exact mul_ne_zero (neg_ne_zero.2 one_ne_zero) hw.μ_ne_zero
    · left
      exact mul_ne_zero hm hw.μ_sub_one_ne_zero
  have := cross_trans e₁ (e := D.μ (c * D.z₁) * (D.μ D.z₁ - 1))
    (f := (D.μ (c * D.z₁) - 1) * D.μ D.z₁) (by linear_combination -e₂) hne
  linear_combination this

lemma Δ_mul_ne_zero_of_notMem_span (hx : x ≠ 0) (hz : D.Δ z ∉ E ∙ D.Δ x) :
    D.Δ (x * z) ≠ 0 := by
  have hz0 : D.Δ z ≠ 0 := fun h ↦ hz (by rw [h]; exact zero_mem _)
  rw [D.Δ_mul _ _ hx (D.ne_zero_of_Δ_ne_zero hz0)]
  intro h
  apply hz
  rw [eq_neg_of_add_eq_zero_right h]
  exact neg_mem (mem_span_singleton_self _)

/-- (∗) of R9 §2.3: for `x ≠ 0` and `z ∈ N` with `Δ z ∉ E Δ x`: `Δ (x z) ≠ 0` and
`t (x z) = τ x · t z`. -/
theorem μ_cross (hx0 : x ≠ 0) (hz : D.N z) (hzx : D.Δ z ∉ E ∙ D.Δ x) :
    D.Δ (x * z) ≠ 0 ∧
      D.μ (x * z) * (D.Q x * (D.μ z - 1)) = (D.μ (x * z) - 1) * (D.P x * D.μ z) := by
  refine ⟨D.Δ_mul_ne_zero_of_notMem_span hx0 hzx, ?_⟩
  by_cases hx : D.Δ x = 0
  · exact D.μ_cross_of_Δ_eq_zero hx0 hx hz
  · rw [D.P_of_Δ_ne_zero hx, D.Q_of_Δ_ne_zero hx]
    exact ((D.transverse_iff).2 ⟨hx, hzx⟩).μ_mul_cross

/-- (∗) for `Δ x = 0` (then every `z ∈ N` is allowed). -/
theorem μ_cross' (hx0 : x ≠ 0) (hx : D.Δ x = 0) (hz : D.N z) :
    D.Δ (x * z) ≠ 0 ∧
      D.μ (x * z) * (D.Q x * (D.μ z - 1)) = (D.μ (x * z) - 1) * (D.P x * D.μ z) :=
  D.μ_cross hx0 hz (by rw [hx, span_singleton_eq_bot.2 rfl, mem_bot]; exact hz.Δ_ne_zero)

/-! ### (L3′) -/

/-- (L3′) of R9 §2.3: `τ c = 1` if `Δ c = 0` and `Δ (1 - c) ≠ 0`. -/
theorem P_eq_Q (hc0 : c ≠ 0) (hc : D.Δ c = 0) (h1c : D.Δ (1 - c) ≠ 0) : D.P c = D.Q c := by
  obtain ⟨z, hz, hz1, -, -⟩ := D.exists_N_notMem_span (D.Δ (1 - c)) 0 0
  have hT : D.Transverse (1 - c) z := (D.transverse_iff).2 ⟨h1c, hz1⟩
  have e := D.μ_cross_of_Δ_eq_zero hc0 hc hz
  rw [D.toAltData.μ_mul_of_Δ_eq_zero hc0 hc hT] at e
  have h : D.μ z * (D.μ z - 1) * (D.P c - D.Q c) = 0 := by linear_combination -e
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (mul_ne_zero hz.μ_ne_zero hz.μ_sub_one_ne_zero)
  · exact sub_eq_zero.1 h

lemma P_ne_zero_of (hc0 : c ≠ 0) (hc : D.Δ c = 0) (h1c : D.Δ (1 - c) ≠ 0) : D.P c ≠ 0 := by
  rcases D.P_ne_zero_or_Q_ne_zero c with h | h
  · exact h
  · rwa [D.P_eq_Q hc0 hc h1c]

/-! ### (M1) and (M1′) -/

/-- (M1) of R9 §2.3: `τ (x y) = τ x τ y` whenever `τ y ∈ Eˣ`. -/
theorem cross_mul (hx0 : x ≠ 0) (hy : D.P y ≠ 0) (hy' : D.Q y ≠ 0) :
    D.P (x * y) * (D.Q x * D.Q y) = D.Q (x * y) * (D.P x * D.P y) := by
  have hy0 := D.ne_zero_of_P_ne_zero hy
  by_cases hyx : D.Δ y ∈ E ∙ D.Δ x
  · obtain ⟨z, hz, hzx, hzxy, hzy⟩ := D.exists_N_notMem_span (D.Δ x) (D.Δ (x * y)) (D.Δ y)
    obtain ⟨hyz, e₁⟩ := D.μ_cross hy0 hz hzy
    have hA0 : D.μ (y * z) ≠ 0 := by
      intro h
      rw [h, zero_mul, zero_sub, neg_one_mul, eq_comm, neg_eq_zero] at e₁
      exact mul_ne_zero hy hz.μ_ne_zero e₁
    have hA1 : D.μ (y * z) ≠ 1 := by
      intro h
      rw [h, one_mul, sub_self, zero_mul] at e₁
      exact mul_ne_zero hy' hz.μ_sub_one_ne_zero e₁
    have hyzN : D.N (y * z) := (D.N_iff).2 ⟨hyz, hA0, hA1⟩
    have hyzx : D.Δ (y * z) ∉ E ∙ D.Δ x := by
      rw [D.Δ_mul _ _ hy0 hz.ne_zero]
      intro h
      exact hzx (by simpa using sub_mem h hyx)
    have e₂ := (D.μ_cross hx0 hyzN hyzx).2
    have e₃ := (D.μ_cross (mul_ne_zero hx0 hy0) hz hzxy).2
    rw [show x * (y * z) = x * y * z by ring] at e₂
    have e₄ := cross_trans (a := D.P (x * y) * D.μ z) (b := D.Q (x * y) * (D.μ z - 1))
      (by linear_combination -e₃) e₂ (ne_zero_or_sub_one_ne_zero _)
    have hs1 := hz.μ_sub_one_ne_zero
    refine mul_left_cancel₀ (mul_ne_zero hs1 hA0) ?_
    linear_combination (D.P (x * y) * D.Q x) * e₁ + D.P y * e₄
  · have hyΔ : D.Δ y ≠ 0 := fun h ↦ hyx (by rw [h]; exact zero_mem _)
    rw [D.P_of_Δ_ne_zero hyΔ] at hy ⊢
    rw [D.Q_of_Δ_ne_zero hyΔ] at hy' ⊢
    have hyN : D.N y := (D.N_iff).2 ⟨hyΔ, hy, fun h ↦ hy' (by rw [h, sub_self])⟩
    obtain ⟨hxy, e⟩ := D.μ_cross hx0 hyN hyx
    rw [D.P_of_Δ_ne_zero hxy, D.Q_of_Δ_ne_zero hxy]
    exact e

/-- Elements `y` with `τ y ∈ Eˣ` (R9 §2.3: the subgroup `G`). -/
def G (x : K) : Prop := D.P x ≠ 0 ∧ D.Q x ≠ 0

variable {D}

lemma G.ne_zero (h : D.G x) : x ≠ 0 := D.ne_zero_of_P_ne_zero h.1

lemma N.G (h : D.N x) : D.G x := by
  rw [PlaceData.G, D.P_of_Δ_ne_zero h.Δ_ne_zero, D.Q_of_Δ_ne_zero h.Δ_ne_zero]
  exact ⟨h.μ_ne_zero, h.μ_sub_one_ne_zero⟩

lemma G.P_mul_eq_zero_iff (hy : D.G y) : D.P (x * y) = 0 ↔ D.P x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have e := D.cross_mul hx0 hy.1 hy.2
  constructor
  · intro h
    rw [h, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at e
    rcases e with e | e | e
    · exact absurd e (D.Q_ne_zero_of_P_eq_zero h)
    · exact e
    · exact absurd e hy.1
  · intro h
    simp only [h, zero_mul, mul_zero, mul_eq_zero] at e
    rcases e with e | e | e
    · exact e
    · exact absurd e (D.Q_ne_zero_of_P_eq_zero h)
    · exact absurd e hy.2

lemma G.Q_mul_eq_zero_iff (hy : D.G y) : D.Q (x * y) = 0 ↔ D.Q x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [D.Q_zero_ne_zero]
  have e := D.cross_mul hx0 hy.1 hy.2
  constructor
  · intro h
    rw [h, zero_mul, mul_eq_zero, mul_eq_zero] at e
    rcases e with e | e | e
    · exact absurd e (D.P_ne_zero_of_Q_eq_zero h)
    · exact e
    · exact absurd e hy.2
  · intro h
    simp only [h, zero_mul, mul_zero, zero_eq_mul, mul_eq_zero] at e
    rcases e with e | e | e
    · exact e
    · exact absurd e (D.P_ne_zero_of_Q_eq_zero h)
    · exact absurd e hy.1

lemma G.mul (hx : D.G x) (hy : D.G y) : D.G (x * y) :=
  ⟨fun h ↦ hx.1 (hy.P_mul_eq_zero_iff.1 h), fun h ↦ hx.2 (hy.Q_mul_eq_zero_iff.1 h)⟩

variable (D)

/-- (M1′) of R9 §2.3: `τ (1 / y) = 1 / τ y`. -/
theorem cross_inv (hy0 : y ≠ 0) : D.P y⁻¹ * D.P y = D.Q y⁻¹ * D.Q y := by
  by_cases hy : D.Δ y ≠ 0
  · have hinv := D.Δ_inv_ne_zero hy
    rw [D.P_of_Δ_ne_zero hy, D.Q_of_Δ_ne_zero hy, D.P_of_Δ_ne_zero hinv, D.Q_of_Δ_ne_zero hinv,
      D.μ_inv hy]
    ring
  push Not at hy
  by_cases hG : D.G y
  · have e := D.cross_mul (inv_ne_zero hy0) hG.1 hG.2
    rw [inv_mul_cancel₀ hy0, D.P_one] at e
    exact (mul_left_cancel₀ D.Q_one_ne_zero e).symm
  by_cases hG' : D.G y⁻¹
  · have e := D.cross_mul hy0 hG'.1 hG'.2
    rw [mul_inv_cancel₀ hy0, D.P_one] at e
    linear_combination -(mul_left_cancel₀ D.Q_one_ne_zero e)
  have hy' : D.Δ y⁻¹ = 0 := by rw [D.Δ_inv hy0, hy, neg_zero]
  simp only [PlaceData.G, not_and_or, not_not] at hG hG'
  have hT := D.transverse_z₁_z₂
  have hT' : D.Transverse (y * D.z₁) (y⁻¹ * D.z₂) :=
    (hT.of_Δ_eq_left (D.Δ_mul_of_Δ_eq_zero hy0 hy hT.ne_zero_left)).of_Δ_eq_right
      (D.Δ_mul_of_Δ_eq_zero (inv_ne_zero hy0) hy' hT.ne_zero_right)
  have hprod : y * D.z₁ * (y⁻¹ * D.z₂) = D.z₁ * D.z₂ := by field_simp
  have hN := D.z₁_N.mul D.z₂_N hT
  have e := hT'.μ_mul
  rw [hprod] at e
  have e₁ := (D.μ_cross' hy0 hy D.z₁_N).2
  have e₂ := (D.μ_cross' (inv_ne_zero hy0) hy' D.z₂_N).2
  rcases hG with h₁ | h₁ <;> rcases hG' with h₂ | h₂
  · -- `τ y = τ (1 / y) = 0`
    exfalso
    rw [h₁, zero_mul, mul_zero] at e₁
    rw [h₂, zero_mul, mul_zero] at e₂
    have m₁ : D.μ (y * D.z₁) = 0 := by
      rcases mul_eq_zero.1 e₁ with h | h
      · exact h
      · exact absurd h (mul_ne_zero (D.Q_ne_zero_of_P_eq_zero h₁) D.z₁_N.μ_sub_one_ne_zero)
    have m₂ : D.μ (y⁻¹ * D.z₂) = 0 := by
      rcases mul_eq_zero.1 e₂ with h | h
      · exact h
      · exact absurd h (mul_ne_zero (D.Q_ne_zero_of_P_eq_zero h₂) D.z₂_N.μ_sub_one_ne_zero)
    rw [m₁, m₂] at e
    exact hN.μ_ne_zero (by linear_combination -e)
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · -- `τ y = τ (1 / y) = ∞`
    exfalso
    rw [h₁, zero_mul, mul_zero, eq_comm, mul_eq_zero] at e₁
    rw [h₂, zero_mul, mul_zero, eq_comm, mul_eq_zero] at e₂
    have m₁ : D.μ (y * D.z₁) = 1 := by
      rcases e₁ with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h (mul_ne_zero (D.P_ne_zero_of_Q_eq_zero h₁) D.z₁_N.μ_ne_zero)
    have m₂ : D.μ (y⁻¹ * D.z₂) = 1 := by
      rcases e₂ with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h (mul_ne_zero (D.P_ne_zero_of_Q_eq_zero h₂) D.z₂_N.μ_ne_zero)
    rw [m₁, m₂] at e
    exact hN.μ_ne_one (by linear_combination e)

variable {D}

lemma P_inv_eq_zero_iff (hx0 : x ≠ 0) : D.P x⁻¹ = 0 ↔ D.Q x = 0 := by
  have e := D.cross_inv hx0
  constructor
  · intro h
    rw [h, zero_mul, eq_comm, mul_eq_zero] at e
    exact e.resolve_left (D.Q_ne_zero_of_P_eq_zero h)
  · intro h
    rw [h, mul_zero, mul_eq_zero] at e
    exact e.resolve_right (D.P_ne_zero_of_Q_eq_zero h)

lemma Q_inv_eq_zero_iff (hx0 : x ≠ 0) : D.Q x⁻¹ = 0 ↔ D.P x = 0 := by
  rw [← P_inv_eq_zero_iff (inv_ne_zero hx0), inv_inv]

lemma G.inv (h : D.G x) : D.G x⁻¹ :=
  ⟨fun e ↦ h.2 ((P_inv_eq_zero_iff h.ne_zero).1 e), fun e ↦ h.1 ((Q_inv_eq_zero_iff h.ne_zero).1 e)⟩

variable (D)

lemma neg_one_G : D.G (-1) := by
  have e := D.cross_inv (neg_ne_zero.2 (one_ne_zero (α := K)))
  rw [inv_neg, inv_one] at e
  constructor
  · intro h
    rw [h, mul_zero, eq_comm, mul_self_eq_zero] at e
    exact D.Q_ne_zero_of_P_eq_zero h e
  · intro h
    rw [h, mul_zero, mul_self_eq_zero] at e
    exact D.P_ne_zero_of_Q_eq_zero h e

/-! ### `τ (-1) = -1` and (B) -/

/-- (B) of R9 §2.4, case (iv), before `τ (-1) = -1` is known: for transverse `a, b` with
`μ a ≠ 0` and `b ∈ N`, `t (a + b) = t b - τ (-1) · t a`. The proof uses `a + b = b (1 - r)`,
`r = -a / b`, `t r = τ (-1) t a / t b`. -/
theorem cross_add_aux (ha0 : D.μ a ≠ 0) (hb : D.N b) (h : D.Transverse a b) :
    D.μ (a + b) * ((D.μ b - 1) * D.Q (-1) * (D.μ a - 1)) =
      (D.μ (a + b) - 1) * (D.μ b * D.Q (-1) * (D.μ a - 1) - D.P (-1) * D.μ a * (D.μ b - 1)) := by
  have hb0 := h.ne_zero_right
  have hab := h.inv_right
  have hΔab := hab.Δ_mul_ne_zero
  have hab0 : a * b⁻¹ ≠ 0 := mul_ne_zero h.ne_zero_left (inv_ne_zero hb0)
  have hΔr0 := h.Δ_neg_div_ne_zero
  have E1 := hab.μ_mul
  rw [D.μ_inv hb.Δ_ne_zero] at E1
  have E2 := D.cross_mul hab0 D.neg_one_G.1 D.neg_one_G.2
  rw [D.P_of_Δ_ne_zero hΔr0, D.Q_of_Δ_ne_zero hΔr0, D.P_of_Δ_ne_zero hΔab,
    D.Q_of_Δ_ne_zero hΔab] at E2
  set m := D.μ a
  set s := D.μ b
  set n := D.μ (a * b⁻¹)
  set k := D.μ (a * b⁻¹ * -1)
  set e₁ := D.P (-1)
  set e₂ := D.Q (-1)
  have he₁ : e₁ ≠ 0 := D.neg_one_G.1
  have hn : n ≠ 0 := by
    intro hn
    rw [hn, zero_mul, eq_comm] at E1
    exact mul_ne_zero ha0 (sub_ne_zero.2 (Ne.symm hb.μ_ne_one)) E1
  have hk : k ≠ 0 := by
    intro hk
    rw [hk, zero_mul, zero_sub, neg_one_mul, eq_comm, neg_eq_zero] at E2
    exact mul_ne_zero hn he₁ E2
  have hΔ1r : D.Δ (1 - a * b⁻¹ * -1) = k • D.Δ a + (-k) • D.Δ b := by
    rw [D.Δ_one_sub hΔr0, h.Δ_neg_div, smul_sub, neg_smul, sub_eq_add_neg]
  have hμ1r : D.μ (1 - a * b⁻¹ * -1) = k⁻¹ := D.μ_one_sub hΔr0 hk
  have hT : D.Transverse b (1 - a * b⁻¹ * -1) :=
    h.of_eq (a := 0) (b := 1) (by simp) hΔ1r (by simpa using hk)
  have E3 := hT.μ_mul_cross
  rw [← h.add_eq_mul, hμ1r] at E3
  set M := D.μ (a + b)
  have E4 := cross_trans (a := k) (b := k - 1) (c := n * e₁) (d := (n - 1) * e₂)
    (e := m * (1 - s) * e₁) (f := -(m - 1) * s * e₂) (by linear_combination E2)
    (by linear_combination (-e₁ * e₂) * E1) (Or.inl (mul_ne_zero hn he₁))
  have hkk : k * k⁻¹ = 1 := mul_inv_cancel₀ hk
  have := cross_trans (a := M) (b := M - 1) (c := s) (d := (s - 1) * (1 - k))
    (e := s * e₂ * (m - 1) - e₁ * m * (s - 1)) (f := (s - 1) * e₂ * (m - 1))
    (by linear_combination k * E3 + ((M - 1) * s - M * (s - 1)) * hkk)
    (by linear_combination (1 - s) * E4) (Or.inl hb.μ_ne_zero)
  linear_combination this

/-- For transverse `x, y ∈ N`: `(τ (-1) + 1) (μ x - μ y) = 0` (compare `cross_add_aux` for
`(x, y)` and `(y, x)`). -/
lemma neg_one_add_mul_sub_eq_zero (hx : D.N x) (hy : D.N y) (h : D.Transverse x y) :
    (D.P (-1) + D.Q (-1)) * (D.μ x - D.μ y) = 0 := by
  have e₁ := D.cross_add_aux hx.μ_ne_zero hy h
  have e₂ := D.cross_add_aux hy.μ_ne_zero hx h.symm
  rw [add_comm y x] at e₂
  have := cross_trans
    (a := D.μ y * D.Q (-1) * (D.μ x - 1) - D.P (-1) * D.μ x * (D.μ y - 1))
    (b := (D.μ y - 1) * D.Q (-1) * (D.μ x - 1)) (by linear_combination -e₁) e₂
    (ne_zero_or_sub_one_ne_zero _)
  have hne : (D.μ y - 1) * D.Q (-1) * (D.μ x - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hy.μ_sub_one_ne_zero D.neg_one_G.2) hx.μ_sub_one_ne_zero
  exact mul_left_cancel₀ hne (by linear_combination this)

/-- R9 §2.4 (B): `τ (-1) = -1`. -/
theorem P_neg_one : D.P (-1) = -D.Q (-1) := by
  by_contra hne
  have he : D.P (-1) + D.Q (-1) ≠ 0 := fun h ↦ hne (by linear_combination h)
  have hT := D.transverse_z₁_z₂
  have hN₁₂ := D.z₁_N.mul D.z₂_N hT
  have h₁ := (mul_eq_zero.1 (D.neg_one_add_mul_sub_eq_zero D.z₁_N D.z₂_N hT)).resolve_left he
  have h₂ := (mul_eq_zero.1
    (D.neg_one_add_mul_sub_eq_zero D.z₁_N hN₁₂ hT.mul_right)).resolve_left he
  have e := hT.μ_mul
  rw [← sub_eq_zero.1 h₂, ← sub_eq_zero.1 h₁] at e
  have : D.μ D.z₁ * (D.μ D.z₁ - 1) = 0 := by linear_combination e
  exact mul_ne_zero D.z₁_N.μ_ne_zero D.z₁_N.μ_sub_one_ne_zero this

/-- `t (-y) = ∞` iff `t y = ∞` (from `τ (-1) = -1`). -/
lemma μ_mul_neg_one_eq_one_iff (hy : D.Δ y ≠ 0) : D.μ (y * -1) = 1 ↔ D.μ y = 1 := by
  have hy' : D.Δ (y * -1) ≠ 0 := by rwa [mul_neg_one, D.Δ_neg]
  have e := D.cross_mul (D.ne_zero_of_Δ_ne_zero hy) D.neg_one_G.1 D.neg_one_G.2
  rw [D.P_of_Δ_ne_zero hy', D.Q_of_Δ_ne_zero hy', D.P_of_Δ_ne_zero hy, D.Q_of_Δ_ne_zero hy,
    D.P_neg_one] at e
  have hQ := D.neg_one_G.2
  constructor
  · intro h1
    rw [h1, sub_self, zero_mul, one_mul] at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hQ)
  · intro h1
    rw [h1, sub_self, zero_mul, mul_zero, one_mul, eq_comm, mul_eq_zero] at e
    rcases e with e | e
    · exact sub_eq_zero.1 e
    · exact absurd (neg_eq_zero.1 e) hQ

variable {D}

/-- R9 §2.4 (B), case (i): if `t a = t b = 0` then `t (a + b) = 0`. -/
lemma μ_add_eq_zero (h : D.Transverse a b) (ha : D.μ a = 0) (hb : D.μ b = 0) :
    D.μ (a + b) = 0 := by
  have hΔa := h.Δ_ne_zero_left
  have hΔb := h.Δ_ne_zero_right
  have h1a := D.one_sub_ne_zero_of_Δ_ne_zero hΔa
  have h1b := D.one_sub_ne_zero_of_Δ_ne_zero hΔb
  have hΔ1a : D.Δ (1 - a) = 0 := (D.μ_eq_zero_iff hΔa).1 ha
  have hΔ1b : D.Δ (1 - b) = 0 := (D.μ_eq_zero_iff hΔb).1 hb
  -- `τ (1 - a) = τ (1 - b) = 1`
  have ea := D.P_eq_Q h1a hΔ1a (by rwa [sub_sub_cancel])
  have eb := D.P_eq_Q h1b hΔ1b (by rwa [sub_sub_cancel])
  have hGa : D.G (1 - a) := ⟨D.P_ne_zero_of h1a hΔ1a (by rwa [sub_sub_cancel]),
    ea ▸ D.P_ne_zero_of h1a hΔ1a (by rwa [sub_sub_cancel])⟩
  have hGb : D.G (1 - b) := ⟨D.P_ne_zero_of h1b hΔ1b (by rwa [sub_sub_cancel]),
    eb ▸ D.P_ne_zero_of h1b hΔ1b (by rwa [sub_sub_cancel])⟩
  set c := (1 - a) * (1 - b) with hc
  have hc0 : c ≠ 0 := mul_ne_zero h1a h1b
  have hΔc : D.Δ c = 0 := by rw [hc, D.Δ_mul _ _ h1a h1b, hΔ1a, hΔ1b, add_zero]
  have hGc := hGa.mul hGb
  have ec : D.P c = D.Q c := by
    have e := D.cross_mul h1a hGb.1 hGb.2
    rw [← ea, ← eb] at e
    exact mul_right_cancel₀ (mul_ne_zero hGa.1 hGb.1) e
  have ec' : D.P c⁻¹ = D.Q c⁻¹ := by
    have e := D.cross_inv hc0
    rw [ec] at e
    exact mul_right_cancel₀ hGc.2 e
  have hGc' := hGc.inv
  -- `t (a b) = 0`
  have hΔab := h.Δ_mul_ne_zero
  have eab := h.μ_mul
  rw [ha, hb] at eab
  have hab : D.μ (a * b) = 0 := by linear_combination -eab
  -- `q = a b / c` has `τ q = 0`
  have hΔq : D.Δ (a * b * c⁻¹) ≠ 0 := by
    rwa [D.Δ_mul _ _ (mul_ne_zero h.ne_zero_left h.ne_zero_right) (inv_ne_zero hc0),
      D.Δ_inv hc0, hΔc, neg_zero, add_zero]
  have eq := D.cross_mul (mul_ne_zero h.ne_zero_left h.ne_zero_right) hGc'.1 hGc'.2
  rw [D.P_of_Δ_ne_zero hΔab, hab, zero_mul, mul_zero, D.Q_of_Δ_ne_zero hΔab, hab,
    D.P_of_Δ_ne_zero hΔq] at eq
  have hq : D.μ (a * b * c⁻¹) = 0 := by
    rcases mul_eq_zero.1 eq with e | e
    · exact e
    · exact absurd e (mul_ne_zero (by norm_num) hGc'.2)
  have hΔ1q : D.Δ (1 - a * b * c⁻¹) = 0 := (D.μ_eq_zero_iff hΔq).1 hq
  have key : 1 - (a + b) = (1 - a * b * c⁻¹) * c := by
    rw [hc]
    field_simp
    ring
  have hΔ1ab : D.Δ (1 - (a + b)) = 0 := by
    rw [key]
    rcases eq_or_ne (1 - a * b * c⁻¹) 0 with h0 | h0
    · rw [h0, zero_mul, D.Δ_zero]
    · rw [D.Δ_mul _ _ h0 hc0, hΔ1q, hΔc, add_zero]
  exact (D.μ_eq_zero_iff h.Δ_add_ne_zero).2 hΔ1ab

/-- R9 §2.4 (B), case (ii): if `t b = 0 ≠ t a` then `t (a + b) = t a`. -/
lemma μ_add_cross_of_μ_eq_zero (h : D.Transverse a b) (ha : D.μ a ≠ 0) (hb : D.μ b = 0) :
    D.μ (a + b) * (D.μ a - 1) = (D.μ (a + b) - 1) * D.μ a := by
  have hΔa := h.Δ_ne_zero_left
  have ha0 := h.ne_zero_left
  have hba := h.symm.inv_right
  have hΔba := hba.Δ_mul_ne_zero
  have e := hba.μ_mul
  rw [hb, D.μ_inv hΔa, zero_mul] at e
  have hn : D.μ (b * a⁻¹) = 0 := by
    have : D.μ (b * a⁻¹) * D.μ a = 0 := by linear_combination -e
    exact (mul_eq_zero.1 this).resolve_right ha
  have hΔr := h.symm.Δ_neg_div_ne_zero
  have er := D.cross_mul (mul_ne_zero h.ne_zero_right (inv_ne_zero ha0)) D.neg_one_G.1
    D.neg_one_G.2
  rw [D.P_of_Δ_ne_zero hΔr, D.Q_of_Δ_ne_zero hΔba, D.P_of_Δ_ne_zero hΔba, hn, zero_mul,
    mul_zero] at er
  have hr : D.μ (b * a⁻¹ * -1) = 0 := by
    rcases mul_eq_zero.1 er with e | e
    · exact e
    · exact absurd e (mul_ne_zero (by norm_num) D.neg_one_G.2)
  -- `c = 1 + b / a` has `Δ c = 0 ≠ Δ (1 - c)`, so `τ c = 1`
  set c := 1 - b * a⁻¹ * -1 with hc
  have hΔc : D.Δ c = 0 := (D.μ_eq_zero_iff hΔr).1 hr
  have hc0 : c ≠ 0 := D.one_sub_ne_zero_of_Δ_ne_zero hΔr
  have hΔ1c : D.Δ (1 - c) ≠ 0 := by rwa [hc, sub_sub_cancel]
  have ec := D.P_eq_Q hc0 hΔc hΔ1c
  have hPc := D.P_ne_zero_of hc0 hΔc hΔ1c
  have hac : a + b = a * c := by
    rw [hc]
    field_simp
    ring
  have e' := D.cross_mul ha0 hPc (ec ▸ hPc)
  rw [← hac, ← ec, D.P_of_Δ_ne_zero h.Δ_add_ne_zero, D.Q_of_Δ_ne_zero h.Δ_add_ne_zero,
    D.P_of_Δ_ne_zero hΔa, D.Q_of_Δ_ne_zero hΔa] at e'
  exact mul_right_cancel₀ hPc (by linear_combination e')

variable (D)

/-- R9 §2.4 (B): for transverse `a, b`, not both with `t = ∞`, `t (a + b) = t a + t b` in
`ℙ¹(E)`, i.e. `[μ (a + b) : μ (a + b) - 1] = [μ a (μ b - 1) + μ b (μ a - 1) : (μ a - 1)(μ b - 1)]`.
(`Δ (a + b) ≠ 0` is `AltData.Transverse.Δ_add_ne_zero`.) -/
theorem cross_add (h : D.Transverse a b) (h1 : D.μ a ≠ 1 ∨ D.μ b ≠ 1) :
    D.μ (a + b) * ((D.μ a - 1) * (D.μ b - 1)) =
      (D.μ (a + b) - 1) * (D.μ a * (D.μ b - 1) + D.μ b * (D.μ a - 1)) := by
  by_cases ha : D.μ a = 0
  · by_cases hb : D.μ b = 0
    · rw [μ_add_eq_zero h ha hb, ha, hb]
      ring
    · have e := μ_add_cross_of_μ_eq_zero h.symm hb ha
      rw [add_comm b a] at e
      rw [ha]
      linear_combination -e
  by_cases hb : D.μ b = 0
  · have e := μ_add_cross_of_μ_eq_zero h ha hb
    rw [hb]
    linear_combination -e
  have hQ := D.neg_one_G.2
  rcases h1 with h1 | h1
  · have haN : D.N a := (D.N_iff).2 ⟨h.Δ_ne_zero_left, ha, h1⟩
    have e := D.cross_add_aux hb haN h.symm
    rw [add_comm b a, D.P_neg_one] at e
    exact mul_left_cancel₀ hQ (by linear_combination e)
  · have hbN : D.N b := (D.N_iff).2 ⟨h.Δ_ne_zero_right, hb, h1⟩
    have e := D.cross_add_aux ha hbN h
    rw [D.P_neg_one] at e
    exact mul_left_cancel₀ hQ (by linear_combination e)

/-- R9 §2.4 (B) for finite values: if `t a, t b ≠ ∞` for transverse `a, b`, then
`t (a + b) ≠ ∞` and `t (a + b) = t a + t b`. -/
theorem t_add (h : D.Transverse a b) (ha : D.μ a ≠ 1) (hb : D.μ b ≠ 1) :
    D.μ (a + b) ≠ 1 ∧ D.t (a + b) = D.t a + D.t b := by
  have ha' : D.μ a - 1 ≠ 0 := sub_ne_zero.2 ha
  have hb' : D.μ b - 1 ≠ 0 := sub_ne_zero.2 hb
  obtain ⟨h1, h2⟩ := div_sub_one_eq_of_cross (D.cross_add h (Or.inl ha)) (mul_ne_zero ha' hb')
  refine ⟨h1, ?_⟩
  rw [AltData.t, h2, AltData.t, AltData.t]
  field_simp

/-! ### (A): `τ (1 - x) = 1 - τ x` -/

/-- R9 §2.4 (A), the case `Δ x = Δ (1 - x) = 0`, half of it: if `τ (1 - x) ≠ ∞` then
`τ x ≠ ∞` and `τ x + τ (1 - x) = 1`. With `z = z₁`, `z' = z₂`, `w = (1 - x) z + z'`, compare
`t (z + z') = t z + t z'` with `t (x z + w) = τ x t z + τ (1 - x) t z + t z'`. -/
theorem one_sub_aux (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hx : D.Δ x = 0) (h1x : D.Δ (1 - x) = 0)
    (hQ : D.Q (1 - x) ≠ 0) :
    D.Q x ≠ 0 ∧ D.P x * D.Q (1 - x) + D.P (1 - x) * D.Q x = D.Q x * D.Q (1 - x) := by
  have hT := D.transverse_z₁_z₂
  have hz := D.z₁_N
  have hz' := D.z₂_N
  have h1x0 : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  set z := D.z₁
  set z' := D.z₂
  -- `t (z + z') = t z + t z'`
  obtain ⟨hM1, hM⟩ := D.t_add hT hz.μ_ne_one hz'.μ_ne_one
  -- `u = (1 - x) z` has `t u = τ (1 - x) t z`
  obtain ⟨hu, eu⟩ := D.μ_cross' h1x0 h1x hz
  obtain ⟨hu1, htu⟩ := div_sub_one_eq_of_cross eu (mul_ne_zero hQ hz.μ_sub_one_ne_zero)
  set u := (1 - x) * z with hu_def
  have hΔu : D.Δ u = D.Δ z := D.Δ_mul_of_Δ_eq_zero h1x0 h1x hz.ne_zero
  have hTu : D.Transverse u z' := hT.of_Δ_eq_left hΔu
  -- `w = u + z'` has `t w = t u + t z'`
  obtain ⟨hw1, htw⟩ := D.t_add hTu hu1 hz'.μ_ne_one
  -- `x z` and `w` are transverse
  have hr1 : D.μ (u * z'⁻¹ * -1) ≠ 1 := by
    have hTu' := hTu.inv_right
    rw [Ne, D.μ_mul_neg_one_eq_one_iff hTu'.Δ_mul_ne_zero]
    intro hn
    have e := hTu'.μ_mul
    rw [hn, D.μ_inv hz'.Δ_ne_zero, one_mul] at e
    have : D.μ z' * (D.μ u - 1) = 0 := by linear_combination e
    exact mul_ne_zero hz'.μ_ne_zero (sub_ne_zero.2 hu1) this
  have hΔxz : D.Δ (x * z) = (1 : E) • D.Δ z + (0 : E) • D.Δ z' := by
    rw [D.Δ_mul_of_Δ_eq_zero hx0 hx hz.ne_zero]
    simp
  have hΔw : D.Δ (u + z') =
      D.μ (u * z'⁻¹ * -1) • D.Δ z + (1 - D.μ (u * z'⁻¹ * -1)) • D.Δ z' := by
    rw [hTu.Δ_add, hΔu]
  have hTxw : D.Transverse (x * z) (u + z') :=
    hT.of_eq hΔxz hΔw (by simpa [sub_eq_zero] using Ne.symm hr1)
  have hsum : x * z + (u + z') = z + z' := by rw [hu_def]; ring
  -- `τ x ≠ ∞`
  have ex := (D.μ_cross' hx0 hx hz).2
  have hQx : D.Q x ≠ 0 := by
    intro hQx
    rw [hQx, zero_mul, mul_zero, eq_comm, mul_eq_zero] at ex
    have hxz : D.μ (x * z) = 1 := by
      rcases ex with e | e
      · exact sub_eq_zero.1 e
      · exact absurd e (mul_ne_zero (D.P_ne_zero_of_Q_eq_zero hQx) hz.μ_ne_zero)
    have es := D.cross_add hTxw (Or.inr hw1)
    rw [hsum, hxz] at es
    have : (D.μ (z + z') - 1) * (D.μ (u + z') - 1) = 0 := by linear_combination -es
    rcases mul_eq_zero.1 this with e | e
    · exact hM1 (sub_eq_zero.1 e)
    · exact hw1 (sub_eq_zero.1 e)
  refine ⟨hQx, ?_⟩
  obtain ⟨hxz1, htxz⟩ := div_sub_one_eq_of_cross ex (mul_ne_zero hQx hz.μ_sub_one_ne_zero)
  obtain ⟨-, hts⟩ := D.t_add hTxw hxz1 hw1
  rw [hsum] at hts
  have key : D.t (x * z) + D.t u = D.t z := by linear_combination -hts + hM - htw
  rw [AltData.t, htxz, AltData.t, htu, AltData.t] at key
  have hs := hz.μ_ne_zero
  have hs1 := hz.μ_sub_one_ne_zero
  field_simp at key
  linear_combination key

/-- R9 §2.4 (A): `τ (1 - x) = 1 - τ x` in `ℙ¹(E)` for `x ≠ 0, 1`, i.e.
`[P (1 - x) : Q (1 - x)] = [Q x - P x : Q x]`. -/
theorem cross_one_sub (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    D.P (1 - x) * D.Q x = D.Q (1 - x) * (D.Q x - D.P x) := by
  have h1x0 : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  by_cases hx : D.Δ x = 0 <;> by_cases h1x : D.Δ (1 - x) = 0
  · by_cases hQ : D.Q (1 - x) = 0
    · have hQx : D.Q x = 0 := by
        by_contra hQx
        have := (D.one_sub_aux h1x0 (by simpa using hx0) h1x (by rwa [sub_sub_cancel])
          (by rwa [sub_sub_cancel])).1
        exact this hQ
      rw [hQ, hQx]
      ring
    · obtain ⟨-, e⟩ := D.one_sub_aux hx0 hx1 hx h1x hQ
      linear_combination e
  · have e := D.P_eq_Q hx0 hx h1x
    have hμ : D.μ (1 - x) = 0 := (D.μ_eq_zero_iff h1x).2 (by rwa [sub_sub_cancel])
    rw [D.P_of_Δ_ne_zero h1x, hμ, e]
    ring
  · have hμ : D.μ x = 0 := (D.μ_eq_zero_iff hx).2 h1x
    have e := D.P_eq_Q h1x0 h1x (by rwa [sub_sub_cancel])
    rw [D.P_of_Δ_ne_zero hx, D.Q_of_Δ_ne_zero hx, hμ, e]
    ring
  · have hμ : D.μ x ≠ 0 := fun h ↦ h1x ((D.μ_eq_zero_iff hx).1 h)
    rw [D.P_of_Δ_ne_zero hx, D.Q_of_Δ_ne_zero hx, D.P_of_Δ_ne_zero h1x, D.Q_of_Δ_ne_zero h1x,
      D.μ_one_sub hx hμ]
    field_simp
    ring

end PlaceData

end MilnorAlgDep.AlternatingPairs
