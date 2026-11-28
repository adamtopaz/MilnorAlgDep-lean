module

public import Mathlib

/-!
# Kaplansky
-/

@[expose] public section

open Polynomial

namespace MilnorAlgDep

namespace Kaplansky

theorem add_ne_zero_of_pow_eq {Ω : Type*} [Field Ω] [CharZero Ω] {θ θ' : Ω} (hne : θ ≠ θ')
    {c : ℕ} {n : ℕ} (hn : n ≠ 0) (h : (θ' + c) ^ n = (θ + c) ^ n) : θ + c ≠ 0 := by
  intro hc
  rw [hc, zero_pow hn, pow_eq_zero_iff hn] at h
  exact hne (by linear_combination hc - h)

theorem ratio_injective {Ω : Type*} [Field Ω] [CharZero Ω] {θ θ' : Ω} (hne : θ ≠ θ')
    (hc : ∀ c : ℕ, θ + c ≠ 0) : Function.Injective fun c : ℕ ↦ (θ' + c) / (θ + c) := by
  intro c d hcd
  simp only at hcd
  rw [div_eq_div_iff (hc c) (hc d)] at hcd
  have : (θ' - θ) * ((d : Ω) - c) = 0 := by linear_combination hcd
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · exact (Nat.cast_injective (sub_eq_zero.1 h)).symm

theorem false_of_numberField {K : Type*} [Field K] [NumberField K] {α α' : K} (hne : α ≠ α')
    (h : ∀ c : ℕ, ∃ n : ℕ, n ≠ 0 ∧ (α' + c) ^ n = (α + c) ^ n) : False := by
  have hc : ∀ c : ℕ, α + c ≠ 0 := fun c ↦ by
    obtain ⟨n, hn, hpow⟩ := h c
    exact add_ne_zero_of_pow_eq hne hn hpow
  refine Set.infinite_of_injective_forall_mem (ratio_injective hne hc) (fun c ↦ ?_)
    (NumberField.Embeddings.finite_of_norm_le K ℂ 1)
  obtain ⟨n, hn, hpow⟩ := h c
  have hζ : ((α' + c) / (α + c)) ^ n = 1 := by
    rw [div_pow, hpow, div_self (pow_ne_zero _ (hc c))]
  refine ⟨IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (hζ ▸ isIntegral_one), fun φ ↦ ?_⟩
  exact (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) hn).le

theorem false_of_charZero {Ω : Type*} [Field Ω] [CharZero Ω] {θ θ' : Ω} (hne : θ ≠ θ')
    (h : ∀ c : ℕ, ∃ n : ℕ, n ≠ 0 ∧ (θ' + c) ^ n = (θ + c) ^ n) : False := by
  have hc : ∀ c : ℕ, θ + c ≠ 0 := fun c ↦ by
    obtain ⟨n, hn, hpow⟩ := h c
    exact add_ne_zero_of_pow_eq hne hn hpow
  set ζ : ℕ → Ω := fun c ↦ (θ' + c) / (θ + c) with hζdef
  have hζ : ∀ c, IsIntegral ℚ (ζ c) := fun c ↦ by
    obtain ⟨n, hn, hpow⟩ := h c
    have : ζ c ^ n = 1 := by rw [hζdef, div_pow, hpow, div_self (pow_ne_zero _ (hc c))]
    exact IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (this ▸ isIntegral_one)
  have h01 : ζ 1 ≠ ζ 0 := fun h ↦ one_ne_zero ((ratio_injective hne hc) h)
  let K := IntermediateField.adjoin ℚ ({ζ 0, ζ 1} : Set Ω)
  have hfd : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro x (rfl | rfl)
    · exact hζ 0
    · exact hζ 1)
  have : NumberField K := ⟨⟩
  have h0K : ζ 0 ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
  have h1K : ζ 1 ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
  have hθ0 : θ ≠ 0 := by simpa using hc 0
  have hθ1 : θ + 1 ≠ 0 := by simpa using hc 1
  have hθ : θ = (1 - ζ 1) / (ζ 1 - ζ 0) := by
    rw [eq_div_iff (sub_ne_zero.2 h01)]
    simp only [hζdef, Nat.cast_one, Nat.cast_zero, add_zero]
    field_simp
    ring
  have hθK : θ ∈ K := by
    rw [hθ]
    exact div_mem (sub_mem (one_mem K) h1K) (sub_mem h1K h0K)
  have hθ'K : θ' ∈ K := by
    have : θ' = ζ 0 * θ := by
      simp only [hζdef, Nat.cast_zero, add_zero]
      field_simp
    rw [this]
    exact mul_mem h0K hθK
  refine false_of_numberField (K := K) (α := ⟨θ, hθK⟩) (α' := ⟨θ', hθ'K⟩)
    (fun h ↦ hne (congrArg Subtype.val h)) (fun c ↦ ?_)
  obtain ⟨n, hn, hpow⟩ := h c
  exact ⟨n, hn, Subtype.ext (by simpa using hpow)⟩

/-- An element `θ` outside the image of `K` that is algebraic over `K` has two distinct
conjugates `θ₁ ≠ θ₂` in the algebraic closure of `K`: every polynomial over `K` vanishing at
`θ` vanishes at `θ₁` and at `θ₂`. -/
theorem exists_two_conjugates {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
    {θ : E} (hint : IsIntegral K θ) (hθ : θ ∉ (algebraMap K E).range) :
    ∃ θ₁ θ₂ : AlgebraicClosure K, θ₁ ≠ θ₂ ∧
      ∀ q : K[X], aeval θ q = 0 → aeval θ₁ q = 0 ∧ aeval θ₂ q = 0 := by
  classical
  have hdeg : 1 < (minpoly K θ).natDegree := by
    have h1 := minpoly.natDegree_pos hint
    have h2 : (minpoly K θ).natDegree ≠ 1 := fun h ↦ hθ (minpoly.natDegree_eq_one_iff.1 h)
    omega
  set s := ((minpoly K θ).map (algebraMap K (AlgebraicClosure K))).roots
  have hnodup : s.Nodup := nodup_roots (minpoly.irreducible hint).separable.map
  have hcard : 1 < s.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      IsAlgClosed.card_roots_map_eq_natDegree_of_injective _ (algebraMap K _).injective]
    exact hdeg
  obtain ⟨θ₁, h₁, θ₂, h₂, hne⟩ := Finset.one_lt_card.1 hcard
  have hroot : ∀ z ∈ s.toFinset, aeval z (minpoly K θ) = 0 := fun z hz ↦ by
    rw [Multiset.mem_toFinset, mem_roots_map (minpoly.ne_zero hint)] at hz
    rwa [aeval_def]
  refine ⟨θ₁, θ₂, hne, fun q hq ↦ ?_⟩
  obtain ⟨r, rfl⟩ := minpoly.dvd K θ hq
  simp [hroot θ₁ h₁, hroot θ₂ h₂]

/-- The algebra form of Kaplansky's theorem: if every non-zero element of `E` has a non-zero
power in the image of `K`, then `algebraMap K E` is surjective. -/
theorem surjective_algebraMap_of_pow_mem {K E : Type*} [Field K] [CharZero K] [Field E]
    [Algebra K E] (h : ∀ x : E, x ≠ 0 → ∃ n : ℕ, n ≠ 0 ∧ x ^ n ∈ (algebraMap K E).range) :
    Function.Surjective (algebraMap K E) := by
  intro θ
  by_contra hθ
  change θ ∉ (algebraMap K E).range at hθ
  have hθc : ∀ c : K, θ + algebraMap K E c ∉ (algebraMap K E).range := by
    rintro c ⟨a, ha⟩
    exact hθ ⟨a - c, by rw [map_sub, ha, add_sub_cancel_right]⟩
  have hne0 : ∀ c : K, θ + algebraMap K E c ≠ 0 := fun c h0 ↦
    hθc c ⟨0, by rw [map_zero, h0]⟩
  have hint : IsIntegral K θ := by
    obtain ⟨n, hn, a, ha⟩ := h θ (by simpa using hne0 0)
    exact ⟨X ^ n - C a, monic_X_pow_sub_C a hn, by simp [ha]⟩
  obtain ⟨θ₁, θ₂, hne, hconj⟩ := exists_two_conjugates hint hθ
  refine false_of_charZero hne (fun c ↦ ?_)
  obtain ⟨n, hn, a, ha⟩ := h _ (hne0 c)
  refine ⟨n, hn, ?_⟩
  have hq : aeval θ ((X + C (c : K)) ^ n - C a) = 0 := by simp [ha]
  obtain ⟨e₁, e₂⟩ := hconj _ hq
  simp only [map_sub, map_pow, map_add, aeval_X, aeval_C, map_natCast] at e₁ e₂
  linear_combination e₂ - e₁

end Kaplansky

open Kaplansky

/-- **Theorem K** (Kaplansky). -/
theorem subfield_eq_top_of_forall_pow_mem {E : Type*} [Field E] [CharZero E] (F : Subfield E)
    (h : ∀ x : E, x ≠ 0 → ∃ n : ℕ, n ≠ 0 ∧ x ^ n ∈ F) : F = ⊤ := by
  have hs := surjective_algebraMap_of_pow_mem (K := F) (E := E) fun x hx ↦ by
    obtain ⟨n, hn, hxn⟩ := h x hx
    exact ⟨n, hn, ⟨x ^ n, hxn⟩, rfl⟩
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨a, rfl⟩ := hs x
  exact a.2

/-- **Theorem K**, contrapositive form: if `F ≠ ⊤`, some non-zero `x : E` has no non-zero
power in `F`. -/
theorem exists_forall_pow_notMem_of_ne_top {E : Type*} [Field E] [CharZero E] {F : Subfield E}
    (hF : F ≠ ⊤) : ∃ x : E, x ≠ 0 ∧ ∀ n : ℕ, n ≠ 0 → x ^ n ∉ F := by
  by_contra! h
  exact hF (subfield_eq_top_of_forall_pow_mem F h)

end MilnorAlgDep
