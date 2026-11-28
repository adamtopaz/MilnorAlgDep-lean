module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# A theorem of Kaplansky in characteristic `0`

Work package K3a of the Kronecker programme (issue #35): Lemma `lem:kaplansky` of the working
notes `notes/kronecker.tex` (branch `kronecker`). It is not part of the blueprint
`milnor-k-fields.tex`. This is one of the two places where the arithmetic of the constant field
enters the reconstruction of `F(t)` from its rational Milnor K-ring ("visibility of finite
extensions").

The statement is the commutative, characteristic `0` case of I. Kaplansky, *A theorem on
division rings*, Canad. J. Math. 3 (1951), 290–292: if `F ⊆ E` are fields of characteristic `0`
and every non-zero element of `E` has a non-zero power in `F`, then `E = F`.

## Main statements

* `MilnorAlgDep.subfield_eq_top_of_forall_pow_mem` (**Theorem K**), for `F : Subfield E`.
* `MilnorAlgDep.exists_forall_pow_notMem_of_ne_top`: the contrapositive form used later, an
  element `x ≠ 0` of `E` with `x ^ n ∉ F` for all `n ≠ 0` when `F ≠ ⊤`.
* `MilnorAlgDep.surjective_algebraMap_of_pow_mem`: the same for an arbitrary field extension
  `algebraMap K E`, from which the `Subfield` form is derived.

## Proof

Let `θ ∈ E` be outside `K`. It is a root of `X ^ n - θ ^ n ∈ K[X]`, so it is algebraic, and its
minimal polynomial `p` is separable of degree `≥ 2`. It therefore has two distinct roots
`θ₁ ≠ θ₂` in the algebraic closure `Ω` of `K`, and every `q ∈ K[X]` with `q(θ) = 0` is divisible
by `p`, so vanishes at `θ₁` and `θ₂` (`Kaplansky.exists_two_conjugates`). For every `c : ℕ` some
power `(θ + c) ^ n` with `n ≠ 0` lies in `K`; applying this to `q = (X + c) ^ n - (θ + c) ^ n` gives
`(θ₂ + c) ^ n = (θ₁ + c) ^ n`. Then (`Kaplansky.false_of_charZero`) the numbers
`ζ_c = (θ₂ + c) / (θ₁ + c)` are roots of unity, pairwise distinct, and they, `θ₁` and `θ₂` lie in
the number field `ℚ(ζ₀, ζ₁)` because `θ₁ = (1 - ζ₁) / (ζ₁ - ζ₀)` and `θ₂ = ζ₀ θ₁`. A number field
has only finitely many roots of unity (`Kaplansky.false_of_numberField`, via
`NumberField.Embeddings.finite_of_norm_le`: finitely many algebraic integers all of whose
conjugates have absolute value `≤ 1`).

## Relation to the outline

Instead of an `F`-embedding `F(θ) → Ω` sending `θ` to a conjugate `θ' ≠ θ`, two distinct roots
`θ₁ ≠ θ₂` of the minimal polynomial in `Ω = AlgebraicClosure K` are used, and only polynomial
identities are transported (by divisibility by the minimal polynomial); `E` need not embed into
`Ω`. The shifts `c` run over `ℕ` instead of `ℤ`.
-/

@[expose] public section

open Polynomial

namespace MilnorAlgDep

namespace Kaplansky

variable {Ω : Type*} [Field Ω] [CharZero Ω]

omit [CharZero Ω] in
theorem add_ne_zero_of_pow_eq {θ θ' : Ω} (hne : θ ≠ θ') {c n : ℕ} (hn : n ≠ 0)
    (h : (θ' + c) ^ n = (θ + c) ^ n) : θ + c ≠ 0 := by
  intro hc
  rw [hc, zero_pow hn, pow_eq_zero_iff hn] at h
  exact hne (by linear_combination hc - h)

/-- The quotients `ζ_c = (θ' + c) / (θ + c)` are pairwise distinct. -/
theorem ratio_injective {θ θ' : Ω} (hne : θ ≠ θ') (hc : ∀ c : ℕ, θ + c ≠ 0) :
    Function.Injective fun c : ℕ ↦ (θ' + c) / (θ + c) := by
  intro c d hcd
  simp only at hcd
  rw [div_eq_div_iff (hc c) (hc d)] at hcd
  have : (θ' - θ) * ((d : Ω) - c) = 0 := by linear_combination hcd
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · exact (Nat.cast_injective (sub_eq_zero.1 h)).symm

/-- In a number field there are no `α ≠ α'` such that `(α' + c) / (α + c)` is a root of unity
for every `c : ℕ`: these would be infinitely many distinct roots of unity. -/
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

/-- In a field of characteristic `0` there are no `θ ≠ θ'` such that `(θ' + c) / (θ + c)` is a
root of unity for every `c : ℕ`: `θ` and `θ'` would lie in the number field `ℚ(ζ₀, ζ₁)`. -/
theorem false_of_charZero {θ θ' : Ω} (hne : θ ≠ θ')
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

/-- An element `θ` outside the image of `K` that is algebraic over `K` (of characteristic `0`)
has two distinct conjugates `θ₁ ≠ θ₂` in the algebraic closure of `K`: every polynomial over `K`
vanishing at `θ` vanishes at `θ₁` and at `θ₂`. -/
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

end Kaplansky

open Kaplansky

/-- **Theorem K** (Kaplansky; notes Lemma 8.1 (`lem:kaplansky`)), algebra form (work package
K3a of the Kronecker programme, issue #35). Let `E` be a field extension of a field `K` of
characteristic `0`. If every non-zero element of `E` has a non-zero power in the image of `K`,
then `algebraMap K E` is surjective. See I. Kaplansky, *A theorem on division rings*,
Canad. J. Math. 3 (1951). -/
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

/-- **Theorem K** (Kaplansky; notes Lemma 8.1 (`lem:kaplansky`); work package K3a of the
Kronecker programme, issue #35). Let `E` be a field of characteristic `0` and `F` a subfield.
If every non-zero `x : E` has a power `x ^ n ∈ F` with `n ≠ 0`, then `F = E`. See
I. Kaplansky, *A theorem on division rings*, Canad. J. Math. 3 (1951). -/
theorem subfield_eq_top_of_forall_pow_mem {E : Type*} [Field E] [CharZero E] (F : Subfield E)
    (h : ∀ x : E, x ≠ 0 → ∃ n : ℕ, n ≠ 0 ∧ x ^ n ∈ F) : F = ⊤ := by
  have hs := surjective_algebraMap_of_pow_mem (K := F) (E := E) fun x hx ↦ by
    obtain ⟨n, hn, hxn⟩ := h x hx
    exact ⟨n, hn, ⟨x ^ n, hxn⟩, rfl⟩
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨a, rfl⟩ := hs x
  exact a.property

/-- **Theorem K**, contrapositive form (notes Lemma 8.1 (`lem:kaplansky`); work package K3a of
the Kronecker programme, issue #35): if the subfield `F` of the field `E` of characteristic `0`
is proper, some non-zero `x : E` has no non-zero power in `F`. -/
theorem exists_forall_pow_notMem_of_ne_top {E : Type*} [Field E] [CharZero E] {F : Subfield E}
    (hF : F ≠ ⊤) : ∃ x : E, x ≠ 0 ∧ ∀ n : ℕ, n ≠ 0 → x ^ n ∉ F := by
  by_contra! h
  exact hF (subfield_eq_top_of_forall_pow_mem F h)

end MilnorAlgDep
