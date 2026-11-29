module

public import MilnorAlgDep.Kronecker.Integral.Main
public import MilnorAlgDep.Milnor.Integral.Sharp
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Vanishing of twists

Blueprint Theorem 11.9 complements the sharp integral form of Theorem D. Under the
transcendence-degree and nondivisibility hypotheses of Theorem 11.7,
`MilnorK.integralTheoremD_sharp` writes a graded ring isomorphism `φ : K^M_*(K) ≃ K^M_*(L)` in
degree one as `φ {x} = {ζ(x) τ₀(x) ^ ε}` with a field isomorphism `τ₀`, a sign `ε` and a *twist*
`ζ` with values in the roots of unity. Lean constructs a nontrivial twist under the hypotheses
of Proposition 11.8 (`MilnorK.exists_twisted_ringEquiv`). The written example `ℚ_p` for odd `p`
in `notes/integral.md` §3.3 satisfies these hypotheses and those of sharp Theorem 11.7, so the
root-of-unity factor is necessary in general.

The twist vanishes if `K` has two discrete valuations with different valuation rings at which
no root of unity `η ≠ 1` is a principal unit. See `notes/integral.md`, Section 5.

A homomorphism `ψ : Kˣ →* Lˣ` is *Steinberg-compatible* (`MilnorK.IsSteinberg`) if
`{ψ x, ψ y} = 0` whenever `x + y = 1`: these are the degree-one parts of graded ring homomorphisms
`K^M_*(K) → K^M_*(L)`. Twists of `K^M_*(K)` are the Steinberg-compatible `ψ : Kˣ →* Kˣ` with
`ψ x / x` of finite order for all `x`.

## Main statements

* (V1) `MilnorK.map_eq_self_of_mem_principalUnits`: **local vanishing**. If `v` is a discrete
  valuation of `K` (surjective onto `ℤᵐ⁰`) and no root of unity `η ≠ 1` is a principal unit of `v`,
  then every twist `ψ` fixes the principal units `1 + 𝔪_v`. The tame symbol at `v`
  (`MilnorK.tameSymbol`) of `{ψ x, ψ (1 - x)} = 0`, `v x = exp (-1)`, gives `ψ (1 - x) = 1 - x`;
  and these elements generate `1 + 𝔪_v`.
* (V2) `MilnorK.eq_id_of_valuationSubring_ne`: **two valuations kill all twists**. If `K` has two
  such valuations with different valuation rings, every twist is the identity: `Kˣ` is the
  product of the two groups of principal units (`MilnorK.exists_mem_principalUnits_div_mem`, a
  weak approximation statement proved directly from an element `a` with `v₁ a < 1 < v₂ a`,
  `MilnorK.exists_valuation_lt_one_lt`). The variant `MilnorK.eq_id_of_valuation_lt_one_lt` takes
  such an element `a` as hypothesis.
* (V3) `MilnorK.exists_eq_mapEquiv_of_valuationSubring_ne`,
  `MilnorK.existsUnique_eq_mapEquiv_of_valuationSubring_ne`: **graded isomorphisms without twist**.
  If `K`, `L` contain two elements algebraically independent over the prime field and `K` has two
  valuations as in (V2), every graded ring isomorphism `K^M_*(K) ≃+* K^M_*(L)` is `τ_*` or
  `(-1)^deg ∘ τ_*` for a unique field isomorphism `τ`. The non-divisibility hypothesis (ND) of
  `MilnorK.integralTheoremD_sharp` follows from a discrete valuation of `K`
  (`MilnorK.exists_forall_not_isOfFinOrder_div_pow`), transported to `L` by the degree-one part
  (`MilnorK.exists_forall_not_isOfFinOrder_div_pow_of_mulEquiv`). The abstract form
  `MilnorK.exists_eq_mapEquiv_of_forall_eq_id` keeps the transcendence-degree hypotheses and
  assumes (ND) on `L` and the vanishing of twists on `K`.
* `MilnorK.eq_one_of_isOfFinOrder_of_valuation_sub_one_lt_one`: no root of unity `η ≠ 1` is a
  principal unit of a valuation with `v n = 1` for all integers `n ≠ 0` in `K` (in characteristic
  `p` this holds for every valuation).
* `MilnorK.mapEquiv_ne_trans_negDeg_of_transcendental`,
  `MilnorK.eq_of_eq_mapEquiv_or_of_transcendental`: uniqueness of `τ` in any characteristic, given
  an element transcendental over the prime field.
-/

@[expose] public section

namespace MilnorAlgDep

open WithZero

namespace MilnorK

/-! ### Steinberg-compatible homomorphisms -/

section Steinberg

variable {K L : Type*} [Field K] [Field L]

/-- A homomorphism `ψ : Kˣ →* Lˣ` is *Steinberg-compatible* if `{ψ x, ψ y} = 0` in `K^M_2(L)`
whenever `x + y = 1`; equivalently (`MilnorK.lift`), `ψ` is the degree-one part of a graded ring
homomorphism `K^M_*(K) → K^M_*(L)` (`MilnorK.isSteinberg_degOne`). -/
def IsSteinberg (ψ : Kˣ →* Lˣ) : Prop :=
  ∀ x y : Kˣ, (x : K) + y = 1 → ι L (.ofMul (ψ x)) * ι L (.ofMul (ψ y)) = 0

/-- The degree-one part of a graded ring homomorphism is Steinberg-compatible. -/
theorem isSteinberg_degOne {φ : MilnorK K →+* MilnorK L} (hφ : IsGraded φ) :
    IsSteinberg (MonoidHom.toAdditive.symm (degOne φ)) := by
  intro x y hxy
  have h (z : Kˣ) : φ (ι K (.ofMul z)) = ι L (.ofMul (MonoidHom.toAdditive.symm (degOne φ) z)) :=
    hφ.apply_ι (.ofMul z)
  rw [← h, ← h, ← map_mul, ι_mul_ι_eq_zero K hxy, map_zero]

end Steinberg

/-! ### Principal units -/

section PrincipalUnits

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀)

/-- The principal units `1 + 𝔪_v` of a valuation `v`, as a subgroup of `Kˣ`. -/
def principalUnits : Subgroup Kˣ :=
  v.valuationSubring.principalUnitGroup

variable {v} in
/-- A unit `u` is a principal unit of `v` if and only if `v (u - 1) < 1`. -/
theorem mem_principalUnits {u : Kˣ} : u ∈ principalUnits v ↔ v ((u : K) - 1) < 1 := by
  rw [principalUnits, ValuationSubring.mem_principalUnitGroup_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one.symm

-- TODO(move): to Mathlib, `Mathlib/RingTheory/Valuation/Basic.lean`.
/-- An element of finite order has valuation `1`. -/
theorem valuation_eq_one_of_isOfFinOrder {η : Kˣ} (hη : IsOfFinOrder η) : v (η : K) = 1 := by
  obtain ⟨n, hn, hηn⟩ := isOfFinOrder_iff_pow_eq_one.1 hη
  have h : v (η : K) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hηn, Units.val_one, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le hn.ne').1 h

/-- **Roots of unity are not principal units** when `v n = 1` for every integer `n` that is
non-zero in `K` (for instance for a valuation trivial on a subfield): if `η ≠ 1` has order `n` and
`v (η - 1) < 1`, then `0 = ∑_{i < n} η ^ i ≡ n` modulo `𝔪_v`, while `n ≠ 0` in `K` (the order of a
root of unity is prime to the characteristic). -/
theorem eq_one_of_isOfFinOrder_of_valuation_sub_one_lt_one
    (hv : ∀ n : ℕ, (n : K) ≠ 0 → v (n : K) = 1) {η : Kˣ} (hη : IsOfFinOrder η)
    (h : v ((η : K) - 1) < 1) : η = 1 := by
  by_contra hne
  set n := orderOf (η : K)
  have hn : n = orderOf η := orderOf_units
  have hpos : 0 < n := hn ▸ hη.orderOf_pos
  have hprim : IsPrimitiveRoot (η : K) n := IsPrimitiveRoot.orderOf _
  have h1 : 1 < n := by
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · exact h1
    · have : orderOf η = 1 := by omega
      exact absurd (orderOf_eq_one_iff.1 this) hne
  have : NeZero n := ⟨hpos.ne'⟩
  have hn0 : (n : K) ≠ 0 := hprim.neZero'.out
  have hdiff : ∑ i ∈ Finset.range n, ((η : K) ^ i - 1) = -(n : K) := by
    rw [Finset.sum_sub_distrib, hprim.geom_sum_eq_zero h1]
    simp
  have hterm : ∀ i ∈ Finset.range n, v ((η : K) ^ i - 1) < 1 := by
    intro i _
    have := (principalUnits v).pow_mem (mem_principalUnits.2 h) i
    rwa [mem_principalUnits, Units.val_pow_eq_pow_val] at this
  have hlt := Valuation.map_sum_lt v one_ne_zero hterm
  rw [hdiff, Valuation.map_neg, hv n hn0] at hlt
  exact lt_irrefl _ hlt

end PrincipalUnits

/-! ### Local vanishing -/

section Local

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)

-- TODO(move): to Mathlib, `Mathlib/Algebra/Order/GroupWithZero/Canonical.lean` (namespace
-- `WithZero`, next to `WithZero.exp_lt_one_iff`).
/-- A value `< 1` of `ℤᵐ⁰` is at most `exp (-1)`. -/
theorem le_exp_neg_one_of_lt_one {a : ℤᵐ⁰} (ha : a < 1) : a ≤ exp (-1) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact zero_le
  rw [← exp_log ha0] at ha ⊢
  rw [exp_lt_one_iff] at ha
  rw [exp_le_exp]
  omega

variable {v} {ψ : Kˣ →* Kˣ} (hμ : ∀ η : Kˣ, IsOfFinOrder η → v ((η : K) - 1) < 1 → η = 1)
  (hψ : ∀ x, IsOfFinOrder (ψ x / x)) (hst : IsSteinberg ψ)
include hμ hψ hst

/-- The key step of local vanishing: `ψ (1 + z) = 1 + z` if `v z = exp (-1)`. Apply the tame symbol
at `v` to `{ψ x, ψ (1 - x)} = 0`, `x = -z`. -/
theorem map_eq_self_of_valuation_eq {z : K} (hz : v z = exp (-1)) {w : Kˣ}
    (hw : (w : K) = 1 + z) : ψ w = w := by
  have hz0 : -z ≠ 0 := by
    intro h
    rw [neg_eq_zero] at h
    rw [h, map_zero] at hz
    exact exp_ne_zero hz.symm
  set x : Kˣ := Units.mk0 (-z) hz0
  have hxw : (x : K) + w = 1 := by rw [Units.val_mk0, hw]; ring
  have h0 : symbol K (ψ x) (ψ w) = 0 := hst x w hxw
  have htu := v_tameUnit_sub_one_lt_one_of_symbol_eq_zero v h0
  -- the valuations of `ψ x` and `ψ w`
  have hvx : v (x : K) = exp (-1) := by rw [Units.val_mk0, Valuation.map_neg, hz]
  have hvw : v (w : K) = 1 := by
    rw [hw]
    exact Valuation.map_one_add_of_lt _ (by rw [hz]; exact exp_lt_one_iff.2 (by omega))
  have hψx : ψ x = (ψ x / x) * x := (div_mul_cancel _ _).symm
  have hψw : ψ w = (ψ w / w) * w := (div_mul_cancel _ _).symm
  have hordx : v.ord ((ψ x : Kˣ) : K) = 1 := by
    rw [hψx, Units.val_mul, Valuation.ord_mul, Valuation.ord_def, Valuation.ord_def,
      valuation_eq_one_of_isOfFinOrder v (hψ x), hvx]
    · simp
    · rw [valuation_eq_one_of_isOfFinOrder v (hψ x)]; exact one_ne_zero
    · rw [hvx]; exact exp_ne_zero
  have hordw : v.ord ((ψ w : Kˣ) : K) = 0 := by
    rw [hψw, Units.val_mul, Valuation.ord_mul, Valuation.ord_def, Valuation.ord_def,
      valuation_eq_one_of_isOfFinOrder v (hψ w), hvw]
    · simp
    · rw [valuation_eq_one_of_isOfFinOrder v (hψ w)]; exact one_ne_zero
    · rw [hvw]; exact one_ne_zero
  have htu' : v.tameUnit (ψ x) (ψ w) = (ψ w)⁻¹ := by
    rw [Valuation.tameUnit_def, hordx, hordw]
    simp
  rw [htu', ← mem_principalUnits] at htu
  have hwU : w ∈ principalUnits v := by
    rw [mem_principalUnits, hw, add_sub_cancel_left, hz]
    exact exp_lt_one_iff.2 (by omega)
  have hζ : (ψ w / w)⁻¹ ∈ principalUnits v := by
    rw [inv_div]
    exact (principalUnits v).mul_mem hwU htu
  have h1 := hμ _ (hψ w).inv ((mem_principalUnits).1 hζ)
  rw [inv_eq_one, div_eq_one] at h1
  exact h1

/-- **Local vanishing of twists** (Blueprint Theorem 11.9; `notes/integral.md`, Theorem V1). Let
`v` be a discrete valuation of `K` (surjective onto `ℤᵐ⁰`) such that no root of unity `η ≠ 1` of
`K` is a principal unit of `v`, and let `ψ : Kˣ →* Kˣ` be Steinberg-compatible with
`ψ x / x` of finite order for every `x`. Then `ψ u = u` for every principal unit `u` of `v`. -/
theorem map_eq_self_of_mem_principalUnits (hv : Function.Surjective v) {u : Kˣ}
    (hu : u ∈ principalUnits v) : ψ u = u := by
  rw [mem_principalUnits] at hu
  obtain ⟨π, hπ⟩ := hv (exp (-1))
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  set y : K := (u : K) - 1 with hy
  rcases eq_or_ne y 0 with hy0 | hy0
  · have : u = 1 := Units.ext (by rw [Units.val_one]; linear_combination hy0)
    rw [this, map_one]
  rcases eq_or_lt_of_le (le_exp_neg_one_of_lt_one hu) with hvy | hvy
  · exact map_eq_self_of_valuation_eq hμ hψ hst hvy (by rw [hy]; ring)
  -- `u = (1 + π) (1 + (y - π) / (1 + π))`
  have hvπ1 : v (1 + π) = 1 :=
    Valuation.map_one_add_of_lt _ (by rw [hπ]; exact exp_lt_one_iff.2 (by omega))
  have h1π : (1 + π) ≠ 0 := by
    intro h
    rw [h, map_zero] at hvπ1
    exact zero_ne_one hvπ1
  set w₁ : Kˣ := Units.mk0 (1 + π) h1π
  have hz : v ((y - π) / (1 + π)) = exp (-1) := by
    rw [map_div₀, hvπ1, div_one, Valuation.map_sub_eq_of_lt_right _ (by rwa [hπ]), hπ]
  have hw₂ : ((u / w₁ : Kˣ) : K) = 1 + (y - π) / (1 + π) := by
    rw [Units.val_div_eq_div_val, Units.val_mk0, hy]
    field_simp
    ring
  have e₁ := map_eq_self_of_valuation_eq hμ hψ hst hπ (w := w₁) (Units.val_mk0 h1π)
  have e₂ := map_eq_self_of_valuation_eq hμ hψ hst hz hw₂
  calc ψ u = ψ (w₁ * (u / w₁)) := by rw [mul_div_cancel]
    _ = w₁ * (u / w₁) := by rw [map_mul, e₁, e₂]
    _ = u := mul_div_cancel _ _

end Local

/-! ### Two valuations -/

section Two

variable {K : Type*} [Field K]

-- TODO(move): to Mathlib, `Mathlib/RingTheory/Valuation/Discrete/Basic.lean` (namespace
-- `Valuation`; it only uses that the values lie in `ℤᵐ⁰`).
/-- If `v b < 1`, then `v (b ^ n * c) < 1` for all large `n`. -/
theorem exists_forall_valuation_pow_mul_lt_one (v : Valuation K ℤᵐ⁰) {b : K} (hb : v b < 1)
    (c : K) : ∃ N : ℕ, ∀ n, N ≤ n → v (b ^ n * c) < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, fun n _ ↦ by simp⟩
  rcases eq_or_ne b 0 with rfl | hb0
  · exact ⟨1, fun n hn ↦ by simp [zero_pow (by omega : n ≠ 0)]⟩
  have hb' : v b ≠ 0 := (Valuation.ne_zero_iff v).2 hb0
  have hc' : v c ≠ 0 := (Valuation.ne_zero_iff v).2 hc
  have hlog : log (v b) < 0 := by
    rw [← exp_log hb', exp_lt_one_iff] at hb
    exact hb
  refine ⟨(log (v c)).toNat + 1, fun n hn ↦ ?_⟩
  rw [map_mul, map_pow, ← exp_log hb', ← exp_log hc', ← exp_nsmul, ← exp_add, exp_lt_one_iff,
    nsmul_eq_mul]
  have hn' : ((log (v c)).toNat : ℤ) + 1 ≤ n := by exact_mod_cast hn
  have := Int.self_le_toNat (log (v c))
  nlinarith

variable {v₁ v₂ : Valuation K ℤᵐ⁰}

-- TODO(move): to Mathlib, `Mathlib/RingTheory/Valuation/ValuationSubring.lean` (next to
-- `ValuationSubring.principalUnitGroup`).
/-- **Weak approximation for two valuations**, in the form needed here: if `v₁ a < 1 < v₂ a`, then
every `x ∈ Kˣ` is a product `y · (x / y)` of a principal unit `y` of `v₁` and a principal unit
`x / y` of `v₂`. Take `y = (1 + a ^ n x) / (1 + a ^ n)` for `n` large. -/
theorem exists_mem_principalUnits_div_mem {a : K} (ha₁ : v₁ a < 1) (ha₂ : 1 < v₂ a) (x : Kˣ) :
    ∃ y : Kˣ, y ∈ principalUnits v₁ ∧ x / y ∈ principalUnits v₂ := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha₂
    exact not_lt_of_ge zero_le ha₂
  have ha₂' : v₂ a⁻¹ < 1 := (Valuation.one_lt_val_iff v₂ ha0).1 ha₂
  obtain ⟨N₁, hN₁⟩ := exists_forall_valuation_pow_mul_lt_one v₁ ha₁ ((x : K) - 1)
  obtain ⟨N₂, hN₂⟩ := exists_forall_valuation_pow_mul_lt_one v₂ ha₂' ((1 - (x : K)) / x)
  set n := N₁ + N₂ + 1
  have h₁ := hN₁ n (by omega)
  have h₂ := hN₂ n (by omega)
  have hv₁ : v₁ (1 + a ^ n) = 1 :=
    Valuation.map_one_add_of_lt _ (by rw [map_pow]; exact pow_lt_one₀ zero_le ha₁ (by omega))
  have hv₂ : v₂ (1 + a⁻¹ ^ n) = 1 :=
    Valuation.map_one_add_of_lt _ (by rw [map_pow]; exact pow_lt_one₀ zero_le ha₂' (by omega))
  have hd₁ : 1 + a ^ n ≠ 0 := fun h ↦ by rw [h, map_zero] at hv₁; exact zero_ne_one hv₁
  have hd₂ : 1 + a⁻¹ ^ n ≠ 0 := fun h ↦ by rw [h, map_zero] at hv₂; exact zero_ne_one hv₂
  have hx0 : (x : K) ≠ 0 := x.ne_zero
  -- `y - 1 = a ^ n (x - 1) / (1 + a ^ n)`
  set y : K := (1 + a ^ n * x) / (1 + a ^ n)
  have hy1 : y - 1 = a ^ n * ((x : K) - 1) / (1 + a ^ n) := by
    simp only [y]
    field_simp
    ring
  have hvy : v₁ (y - 1) < 1 := by rwa [hy1, map_div₀, hv₁, div_one]
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_sub, Valuation.map_neg, map_one] at hvy
    exact lt_irrefl _ hvy
  refine ⟨Units.mk0 y hy0, mem_principalUnits.2 (by rwa [Units.val_mk0]), ?_⟩
  -- `y / x - 1 = a⁻¹ ^ n ((1 - x) / x) / (1 + a⁻¹ ^ n)`
  have hyx : (Units.mk0 y hy0 / x : Kˣ) ∈ principalUnits v₂ := by
    rw [mem_principalUnits, Units.val_div_eq_div_val, Units.val_mk0]
    have e : y / x - 1 = a⁻¹ ^ n * ((1 - (x : K)) / x) / (1 + a⁻¹ ^ n) :=
      calc y / x - 1 = (1 - (x : K)) / x / (1 + a ^ n) := by
            simp only [y]
            field_simp
            ring
        _ = a⁻¹ ^ n * ((1 - (x : K)) / x) / (a⁻¹ ^ n * (1 + a ^ n)) :=
            (mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero ha0))).symm
        _ = _ := by rw [mul_add, mul_one, ← mul_pow, inv_mul_cancel₀ ha0, one_pow, add_comm]
    rwa [e, map_div₀, hv₂, div_one]
  have := (principalUnits v₂).inv_mem hyx
  rwa [inv_div] at this

variable {ψ : Kˣ →* Kˣ}

/-- **Two valuations kill all twists** (variant of Blueprint Theorem 11.9;
`notes/integral.md`, Theorem V2),
with the two valuations given by an element `a` such that `v₁ a < 1 < v₂ a`: if `v₁`, `v₂` are
discrete valuations (surjective onto `ℤᵐ⁰`) for which no root of unity `η ≠ 1` is a principal
unit, then every Steinberg-compatible `ψ : Kˣ →* Kˣ` with `ψ x / x` of finite order for all `x` is
the identity. -/
theorem eq_id_of_valuation_lt_one_lt (hv₁ : Function.Surjective v₁)
    (hv₂ : Function.Surjective v₂)
    (hμ₁ : ∀ η : Kˣ, IsOfFinOrder η → v₁ ((η : K) - 1) < 1 → η = 1)
    (hμ₂ : ∀ η : Kˣ, IsOfFinOrder η → v₂ ((η : K) - 1) < 1 → η = 1)
    {a : K} (ha₁ : v₁ a < 1) (ha₂ : 1 < v₂ a)
    (hψ : ∀ x, IsOfFinOrder (ψ x / x)) (hst : IsSteinberg ψ) : ψ = MonoidHom.id Kˣ := by
  ext1 x
  obtain ⟨y, hy₁, hy₂⟩ := exists_mem_principalUnits_div_mem ha₁ ha₂ x
  rw [MonoidHom.id_apply, ← mul_div_cancel y x, map_mul,
    map_eq_self_of_mem_principalUnits hμ₁ hψ hst hv₁ hy₁,
    map_eq_self_of_mem_principalUnits hμ₂ hψ hst hv₂ hy₂]

-- TODO(move): to Mathlib, `Mathlib/RingTheory/Valuation/Discrete/Basic.lean` (namespace
-- `Valuation`).
/-- If `v₁` is `ℤᵐ⁰`-valued, `v₂` is non-trivial and the valuation ring of `v₁` is contained in that
of `v₂`, then the two valuation rings are equal (a discrete valuation ring has no proper overring
other than its fraction field). -/
theorem valuationSubring_eq_of_le (hv₂ : Function.Surjective v₂)
    (hle : v₁.valuationSubring ≤ v₂.valuationSubring) :
    v₁.valuationSubring = v₂.valuationSubring := by
  by_contra hne
  obtain ⟨b, hb₂, hb₁⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hle hne)
  rw [Valuation.mem_valuationSubring_iff] at hb₂ hb₁
  rw [not_le] at hb₁
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hb₁
    exact not_lt_of_ge zero_le hb₁
  have hb₁' : v₁ b⁻¹ < 1 := (Valuation.one_lt_val_iff v₁ hb0).1 hb₁
  -- every element of `K` lies in the valuation ring of `v₂`
  have htop : ∀ x : K, v₂ x ≤ 1 := by
    intro x
    obtain ⟨N, hN⟩ := exists_forall_valuation_pow_mul_lt_one v₁ hb₁' x
    have h1 : b⁻¹ ^ N * x ∈ v₂.valuationSubring :=
      hle ((Valuation.mem_valuationSubring_iff _ _).2 (hN N le_rfl).le)
    rw [Valuation.mem_valuationSubring_iff] at h1
    have e : x = b ^ N * (b⁻¹ ^ N * x) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb0, one_pow, one_mul]
    rw [e, map_mul, map_pow]
    exact mul_le_one' (pow_le_one' hb₂ N) h1
  obtain ⟨π, hπ⟩ := hv₂ (exp 1)
  have := htop π
  rw [hπ, ← exp_zero, exp_le_exp] at this
  exact absurd this (by omega)

-- TODO(move): to Mathlib, `Mathlib/RingTheory/Valuation/Discrete/Basic.lean` (namespace
-- `Valuation`).
/-- Two discrete valuations with different valuation rings: some `a` has `v₁ a < 1 < v₂ a`. -/
theorem exists_valuation_lt_one_lt (hv₁ : Function.Surjective v₁)
    (hv₂ : Function.Surjective v₂) (hne : v₁.valuationSubring ≠ v₂.valuationSubring) :
    ∃ a : K, v₁ a < 1 ∧ 1 < v₂ a := by
  have h₁₂ : ¬ v₁.valuationSubring ≤ v₂.valuationSubring :=
    fun h ↦ hne (valuationSubring_eq_of_le hv₂ h)
  have h₂₁ : ¬ v₂.valuationSubring ≤ v₁.valuationSubring :=
    fun h ↦ hne (valuationSubring_eq_of_le hv₁ h).symm
  obtain ⟨b, hb₁, hb₂⟩ := IsConcreteLE.not_le_iff_exists.1 h₁₂
  obtain ⟨c, hc₂, hc₁⟩ := IsConcreteLE.not_le_iff_exists.1 h₂₁
  rw [Valuation.mem_valuationSubring_iff] at hb₁ hb₂ hc₁ hc₂
  rw [not_le] at hb₂ hc₁
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc₁
    exact not_lt_of_ge zero_le hc₁
  refine ⟨b / c, ?_, ?_⟩
  · rw [map_div₀, div_lt_one₀ (zero_lt_one.trans hc₁)]
    exact hb₁.trans_lt hc₁
  · rw [map_div₀, one_lt_div₀ ((Valuation.pos_iff v₂).2 hc0)]
    exact hc₂.trans_lt hb₂

/-- **Two valuations kill all twists** (Blueprint Theorem 11.9; `notes/integral.md`,
Theorem V2). Let `v₁`, `v₂` be discrete valuations of `K` (surjective onto `ℤᵐ⁰`) with
different valuation rings, such that no root of unity `η ≠ 1` of `K` is a principal unit of `v₁`
or of `v₂`. Then every Steinberg-compatible homomorphism `ψ : Kˣ →* Kˣ` such that `ψ x / x` has
finite order for every `x` is the identity. -/
theorem eq_id_of_valuationSubring_ne (hv₁ : Function.Surjective v₁)
    (hv₂ : Function.Surjective v₂) (hne : v₁.valuationSubring ≠ v₂.valuationSubring)
    (hμ₁ : ∀ η : Kˣ, IsOfFinOrder η → v₁ ((η : K) - 1) < 1 → η = 1)
    (hμ₂ : ∀ η : Kˣ, IsOfFinOrder η → v₂ ((η : K) - 1) < 1 → η = 1)
    (hψ : ∀ x, IsOfFinOrder (ψ x / x)) (hst : IsSteinberg ψ) : ψ = MonoidHom.id Kˣ := by
  obtain ⟨a, ha₁, ha₂⟩ := exists_valuation_lt_one_lt hv₁ hv₂ hne
  exact eq_id_of_valuation_lt_one_lt hv₁ hv₂ hμ₁ hμ₂ ha₁ ha₂ hψ hst

end Two

/-! ### Graded isomorphisms without twist -/

section NoTwist

variable {K L : Type*} [Field K] [Field L]

/-- A discrete valuation gives the non-divisibility hypothesis (ND) of `integralTheoremD_sharp`:
for `ℓ ≥ 2`, a uniformizer is not of the form `η z ^ ℓ` with `η` of finite order. -/
theorem exists_forall_not_isOfFinOrder_div_pow {v : Valuation K ℤᵐ⁰}
    (hv : Function.Surjective v) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ y : Kˣ, ∀ z : Kˣ, ¬IsOfFinOrder (y / z ^ ℓ) := by
  obtain ⟨π, hπ⟩ := hv (exp (-1))
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  refine ⟨Units.mk0 π hπ0, fun z hz ↦ ?_⟩
  have hz0 : v (z : K) ≠ 0 := (Valuation.ne_zero_iff v).2 z.ne_zero
  have h1 := valuation_eq_one_of_isOfFinOrder v hz
  rw [Units.val_div_eq_div_val, Units.val_mk0, Units.val_pow_eq_pow_val, map_div₀, map_pow, hπ,
    div_eq_one_iff_eq (pow_ne_zero _ hz0), ← exp_log hz0, ← exp_nsmul, exp_inj,
    nsmul_eq_mul] at h1
  rcases le_or_gt 0 (log (v (z : K))) with h | h <;> nlinarith

/-- (ND) is transported by group isomorphisms `Kˣ ≃* Lˣ`, for instance the degree-one part of a
graded ring isomorphism `K^M_*(K) ≃+* K^M_*(L)` (`notes/integral.md`, §2). -/
theorem exists_forall_not_isOfFinOrder_div_pow_of_mulEquiv (e : Kˣ ≃* Lˣ) {ℓ : ℕ}
    (h : ∃ y : Kˣ, ∀ z : Kˣ, ¬IsOfFinOrder (y / z ^ ℓ)) :
    ∃ y : Lˣ, ∀ z : Lˣ, ¬IsOfFinOrder (y / z ^ ℓ) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨e y, fun z hz ↦ hy (e.symm z) ?_⟩
  have := e.symm.toMonoidHom.isOfFinOrder hz
  simpa using this

/-- A graded ring isomorphism with degree-one part `x ↦ τ(x) ^ ε` is `τ_*` or `(-1)^deg ∘ τ_*`. -/
theorem eq_mapEquiv_or_of_forall_apply_ι {φ : MilnorK K ≃+* MilnorK L} {τ : K ≃+* L} {ε : ℤˣ}
    (h : ∀ x : Kˣ, φ (ι K (.ofMul x)) =
      ι L (.ofMul (Units.map ((τ : K →+* L) : K →* L) x ^ (ε : ℤ)))) :
    φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · left
    have h' : (φ : MilnorK K →+* MilnorK L) = (mapEquiv τ : MilnorK K →+* MilnorK L) :=
      ringHom_ext fun x ↦ by
        rw [RingEquiv.coe_toRingHom, RingEquiv.coe_toRingHom, h, mapEquiv_ι, Units.val_one,
          zpow_one]
        rfl
    exact RingEquiv.ext (RingHom.congr_fun h')
  · right
    have h' : (φ : MilnorK K →+* MilnorK L) =
        ((mapEquiv τ).trans (negDeg L) : MilnorK K →+* MilnorK L) :=
      ringHom_ext fun x ↦ by
        rw [RingEquiv.coe_toRingHom, RingEquiv.coe_toRingHom, h, RingEquiv.trans_apply,
          mapEquiv_ι, negDeg_ι, Units.val_neg, Units.val_one, zpow_neg, zpow_one, ofMul_inv,
          map_neg]
        rfl
    exact RingEquiv.ext (RingHom.congr_fun h')

/-- **Graded isomorphisms without twist, abstract form** (used in Blueprint Theorem 11.9;
`notes/integral.md`,
Theorem V3). Let `K`, `L` contain two elements algebraically independent
over the prime field, let `L` satisfy (ND), and assume that `K` has no twist: every
Steinberg-compatible `ψ : Kˣ →* Kˣ` with `ψ x / x` of finite order for all `x` is the identity.
Then every graded ring isomorphism `φ : K^M_*(K) ≃+* K^M_*(L)` is `τ_*` or `(-1)^deg ∘ τ_*` for a
field isomorphism `τ : K ≃+* L`. -/
theorem exists_eq_mapEquiv_of_forall_eq_id
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x)
    (hND : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : L) ≠ 0 → ∃ y : Lˣ, ∀ z : Lˣ, ¬IsOfFinOrder (y / z ^ ℓ))
    (hid : ∀ ψ : Kˣ →* Kˣ, (∀ x, IsOfFinOrder (ψ x / x)) → IsSteinberg ψ → ψ = MonoidHom.id Kˣ)
    (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded (φ : MilnorK K →+* MilnorK L)) :
    ∃ τ : K ≃+* L, φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L) := by
  obtain ⟨τ₀, ε, ζ, hζ, hφζ⟩ := integralTheoremD_sharp hK hL φ hφ hND
  -- the twist transported to `K`: `θ = τ₀⁻¹ ∘ ζ`, and `ψ x = θ(x) ^ ε x`
  set θ : Kˣ →* Kˣ := (Units.map (τ₀.symm : L →* K)).comp ζ
  have hθ (x : Kˣ) : IsOfFinOrder (θ x) := (Units.map (τ₀.symm : L →* K)).isOfFinOrder (hζ x)
  set ψ : Kˣ →* Kˣ := θ ^ (ε : ℤ) * MonoidHom.id Kˣ
  have hψ (x : Kˣ) : ψ x = θ x ^ (ε : ℤ) * x := rfl
  have hfin (x : Kˣ) : IsOfFinOrder (ψ x / x) := by
    rw [hψ, mul_div_cancel_right]
    exact (hθ x).zpow
  have hmap (x : Kˣ) : Units.map (τ₀.symm : L →* K)
      (ζ x * Units.map ((τ₀ : K →+* L) : K →* L) x ^ (ε : ℤ)) = θ x * x ^ (ε : ℤ) := by
    rw [map_mul, map_zpow]
    congr 2
    ext
    simp
  have hψε (x : Kˣ) : ψ x = (θ x * x ^ (ε : ℤ)) ^ (ε : ℤ) := by
    rw [hψ, mul_zpow, ← zpow_mul x, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  -- `ψ` is Steinberg-compatible: apply `(τ₀⁻¹)_*` to `φ {x, y} = 0`
  have hst : IsSteinberg ψ := by
    intro x y hxy
    have h0 := congrArg (mapEquiv τ₀.symm) (congrArg φ (ι_mul_ι_eq_zero K hxy))
    rw [map_mul, map_mul, hφζ, hφζ, mapEquiv_ι, mapEquiv_ι, hmap, hmap, map_zero, map_zero] at h0
    rw [hψε, hψε, ofMul_zpow, ofMul_zpow, map_zsmul, map_zsmul, smul_mul_assoc, mul_smul_comm,
      h0, smul_zero, smul_zero]
  -- so `ψ = id`, i.e. `ζ = 1`
  have hψid := hid ψ hfin hst
  have hζ1 (x : Kˣ) : ζ x = 1 := by
    have h1 : θ x ^ (ε : ℤ) * x = x := by rw [← hψ, hψid, MonoidHom.id_apply]
    rw [mul_eq_right] at h1
    have h2 : θ x = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rwa [Units.val_one, zpow_one] at h1
      · rwa [Units.val_neg, Units.val_one, zpow_neg, zpow_one, inv_eq_one] at h1
    exact Units.map_injective (f := (τ₀.symm : L →* K)) τ₀.symm.injective
      (h2.trans (map_one _).symm)
  refine ⟨τ₀, eq_mapEquiv_or_of_forall_apply_ι (ε := ε) fun x ↦ ?_⟩
  rw [hφζ, hζ1, one_mul]

/-- In any characteristic, if `K` has an element transcendental over the prime field, `τ_*` is
never `(-1)^deg ∘ τ'_*`: otherwise `τ x = (τ' x)⁻¹` for all `x ≠ 0`, and `x = t`, `x = 1 + t`
give `s ^ 2 + s + 1 = 0` for `s = τ' t`. -/
theorem mapEquiv_ne_trans_negDeg_of_transcendental {t : K}
    (ht : Transcendental (⊥ : Subfield K) t) (τ τ' : K ≃+* L) :
    mapEquiv τ ≠ (mapEquiv τ').trans (negDeg L) := by
  intro h
  have key (x : K) (hx : x ≠ 0) : τ x * τ' x = 1 := by
    have h1 := RingEquiv.congr_fun h (ι K (.ofMul (Units.mk0 x hx)))
    rw [mapEquiv_ι, trans_negDeg_mapEquiv_ι, ι_inj, Additive.ofMul.injective.eq_iff] at h1
    have h2 := congrArg Units.val h1
    simp only [Units.coe_map, Units.val_mk0, MonoidHom.coe_ofClass, Units.val_inv_eq_inv_val] at h2
    rw [h2, inv_mul_cancel₀ ((map_ne_zero τ').2 hx)]
  have ht0 : t ≠ 0 := ht.ne_zero
  have ht1 : 1 + t ≠ 0 := by
    intro h1
    apply ht
    have : t = algebraMap (⊥ : Subfield K) K (-1) := by
      rw [map_neg, map_one]
      linear_combination h1
    rw [this]
    exact isAlgebraic_algebraMap _
  have e₁ := key t ht0
  have e₂ := key (1 + t) ht1
  rw [map_add, map_add, map_one, map_one] at e₂
  have hs : τ' t ^ 2 + τ' t + 1 = 0 := by
    linear_combination τ' t * e₂ - (τ' t + 1) * e₁
  apply ht
  rw [← isAlgebraic_bot_map_iff (τ' : K →+* L)]
  refine ⟨Polynomial.X ^ 2 + (Polynomial.X + Polynomial.C 1), ?_, ?_⟩
  · refine Polynomial.Monic.ne_zero ((Polynomial.monic_X_pow 2).add_of_left ?_)
    rw [Polynomial.degree_X_add_C, Polynomial.degree_X_pow]
    exact_mod_cast one_lt_two
  · simp only [map_add, map_pow, Polynomial.aeval_X, map_one, RingHom.coe_coe]
    linear_combination hs

/-- If `K` has an element transcendental over the prime field, a ring isomorphism
`K^M_*(K) ≃+* K^M_*(L)` is of the form `τ_*` or `(-1)^deg ∘ τ_*` for at most one field isomorphism
`τ` (in any characteristic; compare `MilnorK.eq_of_eq_mapEquiv_or` in characteristic `0`). -/
theorem eq_of_eq_mapEquiv_or_of_transcendental {t : K} (ht : Transcendental (⊥ : Subfield K) t)
    {φ : MilnorK K ≃+* MilnorK L} {τ τ' : K ≃+* L}
    (h : φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L))
    (h' : φ = mapEquiv τ' ∨ φ = (mapEquiv τ').trans (negDeg L)) : τ = τ' := by
  rcases h with rfl | rfl <;> rcases h' with h' | h'
  · exact mapEquiv_injective h'
  · exact absurd h' (mapEquiv_ne_trans_negDeg_of_transcendental ht τ τ')
  · exact absurd h'.symm (mapEquiv_ne_trans_negDeg_of_transcendental ht τ' τ)
  · exact trans_negDeg_mapEquiv_injective h'

/-- **The integral Milnor ring without twist** (Blueprint Theorem 11.9, a complement to the sharp
integral form of Theorem D, `MilnorK.integralTheoremD_sharp`;
`notes/integral.md`, Theorem V3). Let `K`, `L` be fields each containing
two elements algebraically independent over the prime field, and let `v₁`, `v₂` be discrete
valuations of `K` (surjective onto `ℤᵐ⁰`) with different valuation rings, such that no root of
unity `η ≠ 1` of `K` is a principal unit of `v₁` or of `v₂`. Then every graded ring isomorphism
`φ : K^M_*(K) ≃+* K^M_*(L)` is `τ_*` or `(-1)^deg ∘ τ_*` (`MilnorK.negDeg`) for a field isomorphism
`τ : K ≃+* L`, which is unique (`MilnorK.existsUnique_eq_mapEquiv_of_valuationSubring_ne`). No
hypothesis on `L` beyond the two independent elements is needed: the non-divisibility hypothesis
of `MilnorK.integralTheoremD_sharp` follows from `v₁`. -/
theorem exists_eq_mapEquiv_of_valuationSubring_ne
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x)
    {v₁ v₂ : Valuation K ℤᵐ⁰} (hv₁ : Function.Surjective v₁) (hv₂ : Function.Surjective v₂)
    (hne : v₁.valuationSubring ≠ v₂.valuationSubring)
    (hμ₁ : ∀ η : Kˣ, IsOfFinOrder η → v₁ ((η : K) - 1) < 1 → η = 1)
    (hμ₂ : ∀ η : Kˣ, IsOfFinOrder η → v₂ ((η : K) - 1) < 1 → η = 1)
    (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded (φ : MilnorK K →+* MilnorK L)) :
    ∃ τ : K ≃+* L, φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L) :=
  exists_eq_mapEquiv_of_forall_eq_id hK hL
    (fun _ hℓ _ ↦ exists_forall_not_isOfFinOrder_div_pow_of_mulEquiv (degOneEquiv φ hφ)
      (exists_forall_not_isOfFinOrder_div_pow hv₁ hℓ.two_le))
    (fun _ hψ hst ↦ eq_id_of_valuationSubring_ne hv₁ hv₂ hne hμ₁ hμ₂ hψ hst) φ hφ

/-- **The integral Milnor ring without twist, uniqueness** (Blueprint Theorem 11.9;
`notes/integral.md`, Theorem V3): the field isomorphism `τ` of
`MilnorK.exists_eq_mapEquiv_of_valuationSubring_ne` is unique, and only one of the two cases
occurs (`MilnorK.mapEquiv_ne_trans_negDeg_of_transcendental`). -/
theorem existsUnique_eq_mapEquiv_of_valuationSubring_ne
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x)
    {v₁ v₂ : Valuation K ℤᵐ⁰} (hv₁ : Function.Surjective v₁) (hv₂ : Function.Surjective v₂)
    (hne : v₁.valuationSubring ≠ v₂.valuationSubring)
    (hμ₁ : ∀ η : Kˣ, IsOfFinOrder η → v₁ ((η : K) - 1) < 1 → η = 1)
    (hμ₂ : ∀ η : Kˣ, IsOfFinOrder η → v₂ ((η : K) - 1) < 1 → η = 1)
    (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded (φ : MilnorK K →+* MilnorK L)) :
    ∃! τ : K ≃+* L, φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L) := by
  obtain ⟨x, hx⟩ := hK
  obtain ⟨τ, hτ⟩ :=
    exists_eq_mapEquiv_of_valuationSubring_ne ⟨x, hx⟩ hL hv₁ hv₂ hne hμ₁ hμ₂ φ hφ
  exact ⟨τ, hτ, fun τ' hτ' ↦ eq_of_eq_mapEquiv_or_of_transcendental (hx.transcendental 0) hτ' hτ⟩

end NoTwist

end MilnorK

end MilnorAlgDep
