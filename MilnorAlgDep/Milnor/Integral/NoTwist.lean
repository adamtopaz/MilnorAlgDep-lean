module

public import MilnorAlgDep.Kronecker.Integral.Milnor
public import MilnorAlgDep.Milnor.Integral.Sharp

/-!
# Vanishing of twists

Draft.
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
theorem mem_principalUnits {u : Kˣ} : u ∈ principalUnits v ↔ v ((u : K) - 1) < 1 := by
  rw [principalUnits, ValuationSubring.mem_principalUnitGroup_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one.symm

/-- An element of finite order has valuation `1`. -/
theorem valuation_eq_one_of_isOfFinOrder {η : Kˣ} (hη : IsOfFinOrder η) : v (η : K) = 1 := by
  obtain ⟨n, hn, hηn⟩ := isOfFinOrder_iff_pow_eq_one.1 hη
  have h : v (η : K) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hηn, Units.val_one, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le hn.ne').1 h

end PrincipalUnits

/-! ### Local vanishing -/

section Local

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)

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

/-- **Local vanishing of twists** (not in the blueprint; `notes/integral.md`, "Vanishing of
twists"). Let `v` be a discrete valuation of `K` (surjective onto `ℤᵐ⁰`) such that no root of unity
`η ≠ 1` of `K` is a principal unit of `v`, and let `ψ : Kˣ →* Kˣ` be Steinberg-compatible with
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

/-- **Two valuations kill all twists** (not in the blueprint; `notes/integral.md`, "Vanishing of
twists"), with the two valuations given by an element `a` such that `v₁ a < 1 < v₂ a`: if `v₁`, `v₂`
are discrete valuations (surjective onto `ℤᵐ⁰`) for which no root of unity `η ≠ 1` is a principal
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

/-- **Two valuations kill all twists** (not in the blueprint; `notes/integral.md`, "Vanishing of
twists", Theorem V2). Let `v₁`, `v₂` be discrete valuations of `K` (surjective onto `ℤᵐ⁰`) with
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

end MilnorK

end MilnorAlgDep
