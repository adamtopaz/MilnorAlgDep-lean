module

public import MilnorAlgDep.Milnor.Integral.DegOne
public import MilnorAlgDep.Milnor.ValuationExt

/-!
# Twisted automorphisms of the integral Milnor ring

A complement to the integral corollaries of Blueprint Theorem D, stated in Blueprint
Proposition 11.8; see `notes/integral.md`, Question Z3 and its answer, Section 3.3.

Under the transcendence-degree and nondivisibility hypotheses of Theorem 11.7, the degree-one
part of a graded isomorphism `φ : K^M_*(K) ≅ K^M_*(L)` has the form `x ↦ ζ(x) τ₀(x)^ε` with
`τ₀ : K ≅ L`, `ε = ±1` and `ζ` taking values in the roots of unity.

Lean constructs a nontrivial twist under the hypotheses of Proposition 11.8
(`MilnorK.exists_twisted_ringEquiv`). Suppose `2 ≠ 0` in `K` and `K` contains an element
transcendental over its prime field. If `A` is a valuation ring of `K` whose principal units
are squares in `K` and `χ : Kˣ → {±1}` is a nontrivial group homomorphism trivial on `Aˣ`,
then `x ↦ χ(x) x` extends to a graded ring automorphism of `K^M_*(K)` that cannot be expressed
as `ε^deg ∘ τ_*` for any automorphism `τ` of `K` and any `ε = ±1`. Rationally the automorphism
is the identity. The written example `ℚ_p` for odd `p` in `notes/integral.md` §3.3 satisfies
these hypotheses and those of sharp Theorem 11.7, so the root-of-unity factor is necessary in
general.

The positive part of the answer to Z3 (the twist vanishes when `K` has enough discrete
valuations) is formalized in `MilnorAlgDep.Milnor.Integral.NoTwist`, with the integral tame
symbol: every twist is trivial when `K` has two discrete valuations with different valuation
rings at which no root of unity `η ≠ 1` is a principal unit (equivalently, whose residue maps are
injective on the roots of unity, `MilnorK.eq_id_of_valuationSubring_ne`). Vanishing holds for
function fields of one variable in any characteristic (`MilnorK.eq_id_functionField`). The
reconstruction theorem without twist for two discrete valuations additionally assumes two
algebraically independent elements over the prime field in each field
(`MilnorK.exists_eq_mapEquiv_of_valuationSubring_ne`). For function fields in characteristic
zero, reconstruction allows arbitrary constant fields
(`MilnorK.exists_eq_mapEquiv_functionField_of_charZero`). In positive characteristic the
reconstruction theorem applies when neither constant field is algebraic over its prime field
(`MilnorK.exists_eq_mapEquiv_functionField_of_not_isAlgebraic`). Reconstruction also holds
for fields finitely generated over `ℚ` and not algebraic over it
(`MilnorK.exists_eq_mapEquiv_of_essFiniteType`). See `notes/integral.md`, Section 5.

## Main statements

* `MilnorK.ι_mul_ι_neg`: `{a, -a} = 0`; `MilnorK.ι_mul_ι_comm`: `{a, b} = -{b, a}`.
* `MilnorK.isGraded_of_apply_ι`: a ring homomorphism sending degree one into degree one is
  graded.
* `MilnorK.exists_twisted_ringEquiv`: the twisted automorphism.
-/

@[expose] public section

namespace MilnorAlgDep

namespace MilnorK

variable {K L : Type*} [Field K] [Field L]

/-! ### Elementary identities in `K^M_2` -/

/-- `{a, -a} = 0`. -/
theorem ι_mul_ι_neg (a : Kˣ) : ι K (.ofMul a) * ι K (.ofMul (-a)) = 0 := by
  by_cases ha : a = 1
  · rw [ha, ofMul_one, map_zero, zero_mul]
  have ha' : (a : K) ≠ 1 := fun h ↦ ha (Units.ext h)
  have h1 : (1 : K) - a ≠ 0 := sub_ne_zero.2 ha'.symm
  have h2 : (1 : K) - (a⁻¹ : Kˣ) ≠ 0 := by
    rw [sub_ne_zero, Units.val_inv_eq_inv_val, ne_comm, Ne, inv_eq_one]
    exact ha'
  -- `-a = (1 - a) / (1 - a⁻¹)`
  have hneg : -a = Units.mk0 _ h1 / Units.mk0 _ h2 := by
    ext
    rw [Units.val_neg, Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0, eq_div_iff h2,
      Units.val_inv_eq_inv_val, mul_sub, mul_one, neg_mul, mul_inv_cancel₀ a.ne_zero]
    ring
  have hs₁ : ι K (.ofMul a) * ι K (.ofMul (Units.mk0 _ h1)) = 0 :=
    ι_mul_ι_eq_zero K (by rw [Units.val_mk0]; ring)
  have hs₂ : ι K (.ofMul a⁻¹) * ι K (.ofMul (Units.mk0 _ h2)) = 0 :=
    ι_mul_ι_eq_zero K (by rw [Units.val_mk0]; ring)
  rw [ofMul_inv, map_neg, neg_mul, neg_eq_zero] at hs₂
  rw [hneg, ofMul_div, map_sub, mul_sub, hs₁, hs₂, sub_zero]

/-- Anticommutativity in degree one: `{a, b} = -{b, a}`. -/
theorem ι_mul_ι_comm (a b : Kˣ) :
    ι K (.ofMul a) * ι K (.ofMul b) = -(ι K (.ofMul b) * ι K (.ofMul a)) := by
  have h := ι_mul_ι_neg (a * b)
  have e₁ : ι K (.ofMul a) * ι K (.ofMul (-(a * b))) = ι K (.ofMul a) * ι K (.ofMul b) := by
    rw [← neg_mul, ofMul_mul, map_add, mul_add, ι_mul_ι_neg, zero_add]
  have e₂ : ι K (.ofMul b) * ι K (.ofMul (-(a * b))) = ι K (.ofMul b) * ι K (.ofMul a) := by
    rw [← mul_neg, ofMul_mul, map_add, mul_add, ι_mul_ι_neg, add_zero]
  rw [ofMul_mul, map_add, add_mul, e₁, e₂] at h
  exact eq_neg_of_add_eq_zero_left h

/-- `{c, y²} = 0` if `c² = 1`. -/
theorem ι_mul_ι_sq_of_sq_eq_one {c : Kˣ} (hc : c ^ 2 = 1) (y : Kˣ) :
    ι K (.ofMul c) * ι K (.ofMul (y ^ 2)) = 0 := by
  rw [ofMul_pow, map_nsmul, mul_smul_comm, ← smul_mul_assoc, ← map_nsmul, ← ofMul_pow, hc,
    ofMul_one, map_zero, zero_mul]

/-- `{y², c} = 0` if `c² = 1`. -/
theorem ι_sq_mul_ι_of_sq_eq_one {c : Kˣ} (hc : c ^ 2 = 1) (y : Kˣ) :
    ι K (.ofMul (y ^ 2)) * ι K (.ofMul c) = 0 := by
  rw [ofMul_pow, map_nsmul, smul_mul_assoc, ← mul_smul_comm, ← map_nsmul, ← ofMul_pow, hc,
    ofMul_one, map_zero, mul_zero]

/-- A ring homomorphism `K^M_*(K) → K^M_*(L)` mapping degree one into degree one is graded. -/
theorem isGraded_of_apply_ι {φ : MilnorK K →+* MilnorK L} (h : ∀ a, φ (ι K a) ∈ grade L 1) :
    IsGraded φ := by
  intro n x hx
  have hle : (LinearMap.range (ι K).toIntLinearMap).map φ.toIntAlgHom.toLinearMap ≤
      LinearMap.range (ι L).toIntLinearMap := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [← grade_one]
    exact h a
  have hx' : φ x ∈ ((LinearMap.range (ι K).toIntLinearMap) ^ n).map
      φ.toIntAlgHom.toLinearMap := Submodule.mem_map_of_mem hx
  rw [Submodule.map_pow] at hx'
  exact pow_le_pow_left' hle n hx'

/-! ### The twist -/

section Twist

variable (A : ValuationSubring K) (χ : Kˣ →* ℤˣ)

/-- The character `χ : K^× → {±1}`, with values in `K^×`. -/
noncomputable def twistSign : Kˣ →* Kˣ :=
  (Units.map (Int.castRingHom K : ℤ →* K)).comp χ

/-- The twisted homomorphism `x ↦ χ(x) x`. -/
noncomputable def twist : Kˣ →* Kˣ :=
  twistSign χ * MonoidHom.id Kˣ

variable {χ}

theorem twist_apply (x : Kˣ) : twist χ x = twistSign χ x * x :=
  rfl

theorem twistSign_sq (x : Kˣ) : twistSign χ x ^ 2 = 1 := by
  rw [twistSign, MonoidHom.comp_apply, ← map_pow, Int.units_sq, map_one]

theorem twistSign_eq_one_or (x : Kˣ) : twistSign χ x = 1 ∨ twistSign χ x = -1 := by
  rcases Int.units_eq_one_or (χ x) with h | h
  · left
    rw [twistSign, MonoidHom.comp_apply, h, map_one]
  · right
    ext
    rw [twistSign, MonoidHom.comp_apply, h]
    simp

variable {A}

theorem twistSign_eq_one_of_mem (hχ : ∀ u ∈ A.unitGroup, χ u = 1) {u : Kˣ}
    (hu : u ∈ A.unitGroup) : twistSign χ u = 1 := by
  rw [twistSign, MonoidHom.comp_apply, hχ u hu, map_one]

theorem neg_one_mem_unitGroup : (-1 : Kˣ) ∈ A.unitGroup := by
  rw [ValuationSubring.mem_unitGroup_iff, Units.val_neg, Units.val_one, Valuation.map_neg,
    map_one]

theorem twistSign_mem_unitGroup (x : Kˣ) : twistSign χ x ∈ A.unitGroup := by
  rcases twistSign_eq_one_or (χ := χ) x with h | h <;> rw [h]
  · exact one_mem _
  · exact neg_one_mem_unitGroup

theorem ι_twist (x : Kˣ) :
    ι K (.ofMul (twist χ x)) = ι K (.ofMul (twistSign χ x)) + ι K (.ofMul x) := by
  rw [twist_apply, ofMul_mul, map_add]

/-- An element `1 - x` with `v(x) > 0` is a unit square. -/
theorem exists_sq_of_valuation_lt_one
    (hsq : ∀ x : K, A.valuation x < 1 → ∃ y : K, y ^ 2 = 1 - x) {x : K}
    (hx : A.valuation x < 1) :
    ∃ y : Kˣ, ((y ^ 2 : Kˣ) : K) = 1 - x ∧ y ^ 2 ∈ A.unitGroup := by
  obtain ⟨y, hy⟩ := hsq x hx
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hy
    exact ValuationExt.one_sub_ne_zero_of_valuation_lt_one hx hy.symm
  refine ⟨Units.mk0 y hy0, by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hy], ?_⟩
  rw [ValuationSubring.mem_unitGroup_iff, Units.val_pow_eq_pow_val, Units.val_mk0, hy]
  exact ValuationExt.valuation_one_sub_eq_one hx

/-- The twist respects the Steinberg relations: `{χ(a) a, χ(b) b} = 0` if `a + b = 1`. -/
theorem ι_twist_mul_ι_twist (hsq : ∀ x : K, A.valuation x < 1 → ∃ y : K, y ^ 2 = 1 - x)
    (hχ : ∀ u ∈ A.unitGroup, χ u = 1) {a b : Kˣ} (hab : (a : K) + b = 1) :
    ι K (.ofMul (twist χ a)) * ι K (.ofMul (twist χ b)) = 0 := by
  have hab' : (b : K) = 1 - a := by linear_combination hab
  have hba' : (a : K) = 1 - b := by linear_combination hab
  have hst := ι_mul_ι_eq_zero K hab
  rw [ι_twist, ι_twist]
  rcases lt_trichotomy (A.valuation a) 1 with ha | ha | ha
  · -- `v(a) > 0`: `b = 1 - a` is a unit square
    obtain ⟨y, hy, hyu⟩ := exists_sq_of_valuation_lt_one hsq ha
    have hb : b = y ^ 2 := Units.ext (by rw [hy, hab'])
    rw [hb, twistSign_eq_one_of_mem hχ hyu, ofMul_one, map_zero, zero_add, add_mul,
      ι_mul_ι_sq_of_sq_eq_one (twistSign_sq a), zero_add, ← hb, hst]
  · -- `v(a) = 0`
    have hau : a ∈ A.unitGroup := (ValuationSubring.mem_unitGroup_iff A a).2 ha
    rw [twistSign_eq_one_of_mem hχ hau, ofMul_one, map_zero, zero_add]
    rcases lt_trichotomy (A.valuation b) 1 with hb | hb | hb
    · obtain ⟨y, hy, -⟩ := exists_sq_of_valuation_lt_one hsq hb
      have ha2 : a = y ^ 2 := Units.ext (by rw [hy, hba'])
      rw [mul_add, hst, add_zero, ha2, ι_sq_mul_ι_of_sq_eq_one (twistSign_sq b)]
    · have hbu : b ∈ A.unitGroup := (ValuationSubring.mem_unitGroup_iff A b).2 hb
      rw [twistSign_eq_one_of_mem hχ hbu, ofMul_one, map_zero, zero_add, hst]
    · exfalso
      have hle := A.valuation.map_sub 1 (a : K)
      rw [← hab', map_one, ha, max_self] at hle
      exact hle.not_gt hb
  · -- `v(a) < 0`: `b = -a c` with `c = 1 - a⁻¹` a unit square, so `χ(b) = χ(a)`
    have ha' : A.valuation ((a⁻¹ : Kˣ) : K) < 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_lt_one_of_one_lt₀ ha
    obtain ⟨y, hy, hyu⟩ := exists_sq_of_valuation_lt_one hsq ha'
    have hb : b = -1 * a * y ^ 2 := by
      ext
      rw [Units.val_mul, Units.val_mul, hy, Units.val_inv_eq_inv_val, Units.val_neg,
        Units.val_one, hab']
      field_simp
      ring
    have hσb : twistSign χ b = twistSign χ a := by
      rw [hb, map_mul, map_mul, twistSign_eq_one_of_mem hχ neg_one_mem_unitGroup,
        twistSign_eq_one_of_mem hχ hyu, one_mul, mul_one]
    set s := twistSign χ a
    have e₁ : ι K (.ofMul b) =
        ι K (.ofMul (-1 : Kˣ)) + ι K (.ofMul a) + ι K (.ofMul (y ^ 2)) := by
      rw [hb, ofMul_mul, ofMul_mul, map_add, map_add]
    have e₂ : ι K (.ofMul (-s)) = ι K (.ofMul (-1 : Kˣ)) + ι K (.ofMul s) := by
      rw [show -s = -1 * s by rw [neg_one_mul], ofMul_mul, map_add]
    have key : (ι K (.ofMul s) + ι K (.ofMul a)) * (ι K (.ofMul s) + ι K (.ofMul b)) =
        ι K (.ofMul s) * ι K (.ofMul (-s)) + ι K (.ofMul s) * ι K (.ofMul (y ^ 2)) := by
      rw [add_mul, mul_add, mul_add, hst, ι_mul_ι_comm a s, e₁, e₂]
      simp only [mul_add]
      abel
    rw [hσb, key, ι_mul_ι_neg, ι_mul_ι_sq_of_sq_eq_one (twistSign_sq a), add_zero]

theorem twist_twist (hχ : ∀ u ∈ A.unitGroup, χ u = 1) (x : Kˣ) : twist χ (twist χ x) = x := by
  rw [twist_apply, twist_apply, map_mul, twistSign_eq_one_of_mem hχ (twistSign_mem_unitGroup x),
    one_mul, ← mul_assoc, ← sq, twistSign_sq, one_mul]

variable (hsq : ∀ x : K, A.valuation x < 1 → ∃ y : K, y ^ 2 = 1 - x)
  (hχ : ∀ u ∈ A.unitGroup, χ u = 1)

/-- The ring endomorphism of `K^M_*(K)` induced by the twist `x ↦ χ(x) x`. -/
noncomputable def twistHom : MilnorK K →+* MilnorK K :=
  lift ((ι K).comp (MonoidHom.toAdditive (twist χ))) fun _ _ hab ↦ ι_twist_mul_ι_twist hsq hχ hab

theorem twistHom_ι (x : Kˣ) : twistHom hsq hχ (ι K (.ofMul x)) = ι K (.ofMul (twist χ x)) :=
  lift_ι _ _ _

theorem twistHom_comp_twistHom : (twistHom hsq hχ).comp (twistHom hsq hχ) = RingHom.id _ :=
  ringHom_ext fun x ↦ by
    rw [RingHom.comp_apply, twistHom_ι, twistHom_ι, twist_twist hχ, RingHom.id_apply]

end Twist

/-- **Twisted automorphisms of the integral Milnor ring** (Blueprint Proposition 11.8;
`notes/integral.md`, answer to Question Z3, Section 3.3). Let `K` be a field with `2 ≠ 0` containing
an element transcendental over the prime field, and `A` a valuation ring of `K` such that every
element `1 - x` with `v(x) > 0` is a square (for instance a Henselian valuation of residue
characteristic `≠ 2`). Let `χ : K^× → {±1}` be a character, trivial on the units of `A` but not
trivial (for instance `(-1)^v` for a discrete valuation `v`). Then `x ↦ χ(x) x` extends to a graded
ring automorphism `φ` of `K^M_*(K)`. No field automorphism `τ` of `K` and sign `ε = ±1` give
`φ {x} = {τ(x) ^ ε}` for all `x`. The written example `ℚ_p` for odd `p` in `notes/integral.md`
§3.3 satisfies these hypotheses and those of sharp Theorem 11.7, so the root-of-unity factor
is necessary in general. -/
theorem exists_twisted_ringEquiv (A : ValuationSubring K) (h2 : (2 : K) ≠ 0)
    (hsq : ∀ x : K, A.valuation x < 1 → ∃ y : K, y ^ 2 = 1 - x)
    (χ : Kˣ →* ℤˣ) (hχ : ∀ u ∈ A.unitGroup, χ u = 1) (hχ' : ∃ x, χ x = -1)
    (ht : ∃ x : K, Transcendental (⊥ : Subfield K) x) :
    ∃ φ : MilnorK K ≃+* MilnorK K, IsGraded (φ : MilnorK K →+* MilnorK K) ∧
      (∀ x : Kˣ, φ (ι K (.ofMul x)) =
        ι K (.ofMul (Units.map (Int.castRingHom K : ℤ →* K) (χ x) * x))) ∧
      ¬ ∃ (τ : K ≃+* K) (ε : ℤˣ), ∀ x : Kˣ,
        φ (ι K (.ofMul x)) = ι K (.ofMul (Units.map ((τ : K →+* K) : K →* K) x ^ (ε : ℤ))) := by
  set f := twistHom hsq hχ
  refine ⟨RingEquiv.ofRingHom f f (twistHom_comp_twistHom hsq hχ) (twistHom_comp_twistHom hsq hχ),
    isGraded_of_apply_ι fun a ↦ ?_, fun x ↦ twistHom_ι hsq hχ x, ?_⟩
  · change f (ι K a) ∈ grade K 1
    rw [show f (ι K a) = ι K (MonoidHom.toAdditive (twist χ) a) from lift_ι _ _ a]
    exact ι_mem_grade_one _
  rintro ⟨τ, ε, hτ⟩
  have hψ (x : Kˣ) : ((twist χ x : Kˣ) : K) = ((Units.map ((τ : K →+* K) : K →* K) x ^ (ε : ℤ) :
      Kˣ) : K) :=
    congrArg Units.val (Additive.ofMul.injective
      (ι_injective K ((twistHom_ι hsq hχ x).symm.trans (hτ x))))
  have hσ (x : Kˣ) : ((twistSign χ x : Kˣ) : K) = ((χ x : ℤ) : K) := by
    simp [twistSign]
  have hσsq (x : Kˣ) : ((χ x : ℤ) : K) ^ 2 = 1 := by
    rw [← hσ, ← Units.val_pow_eq_pow_val, twistSign_sq, Units.val_one]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · -- `ε = 1`: `τ x₀ = -x₀` and `τ (1 + x₀) = ±(1 + x₀)`
    obtain ⟨x₀, hx₀⟩ := hχ'
    have hx₀1 : (x₀ : K) ≠ -1 := by
      intro h
      have h' : x₀ = -1 := Units.ext (by rw [h, Units.val_neg, Units.val_one])
      rw [h', hχ _ neg_one_mem_unitGroup] at hx₀
      exact absurd hx₀ (by decide)
    have h1 : 1 + (x₀ : K) ≠ 0 := fun h ↦ hx₀1 (by linear_combination h)
    have e₀ := hψ x₀
    have e₁ := hψ (Units.mk0 _ h1)
    simp only [twist_apply, Units.val_mul, hσ, hx₀, Units.val_one, zpow_one, Units.coe_map,
      MonoidHom.coe_ofClass, RingHom.coe_coe, Units.val_mk0, map_add, map_one] at e₀ e₁
    push_cast at e₀
    rw [← e₀] at e₁
    rcases Int.units_eq_one_or (χ (Units.mk0 _ h1)) with h | h <;> rw [h] at e₁ <;> push_cast at e₁
    · have h2x : (2 : K) * x₀ = 0 := by linear_combination e₁
      exact x₀.ne_zero ((mul_eq_zero.1 h2x).resolve_left h2)
    · exact h2 (by linear_combination -e₁)
  · -- `ε = -1`: `t` would be a root of `X² + (1 + s - s') X + s` with `s, s' = ±1`
    obtain ⟨t, ht⟩ := ht
    have ht0 : t ≠ 0 := ht.ne_zero
    have ht1 : 1 + t ≠ 0 := by
      intro h
      apply ht
      have : t = algebraMap (⊥ : Subfield K) K (-1) := by
        rw [map_neg, map_one]
        linear_combination h
      rw [this]
      exact isAlgebraic_algebraMap _
    have e₀ := hψ (Units.mk0 t ht0)
    have e₁ := hψ (Units.mk0 _ ht1)
    simp only [twist_apply, Units.val_mul, hσ, Units.val_neg, Units.val_one, Units.coe_map,
      MonoidHom.coe_ofClass, RingHom.coe_coe, Units.val_mk0, map_add, map_one, zpow_neg, zpow_one,
      Units.val_inv_eq_inv_val] at e₀ e₁
    set s := ((χ (Units.mk0 t ht0) : ℤ) : K)
    set s' := ((χ (Units.mk0 _ ht1) : ℤ) : K)
    have hs := hσsq (Units.mk0 t ht0)
    have hs' := hσsq (Units.mk0 _ ht1)
    have hτt : τ t ≠ 0 := (map_ne_zero τ).2 ht0
    have hτ1 : 1 + τ t ≠ 0 := by
      rw [← map_one τ, ← map_add]
      exact (map_ne_zero τ).2 ht1
    have E₁ : τ t * (s * t) = 1 := by rw [e₀, mul_inv_cancel₀ hτt]
    have E₂ : (1 + τ t) * (s' * (1 + t)) = 1 := by rw [e₁, mul_inv_cancel₀ hτ1]
    have hpoly : t ^ 2 + (1 + s - s') * t + s = 0 := by
      linear_combination (s * s' * s * t) * E₂ - (s * s' ^ 2 * (1 + t)) * E₁ -
        s * (s * t * (1 + t) + (1 + t)) * hs' - (t * (1 + t) - s' * t) * hs
    apply ht
    refine ⟨Polynomial.X ^ 2 + (Polynomial.C ((1 + (χ (Units.mk0 t ht0) : ℤ) -
      (χ (Units.mk0 _ ht1) : ℤ) : ℤ) : (⊥ : Subfield K)) * Polynomial.X +
      Polynomial.C (((χ (Units.mk0 t ht0) : ℤ) : ℤ) : (⊥ : Subfield K))), ?_, ?_⟩
    · refine Polynomial.Monic.ne_zero ((Polynomial.monic_X_pow 2).add_of_left ?_)
      refine lt_of_le_of_lt Polynomial.degree_linear_le ?_
      rw [Polynomial.degree_X_pow]
      exact_mod_cast one_lt_two
    · simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, map_intCast]
      push_cast
      linear_combination hpoly

end MilnorK

end MilnorAlgDep
