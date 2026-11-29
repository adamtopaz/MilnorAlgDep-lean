module

public import MilnorAlgDep.Kronecker.Integral.Basic

/-!
# Rational orders, rational unit parts and rational tame compatibility

The interface of the rational form of Blueprint Section 9 (Kronecker programme with rational
coefficients). With rational coefficients the degree-one part of an isomorphism of rational Milnor
rings `𝒦_*(K) → 𝒦_*(L)` is a `ℚ`-linear map `ψ : K^×_ℚ → L^×_ℚ` between the rational
multiplicative groups `VOf (⊥ : Subgroup Kˣ) = Kˣ ⊗ ℚ` (it is not induced by a map `Kˣ → Lˣ`).
This file defines the rational counterparts of the notions of `Kronecker/Integral/Defs.lean`.

For curve data `D` on `(L, l)` (`MilnorAlgDep.Kronecker.CurveData`) and a point `P`:

* `CurveData.ordQ D P : L^×_ℚ →ₗ[ℚ] ℚ`, the `ℚ`-linear extension of the order `ord_P`;
* `CurveData.unitQ D P : L^×_ℚ →ₗ[ℚ] VOf (1 + 𝔪_P)`, the projection to
  `ℚ ⊗ (Lˣ ⧸ (1 + 𝔪_P))`. As in `Kronecker/Integral/TamePair.lean`, this group contains the
  rational unit part (the residue field `κ(P)ˣ ⊗ ℚ`) and the order, and needs no uniformizer;
* `constSubmodule l ⊆ L^×_ℚ`, the image `C_L` of `lˣ ⊗ ℚ`: the classes `(1/n) [c]`, `c ∈ lˣ`;
* `IsRatTameCompatible D ψ`: for every point `P` and `z ≠ 0, 1`, the rational tame symbol of
  `{ψ [z], ψ [1 - z]}` at `P` vanishes: `m_P (ψ [1 - z]) • u_P (ψ [z]) =
  m_P (ψ [z]) • u_P (ψ [1 - z])` with `m_P = ordQ D P`, `u_P = unitQ D P` (rational form of
  Blueprint Definition 9.2; the sign `(-1)^(m n)` of the integral tame symbol is torsion);
* `CurveData.AllPlaces`: every valuation subring `O ≠ K` containing the constants is the ring of a
  point. This is (C2) of Blueprint Definition 9.1 without the hypothesis that the value group is
  cyclic. It is needed because with rational coefficients the order `m_P ∘ ψ` takes values in `ℚ`,
  and nothing forces its values to be discrete; for rational function fields it holds by
  Ostrowski's theorem.

## Main statements

* `CurveData.ordQ_cls`, `CurveData.unitQ_cls`: the values on classes `[a]`.
* `CurveData.ordQ_eq_zero_of_unitQ_eq_zero`: `u_P v = 0` implies `m_P v = 0`.
* `mem_constSubmodule_iff`, `cls_mem_constSubmodule_iff_pow`: membership in `C_L`; a class `[a]`
  lies in `C_L` if and only if some positive power of `a` lies in `l` (for the constants of curve
  data, which are algebraically closed, this means `a ∈ l`: `cls_mem_constSubmodule_iff` in
  `Kronecker/Rational/Constants.lean`).
* `CurveData.mem_constSubmodule_of_forall_ordQ_eq_zero`: rational form of (C1), "no zeros or
  poles implies constant".
* `CurveData.eq_zero_of_unitQ_eq_zero`: `u_P` is injective on `C_L` (the constants embed into the
  residue field).
* `CurveData.finsum_deg_mul_ordQ`: the rational product formula `∑_P deg P · m_P v = 0`.
-/

@[expose] public section

namespace MilnorAlgDep

namespace Kronecker

open WithZero Function VOf

variable {L : Type*} [Field L]

/-! ### The constants `C_L ⊆ L^×_ℚ` -/

section Const

variable (l : Subfield L)

/-- The rational constants `C_L ⊆ L^×_ℚ = VOf ⊥`: the image of `lˣ ⊗ ℚ`, i.e. the classes
`v` with `n • v = [c]` for some `n ≥ 1` and `c ∈ lˣ`. -/
def constSubmodule : Submodule ℚ (VOf (⊥ : Subgroup Lˣ)) where
  carrier := {v | ∃ n : ℕ, 0 < n ∧ ∃ c : Lˣ, (c : L) ∈ l ∧ n • v = cls ⊥ (.ofMul c)}
  zero_mem' := ⟨1, one_pos, 1, one_mem l, by rw [smul_zero, cls_one]⟩
  add_mem' := by
    rintro v w ⟨n, hn, c, hc, hv⟩ ⟨m, hm, d, hd, hw⟩
    refine ⟨n * m, Nat.mul_pos hn hm, c ^ m * d ^ n, ?_, ?_⟩
    · rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      exact mul_mem (pow_mem hc m) (pow_mem hd n)
    · rw [smul_add, cls_mul, cls_pow, cls_pow, ← hv, ← hw, mul_smul, mul_comm n m, mul_smul,
        smul_comm m n v, smul_comm m n w]
  smul_mem' := by
    rintro q v ⟨n, hn, c, hc, hv⟩
    refine ⟨q.den * n, Nat.mul_pos q.den_pos hn, c ^ q.num, ?_, nsmul_smul_eq_cls hv q⟩
    rw [Units.val_zpow_eq_zpow_val]
    exact l.zpow_mem hc q.num

variable {l}

theorem mem_constSubmodule_iff {v : VOf (⊥ : Subgroup Lˣ)} :
    v ∈ constSubmodule l ↔ ∃ n : ℕ, 0 < n ∧ ∃ c : Lˣ, (c : L) ∈ l ∧ n • v = cls ⊥ (.ofMul c) :=
  Iff.rfl

theorem cls_mem_constSubmodule {c : Lˣ} (hc : (c : L) ∈ l) :
    cls ⊥ (.ofMul c) ∈ constSubmodule l :=
  ⟨1, one_pos, c, hc, one_smul _ _⟩

/-- A class `[a]` is a rational constant if and only if some positive power of `a` is a
constant. -/
theorem cls_mem_constSubmodule_iff_pow {a : Lˣ} :
    cls ⊥ (.ofMul a) ∈ constSubmodule l ↔ ∃ n : ℕ, 0 < n ∧ (a : L) ^ n ∈ l := by
  constructor
  · rintro ⟨n, hn, c, hc, h⟩
    rw [← cls_pow, ← sub_eq_zero, ← cls_div, cls_eq_zero_iff] at h
    obtain ⟨m, hm, hmem⟩ := h
    rw [Subgroup.mem_bot, div_pow, div_eq_one] at hmem
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have := congrArg Units.val hmem
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at this
    rw [pow_mul, this]
    exact pow_mem hc m
  · rintro ⟨n, hn, ha⟩
    refine ⟨n, hn, a ^ n, by rwa [Units.val_pow_eq_pow_val], (cls_pow a n).symm⟩

end Const

/-! ### The class of an element -/

section RatCls

open Classical in
/-- The class `[x] ∈ L^×_ℚ` of an element `x : L`, with the junk value `[0] = 0`. -/
noncomputable def ratCls (x : L) : VOf (⊥ : Subgroup Lˣ) :=
  if hx : x = 0 then 0 else cls ⊥ (.ofMul (Units.mk0 x hx))

@[simp]
theorem ratCls_zero : ratCls (0 : L) = 0 := by
  simp [ratCls]

theorem ratCls_of_ne_zero {x : L} (hx : x ≠ 0) : ratCls x = cls ⊥ (.ofMul (Units.mk0 x hx)) := by
  simp [ratCls, hx]

@[simp]
theorem ratCls_units (u : Lˣ) : ratCls (u : L) = cls ⊥ (.ofMul u) := by
  rw [ratCls_of_ne_zero u.ne_zero, Units.mk0_val]

@[simp]
theorem ratCls_one : ratCls (1 : L) = 0 := by
  rw [← Units.val_one, ratCls_units, cls_one]

theorem ratCls_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ratCls (x * y) = ratCls x + ratCls y := by
  rw [ratCls_of_ne_zero hx, ratCls_of_ne_zero hy, ratCls_of_ne_zero (mul_ne_zero hx hy),
    ← cls_mul]
  congr 2
  ext
  simp

@[simp]
theorem ratCls_inv (x : L) : ratCls x⁻¹ = -ratCls x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [ratCls_of_ne_zero hx, ratCls_of_ne_zero (inv_ne_zero hx), ← cls_inv]
  congr 2
  ext
  simp

theorem ratCls_div {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ratCls (x / y) = ratCls x - ratCls y := by
  rw [div_eq_mul_inv, ratCls_mul hx (inv_ne_zero hy), ratCls_inv, sub_eq_add_neg]

@[simp]
theorem ratCls_pow (x : L) (n : ℕ) : ratCls (x ^ n) = n • ratCls x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [zero_pow hn]
  rw [ratCls_of_ne_zero hx, ratCls_of_ne_zero (pow_ne_zero n hx), ← cls_pow]
  congr 2
  ext
  simp

theorem ratCls_zpow {x : L} (hx : x ≠ 0) (n : ℤ) : ratCls (x ^ n) = n • ratCls x := by
  rw [ratCls_of_ne_zero hx, ratCls_of_ne_zero (zpow_ne_zero n hx), ← cls_zpow]
  congr 2
  ext
  simp

theorem ratCls_neg_one : ratCls (-1 : L) = 0 := by
  rw [← Units.val_one, ← Units.val_neg, ratCls_units]
  exact (cls_eq_zero_iff _).2 ⟨2, two_pos, by rw [neg_one_sq]; exact Subgroup.one_mem _⟩

@[simp]
theorem ratCls_neg (x : L) : ratCls (-x) = ratCls x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [neg_eq_neg_one_mul, ratCls_mul (neg_ne_zero.2 one_ne_zero) hx, ratCls_neg_one, zero_add]

theorem ratCls_sub_comm (x y : L) : ratCls (x - y) = ratCls (y - x) := by
  rw [← neg_sub, ratCls_neg]

/-- `[x] = 0` if and only if `x` is a root of unity (for `x ≠ 0`). -/
theorem ratCls_eq_zero_iff {x : L} (hx : x ≠ 0) :
    ratCls x = 0 ↔ ∃ n : ℕ, n ≠ 0 ∧ x ^ n = 1 := by
  rw [ratCls_of_ne_zero hx, cls_eq_zero_iff]
  simp only [Subgroup.mem_bot, Nat.pos_iff_ne_zero]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ Units.ext ?_⟩
  · simpa using congrArg Units.val h
  · simpa using h

/-- `[x] = [y]` if and only if `x / y` is a root of unity (for `x, y ≠ 0`). -/
theorem ratCls_eq_ratCls_iff {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ratCls x = ratCls y ↔ ∃ ζ : L, (∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1) ∧ x = ζ * y := by
  rw [← sub_eq_zero, ← ratCls_div hx hy, ratCls_eq_zero_iff (div_ne_zero hx hy)]
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨x / y, ⟨n, hn, h⟩, by field_simp⟩
  · rintro ⟨ζ, ⟨n, hn, hζ⟩, rfl⟩
    exact ⟨n, hn, by rwa [mul_div_cancel_right₀ _ hy]⟩

theorem ratCls_mem_constSubmodule {l : Subfield L} {c : L} (hc : c ∈ l) :
    ratCls c ∈ constSubmodule l := by
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [ratCls_zero]
    exact zero_mem _
  · rw [ratCls_of_ne_zero hc0]
    exact cls_mem_constSubmodule hc

end RatCls

/-! ### Rational orders and unit parts at a point -/

namespace CurveData

variable {l : Subfield L} {Y : Type*} (D : CurveData L l Y)

/-- The order at `P` as an additive homomorphism `Additive Lˣ →+ ℚ`. -/
def ordRat (P : Y) : Additive Lˣ →+ ℚ where
  toFun y := (D.ord P (y.toMul : L) : ℚ)
  map_zero' := by simp [ord_one]
  map_add' y z := by
    simp only [toMul_add, Units.val_mul]
    rw [ord_mul y.toMul.ne_zero z.toMul.ne_zero, Int.cast_add]

/-- The rational order `m_P = ordQ D P : L^×_ℚ →ₗ[ℚ] ℚ`, the `ℚ`-linear extension of `ord_P`
(`ordQ_cls`). -/
noncomputable def ordQ (P : Y) : VOf (⊥ : Subgroup Lˣ) →ₗ[ℚ] ℚ :=
  VOf.lift (D.ordRat P) fun a ha ↦ by
    rw [Subgroup.mem_bot.1 ha]
    exact map_zero _

/-- The rational unit part `u_P = unitQ D P : L^×_ℚ →ₗ[ℚ] VOf (1 + 𝔪_P)`, the projection to
`ℚ ⊗ (Lˣ ⧸ (1 + 𝔪_P))`. -/
noncomputable def unitQ (P : Y) : VOf (⊥ : Subgroup Lˣ) →ₗ[ℚ] VOf (D.oneUnits P) :=
  VOf.proj bot_le

variable {D}

@[simp]
theorem ordQ_cls (P : Y) (a : Lˣ) : D.ordQ P (cls ⊥ (.ofMul a)) = D.ord P (a : L) :=
  lift_cls _ _ a

@[simp]
theorem ordQ_ratCls (P : Y) (x : L) : D.ordQ P (ratCls x) = D.ord P x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ratCls_zero, map_zero, ord_zero, Int.cast_zero]
  · rw [ratCls_of_ne_zero hx, ordQ_cls, Units.val_mk0]

@[simp]
theorem unitQ_cls (P : Y) (a : Lˣ) :
    D.unitQ P (cls ⊥ (.ofMul a)) = cls (D.oneUnits P) (.ofMul a) :=
  proj_cls _ a

/-- The order at `P` factors through `VOf (1 + 𝔪_P)`. -/
noncomputable def ordOneUnits (P : Y) : VOf (D.oneUnits P) →ₗ[ℚ] ℚ :=
  VOf.lift (D.ordRat P) fun a ha ↦ by
    change (D.ord P (a : L) : ℚ) = 0
    rw [(ord_eq_zero_iff a.ne_zero).2 (v_eq_one_of_mem_oneUnits ha), Int.cast_zero]

theorem ordOneUnits_comp_unitQ (P : Y) : ordOneUnits P ∘ₗ D.unitQ P = D.ordQ P :=
  linearMap_ext fun a ↦ by
    rw [LinearMap.comp_apply, unitQ_cls, ordOneUnits, lift_cls, ordQ_cls]
    rfl

/-- `u_P v = 0` implies `m_P v = 0`. -/
theorem ordQ_eq_zero_of_unitQ_eq_zero {P : Y} {v : VOf (⊥ : Subgroup Lˣ)}
    (h : D.unitQ P v = 0) : D.ordQ P v = 0 := by
  rw [← ordOneUnits_comp_unitQ, LinearMap.comp_apply, h, map_zero]

/-- The rational order vanishes on the rational constants. -/
theorem ordQ_eq_zero_of_mem {P : Y} {v : VOf (⊥ : Subgroup Lˣ)} (hv : v ∈ constSubmodule l) :
    D.ordQ P v = 0 := by
  obtain ⟨n, hn, c, hc, h⟩ := hv
  have h' := congrArg (D.ordQ P) h
  rw [map_nsmul, ordQ_cls, ord_eq_zero_of_mem hc, Int.cast_zero, nsmul_eq_mul,
    mul_eq_zero] at h'
  exact h'.resolve_left (by exact_mod_cast hn.ne')

/-- Rational form of (C1) of Blueprint Definition 9.1: an element of `L^×_ℚ` without zeros or
poles is a rational constant. -/
theorem mem_constSubmodule_of_forall_ordQ_eq_zero {v : VOf (⊥ : Subgroup Lˣ)}
    (h : ∀ P, D.ordQ P v = 0) : v ∈ constSubmodule l := by
  obtain ⟨n, a, hn, hv⟩ := exists_nsmul_eq_cls v
  have ha : (a : L) ∈ l := by
    refine D.mem_of_forall_v_eq_one a.ne_zero fun P ↦ ?_
    rw [← ord_eq_zero_iff a.ne_zero]
    have := congrArg (D.ordQ P) hv
    rw [map_nsmul, h P, nsmul_zero, ordQ_cls, eq_comm, Int.cast_eq_zero] at this
    exact this
  exact ⟨n, hn, a, ha, hv⟩

/-- The rational unit part `u_P` is injective on the rational constants: a constant which is
`≡ 1` at `P` is `1`. -/
theorem eq_zero_of_unitQ_eq_zero {P : Y} {v : VOf (⊥ : Subgroup Lˣ)} (hv : v ∈ constSubmodule l)
    (h : D.unitQ P v = 0) : v = 0 := by
  obtain ⟨n, hn, c, hc, hcv⟩ := hv
  have h' := congrArg (D.unitQ P) hcv
  rw [map_nsmul, h, nsmul_zero, unitQ_cls, eq_comm, cls_eq_zero_iff] at h'
  obtain ⟨m, hm, hmem⟩ := h'
  have hc1 : c ^ m = 1 := by
    refine eq_one_of_mem_oneUnits hmem ?_
    rw [Units.val_pow_eq_pow_val]
    exact pow_mem hc m
  have hc0 : cls (⊥ : Subgroup Lˣ) (.ofMul c) = 0 :=
    (cls_eq_zero_iff c).2 ⟨m, hm, by rw [hc1]; exact Subgroup.one_mem _⟩
  rw [hc0] at hcv
  exact nsmul_left_cancel hn.ne' (hcv.trans (nsmul_zero n).symm)

/-- `u_P` is injective on the rational constants, in the form `u_P v = u_P w → v = w`. -/
theorem eq_of_unitQ_eq {P : Y} {v w : VOf (⊥ : Subgroup Lˣ)} (hv : v ∈ constSubmodule l)
    (hw : w ∈ constSubmodule l) (h : D.unitQ P v = D.unitQ P w) : v = w :=
  sub_eq_zero.1 (eq_zero_of_unitQ_eq_zero (sub_mem hv hw) (by rw [map_sub, h, sub_self]))

/-- The rational orders of `v` have finite support. -/
theorem finite_support_ordQ (v : VOf (⊥ : Subgroup Lˣ)) :
    (support fun P ↦ D.ordQ P v).Finite := by
  obtain ⟨n, a, hn, hv⟩ := exists_nsmul_eq_cls v
  refine (finite_support_ord (D := D) a.ne_zero).subset fun P hP h0 ↦ hP ?_
  change D.ord P (a : L) = 0 at h0
  have := congrArg (D.ordQ P) hv
  rw [map_nsmul, ordQ_cls, h0, Int.cast_zero, nsmul_eq_mul, mul_eq_zero] at this
  exact this.resolve_left (by exact_mod_cast hn.ne')

/-- The rational product formula: `∑_P deg P · m_P v = 0` for every `v ∈ L^×_ℚ` (from (C1)). -/
theorem finsum_deg_mul_ordQ (v : VOf (⊥ : Subgroup Lˣ)) :
    ∑ᶠ P, (D.deg P : ℚ) * D.ordQ P v = 0 := by
  obtain ⟨n, a, hn, hv⟩ := exists_nsmul_eq_cls v
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hP (P : Y) : D.ordQ P v = (n : ℚ)⁻¹ * D.ord P (a : L) := by
    have := congrArg (D.ordQ P) hv
    rw [map_nsmul, ordQ_cls, nsmul_eq_mul] at this
    rw [← this, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
  simp_rw [hP]
  have hfin : (support fun P ↦ ((D.deg P : ℤ) * D.ord P (a : L) : ℤ)).Finite :=
    (finite_support_ord (D := D) a.ne_zero).subset fun P hP h0 ↦ hP (by
      change D.ord P (a : L) = 0 at h0
      change (D.deg P : ℤ) * D.ord P (a : L) = 0
      rw [h0, mul_zero])
  have hcast := map_finsum (Int.castAddHom ℚ) hfin
  rw [finsum_deg_mul_ord a.ne_zero, map_zero] at hcast
  have : (fun P ↦ (D.deg P : ℚ) * ((n : ℚ)⁻¹ * D.ord P (a : L))) =
      fun P ↦ (n : ℚ)⁻¹ * Int.castAddHom ℚ ((D.deg P : ℤ) * D.ord P (a : L)) := by
    ext P
    simp only [Int.coe_castAddHom, Int.cast_mul, Int.cast_natCast]
    ring
  rw [this, ← mul_finsum, ← hcast, mul_zero]

/-- (C2) of Blueprint Definition 9.1 without the hypothesis that the value group is cyclic:
every valuation subring `O ≠ K` containing the constants is the valuation ring of a point. For
function fields of one variable this is the classical fact that their places over the constants
are discrete; for rational function fields it is Ostrowski's theorem
(`Kronecker.ratFuncCurveData_allPlaces`). -/
def AllPlaces : Prop :=
  ∀ O : ValuationSubring L, O ≠ ⊤ → (∀ c ∈ l, c ∈ O) → ∃ Q, (D.v Q).valuationSubring = O

end CurveData

/-! ### Rational tame compatibility -/

open CurveData

variable {K : Type*} [Field K] {l : Subfield L} {Y : Type*}

/-- **Rational tame compatibility** (rational form of Blueprint Definition 9.2). A `ℚ`-linear map
`ψ : K^×_ℚ → L^×_ℚ` is rationally tame-compatible with respect to curve data `D` on `L` if for
every point `P` and every `z ≠ 0, 1`, with `a = ψ [z]`, `b = ψ [1 - z]`:
`m_P b • u_P a = m_P a • u_P b` in `VOf (1 + 𝔪_P)`, i.e. the rational tame symbol of `{a, b}` at
`P` vanishes. The degree-one part of a graded homomorphism of rational Milnor rings
`𝒦_*(K) → 𝒦_*(L)` is rationally tame-compatible (`MilnorKQ.isRatTameCompatible_degOne`). -/
def IsRatTameCompatible (D : CurveData L l Y)
    (ψ : VOf (⊥ : Subgroup Kˣ) →ₗ[ℚ] VOf (⊥ : Subgroup Lˣ)) : Prop :=
  ∀ (P : Y) (z : Kˣ) (hz : (1 : K) - z ≠ 0),
    D.ordQ P (ψ (cls ⊥ (.ofMul (Units.mk0 _ hz)))) • D.unitQ P (ψ (cls ⊥ (.ofMul z))) =
      D.ordQ P (ψ (cls ⊥ (.ofMul z))) • D.unitQ P (ψ (cls ⊥ (.ofMul (Units.mk0 _ hz))))

end Kronecker

end MilnorAlgDep
