module

public import MilnorAlgDep.Kronecker.Rational.RatFunc
public import MilnorAlgDep.Kronecker.Rigidity

/-!
# Coordinates: the field isomorphism of the constants

Step 5 of the proof of the theorem for rational function fields in the working notes.

Let `ψ : k(t)^×_ℚ ≃ l(s)^×_ℚ` be a `ℚ`-linear isomorphism with `ψ (C_K) = C_L` and a rational local
correspondence `C` (`Kronecker.RatLocalCorrespondence`), and `c = C.weight`. Write `P_a` for the
place of `l(s)` over the place `t = a` of `k(t)` and `P_∞` for the one over `∞`; they have degree
one (`degree_π_eq_one_iff`). Choose `y ∈ l(s)` with divisor `P_0 - P_∞` (a linear fractional
transformation of `s`, `RatFuncCurve.exists_coordinate`). Then:

* `σ₀ a`, the value of `y` at `P_a`, defines a bijection `k → l` with `σ₀ 0 = 0`, and `y - σ₀ a`
  has divisor `P_a - P_∞` (`CurveData.exists_zero_sub_of_simple_pole`);
* `ψ [t - a] = c [y - σ₀ a] + γ_a` with `γ_a ∈ C_L` (both sides have the same orders);
* evaluating at `P_b`: `ψ [b - a] = c [σ₀ b - σ₀ a] + γ_a`; so `γ_a = γ` is independent of `a`, and
  `γ = -c [σ₀ 1]`;
* with `σ a = σ₀ a / σ₀ 1`: `ψ [a] = c [σ a]` and `ψ [b - a] = c [σ b - σ a]`, so `σ` is additive
  and multiplicative up to roots of unity, and it is a field isomorphism by the rigidity lemma
  (`MilnorAlgDep.exists_ringEquiv_of_rootsOfUnity`), applied to `σ⁻¹ : l → k` so that only `k`
  has to embed into `ℂ`.

## Main statements

* `Kronecker.RatLocalCorrespondence.exists_coordinates`: there are a field isomorphism `σ : k ≃ l`
  and a generator `y'` of `l(s)` over `l` with `ψ [t - a] = c [y' - σ a]` and `ψ [a] = c [σ a]` for
  all `a ∈ k`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep

namespace Kronecker

open TauCeti WithZero Function VOf CurveData RatFuncCurve

/-! ### The value of a function at a place -/

namespace RatFuncCurve

variable {l : Type*} [Field l]

open Classical in
/-- The value `y(P) ∈ l` of `y` at a place `P` of `l(s)`: the constant `e` with `y ≡ e` at `P` if
there is one (it is unique), and `0` otherwise. -/
def valueAt (P : Place l (RatFunc l)) (y : RatFunc l) : l :=
  if h : ∃ e : l, P.valuation (y - RatFunc.C e) < 1 then h.choose else 0

theorem valuation_sub_valueAt_lt_one {P : Place l (RatFunc l)} {y : RatFunc l}
    (h : ∃ e : l, P.valuation (y - RatFunc.C e) < 1) :
    P.valuation (y - RatFunc.C (valueAt P y)) < 1 := by
  unfold valueAt
  split_ifs with h'
  · exact h'.choose_spec
  · exact absurd h h'

theorem valueAt_eq {P : Place l (RatFunc l)} {y : RatFunc l} {e : l}
    (h : P.valuation (y - RatFunc.C e) < 1) : valueAt P y = e := by
  have h' := valuation_sub_valueAt_lt_one ⟨e, h⟩
  rw [← RatFunc.algebraMap_eq_C] at h h'
  exact P.eq_of_valuation_sub_lt_one h' h

/-- At a place of degree one, a function without pole has a value. -/
theorem exists_valuation_sub_lt_one_of_degree_eq_one {P : Place l (RatFunc l)} (hP : P.degree = 1)
    {y : RatFunc l} (hy : 0 ≤ P.ord y) : ∃ e : l, P.valuation (y - RatFunc.C e) < 1 := by
  rw [← RatFunc.algebraMap_eq_C]
  exact (Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one P).1 hP y
    ((Place.mem_integers_iff_ord_nonneg P).2 hy)

theorem C_mem_constants (e : l) : RatFunc.C e ∈ constants l :=
  mem_constants.mpr ⟨e, by rw [RatFunc.algebraMap_eq_C]⟩

theorem C_ne_zero {e : l} (he : e ≠ 0) : (RatFunc.C e : RatFunc l) ≠ 0 := fun h ↦
  he (RatFunc.C_injective (by rw [h, map_zero]))

/-- `[u] = [w]` in `l(s)^×_ℚ` for constants `u, w ≠ 0` if and only if `u / w` is a root of unity
in `l`. -/
theorem ratCls_C_eq_ratCls_C_iff {u w : l} (hu : u ≠ 0) (hw : w ≠ 0) :
    ratCls (RatFunc.C u : RatFunc l) = ratCls (RatFunc.C w) ↔
      ∃ ζ : l, (∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1) ∧ u = ζ * w := by
  rw [ratCls_eq_ratCls_iff (C_ne_zero hu) (C_ne_zero hw)]
  constructor
  · rintro ⟨ζ', ⟨n, hn, hζ'⟩, h⟩
    refine ⟨u / w, ⟨n, hn, RatFunc.C_injective ?_⟩, by field_simp⟩
    have : ζ' = RatFunc.C u / RatFunc.C w := by
      rw [h, mul_div_cancel_right₀ _ (C_ne_zero hw)]
    rw [map_pow, map_div₀, ← this, hζ', map_one]
  · rintro ⟨ζ, ⟨n, hn, hζ⟩, rfl⟩
    exact ⟨RatFunc.C ζ, ⟨n, hn, by rw [← map_pow, hζ, map_one]⟩, map_mul _ _ _⟩

end RatFuncCurve

namespace RatLocalCorrespondence

variable {k l : Type*} [Field k] [Field l] [CharZero k] [CharZero l]
  {ψ : VOf (⊥ : Subgroup (RatFunc k)ˣ) ≃ₗ[ℚ] VOf (⊥ : Subgroup (RatFunc l)ˣ)}
  (C : RatLocalCorrespondence (ratFuncCurveData k) (ratFuncCurveData l) ψ.toLinearMap)

/-! ### The places over the rational places -/

/-- The place `t = a` of `k(t)`. -/
abbrev placeAt (a : k) : Place k (RatFunc k) :=
  Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)

/-- The place `P_a` of `l(s)` over the place `t = a` of `k(t)`. -/
def pt (a : k) : Place l (RatFunc l) := C.equiv.symm (placeAt a)

@[simp]
theorem π_pt (a : k) : C.π (C.pt a) = placeAt a := C.π_equiv_symm _

theorem pt_injective : Injective C.pt := fun a b h ↦
  Place.adicOfIrreducible_X_sub_C_injective
    (show placeAt a = placeAt b by rw [← C.π_pt a, h, C.π_pt])

theorem pt_ne_pointInfty (a : k) : C.pt a ≠ C.pointInfty := fun h ↦
  Place.adicOfIrreducible_ne_infty (Polynomial.irreducible_X_sub_C a)
    (show placeAt a = Place.infty k by rw [← C.π_pt a, h, π_pointInfty])

theorem eq_pt_iff {P : Place l (RatFunc l)} {a : k} : P = C.pt a ↔ C.π P = placeAt a :=
  ⟨fun h ↦ h ▸ C.π_pt a, fun h ↦ by rw [pt, ← h, equiv_symm_π]⟩

theorem eq_pointInfty_iff {P : Place l (RatFunc l)} : P = C.pointInfty ↔ C.π P = Place.infty k :=
  ⟨fun h ↦ h ▸ C.π_pointInfty, fun h ↦ by rw [pointInfty, ← h, equiv_symm_π]⟩

/-- `σ₀ a = y(P_a)`, the value of `y` at the place over `t = a`. -/
def σ₀ (y : RatFunc l) (a : k) : l := valueAt (C.pt a) y

/-- `γ_a = ψ [t - a] - c [y - σ₀ a]`; it is a rational constant (`γ_mem`). -/
def γ (y : RatFunc l) (a : k) : VOf (⊥ : Subgroup (RatFunc l)ˣ) :=
  ψ (ratCls (RatFunc.X - RatFunc.C a)) - C.weight • ratCls (y - RatFunc.C (C.σ₀ y a))

theorem map_X_sub_C_eq (y : RatFunc l) (a : k) :
    ψ (ratCls (RatFunc.X - RatFunc.C a)) =
      C.weight • ratCls (y - RatFunc.C (C.σ₀ y a)) + C.γ y a := by
  rw [γ, add_sub_cancel]

variable (hconst : ∀ v, ψ v ∈ constSubmodule (constants l) ↔ v ∈ constSubmodule (constants k))
include hconst

theorem degree_pt (a : k) : (C.pt a).degree = 1 :=
  (C.degree_π_eq_one_iff hconst _).1 (by
    rw [π_pt]
    exact Place.degree_adicOfIrreducible_X_sub_C a)

theorem degree_pointInfty : C.pointInfty.degree = 1 :=
  (C.degree_π_eq_one_iff hconst _).1 (by rw [π_pointInfty]; exact Place.degree_infty k)

theorem r_pt (a : k) : C.r (C.pt a) = C.weight := by
  have h := C.deg_mul_r_eq (C.pt a)
  rw [ratFuncCurveData_deg, ratFuncCurveData_deg, C.degree_pt hconst, π_pt,
    Place.degree_adicOfIrreducible_X_sub_C, Nat.cast_one, one_mul, mul_one] at h
  exact h

omit hconst in
theorem r_pointInfty' : C.weight = (ratFuncCurveData l).deg C.pointInfty * C.r C.pointInfty :=
  rfl

theorem r_pointInfty : C.r C.pointInfty = C.weight := by
  rw [r_pointInfty', ratFuncCurveData_deg, C.degree_pointInfty hconst, Nat.cast_one, one_mul]

omit hconst in
theorem ordQ_map_X_sub_C (a : k) (P : Place l (RatFunc l)) :
    (ratFuncCurveData l).ordQ P (ψ (ratCls (RatFunc.X - RatFunc.C a))) =
      C.r P * (C.π P).ord (RatFunc.X - RatFunc.C a) := by
  have h := C.ordQ_map P (ratCls (RatFunc.X - RatFunc.C a))
  rw [LinearEquiv.coe_toLinearMap] at h
  rw [h, ordQ_ratCls, ratFuncCurveData_ord]

/-- `ψ [t - a]` has order `c` at `P_a`. -/
theorem ordQ_map_X_sub_C_pt (a : k) :
    (ratFuncCurveData l).ordQ (C.pt a) (ψ (ratCls (RatFunc.X - RatFunc.C a))) = C.weight := by
  rw [ordQ_map_X_sub_C, π_pt, Place.ord_adicOfIrreducible_X_sub_C_self, C.r_pt hconst,
    Int.cast_one, mul_one]

/-- `ψ [t - a]` has order `-c` at `P_∞`. -/
theorem ordQ_map_X_sub_C_pointInfty (a : k) :
    (ratFuncCurveData l).ordQ C.pointInfty (ψ (ratCls (RatFunc.X - RatFunc.C a))) =
      -C.weight := by
  rw [ordQ_map_X_sub_C, π_pointInfty, ord_infty_X_sub_C, C.r_pointInfty hconst, Int.cast_neg,
    Int.cast_one, mul_neg_one]

omit hconst in
/-- `ψ [t - a]` has order `0` away from `P_a` and `P_∞`. -/
theorem ordQ_map_X_sub_C_eq_zero (a : k) {P : Place l (RatFunc l)} (h1 : P ≠ C.pt a)
    (h2 : P ≠ C.pointInfty) :
    (ratFuncCurveData l).ordQ P (ψ (ratCls (RatFunc.X - RatFunc.C a))) = 0 := by
  rw [ordQ_map_X_sub_C, Place.ord_X_sub_C_eq_zero_of_ne a (fun h ↦ h1 (C.eq_pt_iff.2 h))
    (fun h ↦ h2 (C.eq_pointInfty_iff.2 h)), Int.cast_zero, mul_zero]

/-! ### The coordinate `y` and the values `σ₀ a` -/

variable {y : RatFunc l} (hy0 : (C.pt 0).ord y = 1) (hyinf : C.pointInfty.ord y = -1)
  (hyo : ∀ P, P ≠ C.pt 0 → P ≠ C.pointInfty → P.ord y = 0)
include hy0 hyinf hyo

omit hconst hyinf in
theorem ord_coord_nonneg (P : Place l (RatFunc l)) (hP : P ≠ C.pointInfty) : 0 ≤ P.ord y := by
  by_cases h0 : P = C.pt 0
  · rw [h0, hy0]
    exact zero_le_one
  · rw [hyo P h0 hP]

omit hyinf in
/-- `y ≡ σ₀ a` at `P_a`, where `σ₀ a = y(P_a)`. -/
theorem valuation_sub_valueAt_pt (a : k) :
    (C.pt a).valuation (y - RatFunc.C (valueAt (C.pt a) y)) < 1 :=
  valuation_sub_valueAt_lt_one (exists_valuation_sub_lt_one_of_degree_eq_one
    (C.degree_pt hconst a) (C.ord_coord_nonneg hy0 hyo _ (C.pt_ne_pointInfty a)))

omit hconst hyinf hyo in
/-- `σ₀ 0 = 0`: `y` vanishes at `P_0`. -/
theorem valueAt_pt_zero : valueAt (C.pt 0) y = 0 := by
  refine valueAt_eq ?_
  have hy : y ≠ 0 := fun h ↦ by rw [h, Place.ord_zero] at hy0; exact zero_ne_one hy0
  rw [map_zero, sub_zero, ← ratFuncCurveData_v, ← ord_pos_iff hy, ratFuncCurveData_ord, hy0]
  exact one_pos

/-- **The divisor of `y - e`**: for every constant `e` there is a place `P ≠ P_∞` of degree one
with `ord_P (y - e) = 1`, and `y - e` has order `-1` at `P_∞` and `0` elsewhere. -/
theorem exists_zero_coord_sub (e : l) :
    ∃ P, P ≠ C.pointInfty ∧ P.degree = 1 ∧ P.ord (y - RatFunc.C e) = 1 ∧
      C.pointInfty.ord (y - RatFunc.C e) = -1 ∧
      ∀ P', P' ≠ P → P' ≠ C.pointInfty → P'.ord (y - RatFunc.C e) = 0 := by
  have := exists_zero_sub_of_simple_pole (D := ratFuncCurveData l) (P₁ := C.pointInfty)
    (by rw [ratFuncCurveData_deg]; exact C.degree_pointInfty hconst)
    (by rw [ratFuncCurveData_ord]; exact hyinf)
    (fun P hP ↦ by rw [ratFuncCurveData_ord]; exact C.ord_coord_nonneg hy0 hyo P hP)
    (C_mem_constants e)
  simpa only [ratFuncCurveData_ord, ratFuncCurveData_deg] using this

/-- The divisor of `y - σ₀ a` is `P_a - P_∞`. -/
theorem ord_coord_sub_valueAt (a : k) :
    (C.pt a).ord (y - RatFunc.C (valueAt (C.pt a) y)) = 1 ∧
      C.pointInfty.ord (y - RatFunc.C (valueAt (C.pt a) y)) = -1 ∧
      ∀ P, P ≠ C.pt a → P ≠ C.pointInfty → P.ord (y - RatFunc.C (valueAt (C.pt a) y)) = 0 := by
  obtain ⟨Q, hQinf, -, hQ1, hinf, hQo⟩ :=
    C.exists_zero_coord_sub hconst hy0 hyinf hyo (valueAt (C.pt a) y)
  have hval := C.valuation_sub_valueAt_pt hconst hy0 hyo a
  have hne : y - RatFunc.C (valueAt (C.pt a) y) ≠ 0 := fun h ↦ by
    rw [h, Place.ord_zero] at hinf
    exact absurd hinf (by norm_num)
  have hQa : Q = C.pt a := by
    by_contra h
    have h0 := hQo (C.pt a) (Ne.symm h) (C.pt_ne_pointInfty a)
    rw [← ratFuncCurveData_v, ← ord_pos_iff hne, ratFuncCurveData_ord, h0] at hval
    exact lt_irrefl 0 hval
  subst hQa
  exact ⟨hQ1, hinf, hQo⟩

/-- `σ₀` is injective: `y - σ₀ a` has its only zero at `P_a`. -/
theorem valueAt_pt_injective : Injective fun a : k ↦ valueAt (C.pt a) y := by
  intro a b hab
  simp only at hab
  by_contra hne
  have h := (C.ord_coord_sub_valueAt hconst hy0 hyinf hyo a).2.2 (C.pt b)
    (fun h' ↦ hne (C.pt_injective h').symm) (C.pt_ne_pointInfty b)
  rw [hab, (C.ord_coord_sub_valueAt hconst hy0 hyinf hyo b).1] at h
  exact one_ne_zero h

/-- `σ₀` is surjective: the zero of `y - e` is a place of degree one other than `P_∞`, hence a
`P_a` (rational points correspond). -/
theorem valueAt_pt_surjective : Surjective fun a : k ↦ valueAt (C.pt a) y := by
  intro e
  obtain ⟨P, hPinf, hdeg, hP1, -, -⟩ := C.exists_zero_coord_sub hconst hy0 hyinf hyo e
  have hdegπ : (C.π P).degree = 1 := (C.degree_π_eq_one_iff hconst P).2 hdeg
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdegπ with h | ⟨a, h⟩
  · exact absurd (C.eq_pointInfty_iff.2 h) hPinf
  · refine ⟨a, valueAt_eq ?_⟩
    have hP : P = C.pt a := C.eq_pt_iff.2 h
    have hne : y - RatFunc.C e ≠ 0 := fun h0 ↦ by
      rw [h0, Place.ord_zero] at hP1
      exact zero_ne_one hP1
    rw [← hP, ← ratFuncCurveData_v, ← ord_pos_iff hne, ratFuncCurveData_ord, hP1]
    exact one_pos

omit hconst hy0 hyinf hyo in
theorem C_sub_C (a b : l) : (RatFunc.C a - RatFunc.C b : RatFunc l) = RatFunc.C (a - b) :=
  (map_sub _ a b).symm

/-- `γ_a ∈ C_L`: `ψ [t - a]` and `c [y - σ₀ a]` have the same orders everywhere. -/
theorem γ_mem (a : k) : C.γ y a ∈ constSubmodule (constants l) := by
  refine mem_constSubmodule_of_forall_ordQ_eq_zero (D := ratFuncCurveData l) fun P ↦ ?_
  obtain ⟨h1, h2, h3⟩ := C.ord_coord_sub_valueAt hconst hy0 hyinf hyo a
  rw [γ, map_sub, map_smul, ordQ_ratCls, ratFuncCurveData_ord, σ₀, smul_eq_mul, sub_eq_zero]
  by_cases hPa : P = C.pt a
  · rw [hPa, C.ordQ_map_X_sub_C_pt hconst, h1, Int.cast_one, mul_one]
  by_cases hPinf : P = C.pointInfty
  · rw [hPinf, C.ordQ_map_X_sub_C_pointInfty hconst, h2, Int.cast_neg, Int.cast_one, mul_neg_one]
  · rw [C.ordQ_map_X_sub_C_eq_zero a hPa hPinf, h3 P hPa hPinf, Int.cast_zero, mul_zero]

theorem σ₀_injective : Injective (C.σ₀ y) := C.valueAt_pt_injective hconst hy0 hyinf hyo

theorem σ₀_surjective : Surjective (C.σ₀ y) := C.valueAt_pt_surjective hconst hy0 hyinf hyo

omit hconst hyinf hyo in
theorem σ₀_zero : C.σ₀ y 0 = 0 := C.valueAt_pt_zero hy0

/-- **Evaluation at `P_b`** (step 5 of the notes): `ψ [b - a] = c [σ₀ b - σ₀ a] + γ_a` for
`a ≠ b`, since `t - a ≡ b - a` at `t = b` and `y - σ₀ a ≡ σ₀ b - σ₀ a` at `P_b`. -/
theorem map_C_sub {a b : k} (hab : a ≠ b) :
    ψ (ratCls (RatFunc.C (b - a))) =
      C.weight • ratCls (RatFunc.C (C.σ₀ y b - C.σ₀ y a)) + C.γ y a := by
  have hσ : C.σ₀ y b - C.σ₀ y a ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hab (C.σ₀_injective hconst hy0 hyinf hyo h).symm
  -- `t - a ≡ b - a` at `t = b`
  have h1 : (ratFuncCurveData l).unitQ (C.pt b) (ψ (ratCls (RatFunc.X - RatFunc.C a))) =
      (ratFuncCurveData l).unitQ (C.pt b) (ψ (ratCls (RatFunc.C (b - a)))) := by
    have := C.unitQ_map_ratCls_eq (C.pt b) (x := RatFunc.X - RatFunc.C a)
      (x' := RatFunc.C (b - a)) ?_ ?_
    · simpa only [LinearEquiv.coe_toLinearMap] using this
    · rw [π_pt]
      exact (ratFuncCurveData k).v_eq_one_of_mem _ (C_mem_constants _)
        (C_ne_zero (sub_ne_zero.2 (Ne.symm hab)))
    · rw [π_pt, show RatFunc.X - RatFunc.C a - RatFunc.C (b - a) = RatFunc.X - RatFunc.C b by
        rw [map_sub]; ring, ← ord_pos_iff (RatFunc.X_sub_C_ne_zero b), ratFuncCurveData_ord,
        Place.ord_adicOfIrreducible_X_sub_C_self]
      exact one_pos
  -- `y - σ₀ a ≡ σ₀ b - σ₀ a` at `P_b`
  have h2 : (ratFuncCurveData l).unitQ (C.pt b) (ratCls (y - RatFunc.C (C.σ₀ y a))) =
      (ratFuncCurveData l).unitQ (C.pt b) (ratCls (RatFunc.C (C.σ₀ y b - C.σ₀ y a))) := by
    refine unitQ_ratCls_eq_of_v_sub_lt_one ?_ ?_
    · exact (ratFuncCurveData l).v_eq_one_of_mem _ (C_mem_constants _) (C_ne_zero hσ)
    · rw [show y - RatFunc.C (C.σ₀ y a) - RatFunc.C (C.σ₀ y b - C.σ₀ y a) =
        y - RatFunc.C (C.σ₀ y b) by rw [map_sub]; ring]
      exact C.valuation_sub_valueAt_pt hconst hy0 hyo b
  have hmem1 : ψ (ratCls (RatFunc.C (b - a))) ∈ constSubmodule (constants l) :=
    (hconst _).2 (ratCls_mem_constSubmodule (C_mem_constants _))
  have hmem2 : C.weight • ratCls (RatFunc.C (C.σ₀ y b - C.σ₀ y a)) + C.γ y a ∈
      constSubmodule (constants l) :=
    add_mem (Submodule.smul_mem _ _ (ratCls_mem_constSubmodule (C_mem_constants _)))
      (C.γ_mem hconst hy0 hyinf hyo a)
  refine eq_of_unitQ_eq (D := ratFuncCurveData l) (P := C.pt b) hmem1 hmem2 ?_
  rw [← h1, C.map_X_sub_C_eq y a, map_add, map_add, map_smul, map_smul, h2]

/-- `γ_a` does not depend on `a`. -/
theorem γ_eq_γ_zero (a : k) : C.γ y a = C.γ y 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rfl
  have h1 := C.map_C_sub hconst hy0 hyinf hyo ha
  have h2 := C.map_C_sub hconst hy0 hyinf hyo (Ne.symm ha)
  rw [← C_sub_C, ratCls_sub_comm, C_sub_C, h2, ← C_sub_C, ratCls_sub_comm, C_sub_C] at h1
  exact (add_left_cancel h1).symm

/-- `γ = -c [σ₀ 1]`, from the evaluation of `ψ [1 - 0] = 0`. -/
theorem γ_eq (a : k) : C.γ y a = -(C.weight • ratCls (RatFunc.C (C.σ₀ y 1))) := by
  rw [C.γ_eq_γ_zero hconst hy0 hyinf hyo a]
  have h := C.map_C_sub hconst hy0 hyinf hyo (zero_ne_one (α := k))
  rw [sub_zero, map_one, ratCls_one, map_zero, C.σ₀_zero hy0, sub_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem σ₀_one_ne_zero : C.σ₀ y 1 ≠ 0 := by
  rw [← C.σ₀_zero (y := y) hy0]
  exact fun h ↦ one_ne_zero (C.σ₀_injective hconst hy0 hyinf hyo h)

/-- `ψ [b - a] = c [(σ₀ b - σ₀ a) / σ₀ 1]` for all `a, b`. -/
theorem map_C_sub_eq (a b : k) :
    ψ (ratCls (RatFunc.C (b - a))) =
      C.weight • ratCls (RatFunc.C ((C.σ₀ y b - C.σ₀ y a) / C.σ₀ y 1)) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have hσ : C.σ₀ y b - C.σ₀ y a ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hab (C.σ₀_injective hconst hy0 hyinf hyo h).symm
  rw [C.map_C_sub hconst hy0 hyinf hyo hab, C.γ_eq hconst hy0 hyinf hyo, map_div₀,
    ratCls_div (C_ne_zero hσ) (C_ne_zero (C.σ₀_one_ne_zero hconst hy0 hyinf hyo)), smul_sub]
  exact (sub_eq_add_neg _ _).symm

/-- `ψ [b - a] = c [σ' b - σ' a]` with `σ' a = σ₀ a / σ₀ 1`. -/
theorem map_C_sub_eq' (a b : k) :
    ψ (ratCls (RatFunc.C (b - a))) =
      C.weight • ratCls (RatFunc.C (C.σ₀ y b / C.σ₀ y 1 - C.σ₀ y a / C.σ₀ y 1)) := by
  rw [C.map_C_sub_eq hconst hy0 hyinf hyo, sub_div]

/-- `ψ [a] = c [σ' a]` with `σ' a = σ₀ a / σ₀ 1`. -/
theorem map_C_eq (a : k) :
    ψ (ratCls (RatFunc.C a)) = C.weight • ratCls (RatFunc.C (C.σ₀ y a / C.σ₀ y 1)) := by
  have := C.map_C_sub_eq' hconst hy0 hyinf hyo 0 a
  rwa [sub_zero, C.σ₀_zero hy0, zero_div, sub_zero] at this

/-- **The field isomorphism of the constants** (step 5 of the notes): `σ a = σ₀ a / σ₀ 1` is a
field isomorphism `k ≃ l`. It is additive and multiplicative up to roots of unity, because
`ψ [a] = c [σ a]` and `ψ [b - a] = c [σ b - σ a]`; the rigidity lemma
(`MilnorAlgDep.exists_ringEquiv_of_rootsOfUnity`) is applied to `σ⁻¹ : l → k`, so that only `k`
needs to embed into `ℂ`. -/
theorem exists_ringEquiv_σ [Algebra.IsAlgebraic ℚ k] :
    ∃ σ : k ≃+* l, ∀ a, σ a = C.σ₀ y a / C.σ₀ y 1 := by
  set s := C.σ₀ y 1 with hs
  have hs0 : s ≠ 0 := C.σ₀_one_ne_zero hconst hy0 hyinf hyo
  set σ' : k → l := fun a ↦ C.σ₀ y a / s with hσ'
  have hσ'0 : σ' 0 = 0 := by simp [σ', C.σ₀_zero hy0]
  have hσ'1 : σ' 1 = 1 := div_self hs0
  have hbij : Bijective σ' := by
    refine ⟨fun a b h ↦ C.σ₀_injective hconst hy0 hyinf hyo ?_, fun e ↦ ?_⟩
    · simpa [σ', div_left_inj₀ hs0] using h
    · obtain ⟨a, ha⟩ := C.σ₀_surjective hconst hy0 hyinf hyo (e * s)
      exact ⟨a, by simp [σ', ha, mul_div_cancel_right₀ _ hs0]⟩
  have hR (a b : k) :
      ψ (ratCls (RatFunc.C (b - a))) = C.weight • ratCls (RatFunc.C (σ' b - σ' a)) :=
    C.map_C_sub_eq' hconst hy0 hyinf hyo a b
  have hR1 (a : k) : ψ (ratCls (RatFunc.C a)) = C.weight • ratCls (RatFunc.C (σ' a)) :=
    C.map_C_eq hconst hy0 hyinf hyo a
  set e := Equiv.ofBijective σ' hbij
  have he (a : k) : e a = σ' a := rfl
  have hesymm0 : e.symm 0 = 0 := by rw [Equiv.symm_apply_eq, he, hσ'0]
  have hσ'e (x : l) : σ' (e.symm x) = x := e.apply_symm_apply x
  have hne0 {x : l} (hx : x ≠ 0) : e.symm x ≠ 0 := fun h ↦ hx (by rw [← hσ'e x, h, hσ'0])
  have hc := C.weight_ne_zero
  have hinj {v w : VOf (⊥ : Subgroup (RatFunc k)ˣ)} (h : ψ v = ψ w) : v = w := ψ.injective h
  obtain ⟨ρ, hρ⟩ := exists_ringEquiv_of_rootsOfUnity (F := l) (F' := k) e.symm e.symm.bijective
    (by rw [Equiv.symm_apply_eq, he, hσ'1])
    (fun x y ↦ by
      by_cases hx : x = 0
      · exact ⟨1, ⟨1, one_ne_zero, one_pow 1⟩, by rw [hx, zero_mul, hesymm0, mul_zero, zero_mul]⟩
      by_cases hy : y = 0
      · exact ⟨1, ⟨1, one_ne_zero, one_pow 1⟩, by rw [hy, mul_zero, hesymm0, mul_zero]⟩
      have ha := hne0 hx
      have hb := hne0 hy
      have hw := hne0 (mul_ne_zero hx hy)
      have h : ratCls (RatFunc.C (e.symm (x * y)) : RatFunc k) =
          ratCls (RatFunc.C (e.symm x * e.symm y)) := by
        refine hinj ?_
        calc ψ (ratCls (RatFunc.C (e.symm (x * y)))) = C.weight • ratCls (RatFunc.C (x * y)) := by
              rw [hR1, hσ'e]
          _ = C.weight • ratCls (RatFunc.C x) + C.weight • ratCls (RatFunc.C y) := by
              rw [map_mul, ratCls_mul (C_ne_zero hx) (C_ne_zero hy), smul_add]
          _ = ψ (ratCls (RatFunc.C (e.symm x * e.symm y))) := by
              rw [map_mul, ratCls_mul (C_ne_zero ha) (C_ne_zero hb), map_add, hR1, hR1, hσ'e,
                hσ'e]
      obtain ⟨ζ, hζ, h'⟩ := (ratCls_C_eq_ratCls_C_iff hw (mul_ne_zero ha hb)).1 h
      exact ⟨ζ, hζ, by rw [h', mul_assoc]⟩)
    (fun x y ↦ by
      by_cases hxy : x = y
      · exact ⟨1, ⟨1, one_ne_zero, one_pow 1⟩, by rw [hxy, sub_self, sub_self, hesymm0, mul_zero]⟩
      have hab : e.symm x - e.symm y ≠ 0 := sub_ne_zero.2 fun h ↦ hxy (e.symm.injective h)
      have hw := hne0 (sub_ne_zero.2 hxy)
      have h : ratCls (RatFunc.C (e.symm x - e.symm y) : RatFunc k) =
          ratCls (RatFunc.C (e.symm (x - y))) := by
        refine hinj ?_
        rw [hR, hR1, hσ'e, hσ'e, hσ'e]
      exact (ratCls_C_eq_ratCls_C_iff hab hw).1 h)
  refine ⟨ρ.symm, fun a ↦ ?_⟩
  rw [RingEquiv.symm_apply_eq, hρ, eq_comm, Equiv.symm_apply_eq, he]

/-- Step 5 of the notes, for a given coordinate `y` with divisor `P_0 - P_∞` generating `l(s)`:
there are a field isomorphism `σ : k ≃ l` and a generator `y'` of `l(s)` over `l` with
`ψ [t - a] = c [y' - σ a]` and `ψ [a] = c [σ a]` for all `a ∈ k` (`y' = y / σ₀ 1`). -/
theorem exists_coordinates_of_coord [Algebra.IsAlgebraic ℚ k]
    (hadj : IntermediateField.adjoin l {y} = ⊤) :
    ∃ (σ : k ≃+* l) (y' : RatFunc l), IntermediateField.adjoin l {y'} = ⊤ ∧
      (∀ a : k, ψ (ratCls (RatFunc.X - RatFunc.C a)) =
        C.weight • ratCls (y' - RatFunc.C (σ a))) ∧
      ∀ a : k, ψ (ratCls (RatFunc.C a)) = C.weight • ratCls (RatFunc.C (σ a)) := by
  obtain ⟨σ, hσ⟩ := C.exists_ringEquiv_σ hconst hy0 hyinf hyo
  have hs0 := C.σ₀_one_ne_zero hconst hy0 hyinf hyo
  refine ⟨σ, y / RatFunc.C (C.σ₀ y 1), ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · refine top_le_iff.mp ?_
    rw [← hadj]
    refine IntermediateField.adjoin_simple_le_iff.mpr ?_
    have := mul_mem (IntermediateField.mem_adjoin_simple_self l (y / RatFunc.C (C.σ₀ y 1)))
      (C_mem_adjoin (y / RatFunc.C (C.σ₀ y 1)) (C.σ₀ y 1))
    rwa [div_mul_cancel₀ _ (C_ne_zero hs0)] at this
  · have hne : y - RatFunc.C (C.σ₀ y a) ≠ 0 := fun h ↦ by
      have := (C.ord_coord_sub_valueAt hconst hy0 hyinf hyo a).2.1
      rw [← σ₀, h, Place.ord_zero] at this
      exact absurd this (by norm_num)
    have e : y / RatFunc.C (C.σ₀ y 1) - RatFunc.C (σ a) =
        (y - RatFunc.C (C.σ₀ y a)) / RatFunc.C (C.σ₀ y 1) := by
      rw [hσ, map_div₀, sub_div]
    rw [C.map_X_sub_C_eq, C.γ_eq hconst hy0 hyinf hyo, e, ratCls_div hne (C_ne_zero hs0),
      smul_sub]
    exact (sub_eq_add_neg _ _).symm
  · rw [C.map_C_eq hconst hy0 hyinf hyo, hσ]

omit hy0 hyinf hyo

/-- **Step 5 of the notes** (coordinates): there are a field isomorphism `σ : k ≃ l` and a
generator `y'` of `l(s)` over `l` with `ψ [t - a] = c [y' - σ a]` and `ψ [a] = c [σ a]` for all
`a ∈ k`, where `c = C.weight`. -/
theorem exists_coordinates [Algebra.IsAlgebraic ℚ k] :
    ∃ (σ : k ≃+* l) (y' : RatFunc l), IntermediateField.adjoin l {y'} = ⊤ ∧
      (∀ a : k, ψ (ratCls (RatFunc.X - RatFunc.C a)) =
        C.weight • ratCls (y' - RatFunc.C (σ a))) ∧
      ∀ a : k, ψ (ratCls (RatFunc.C a)) = C.weight • ratCls (RatFunc.C (σ a)) := by
  obtain ⟨y, -, hy0, hyinf, hyo, hadj⟩ := exists_coordinate (C.degree_pt hconst 0)
    (C.degree_pointInfty hconst) (C.pt_ne_pointInfty 0)
  exact C.exists_coordinates_of_coord hconst hy0 hyinf hyo hadj

end RatLocalCorrespondence

end Kronecker

end MilnorAlgDep
