module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Additivity from zeros, poles and the fibre over one

Work package K3c-1 of the Kronecker programme (issue #35): two elementary lemmas, the global
step in the reconstruction of a function field from its integral Milnor `K`-ring ("additivity
without a coordinate"). A multiplicative map `ψ : Kˣ →* Lˣ` which matches zeros, poles and the
fibre over `1` at every point is additive.

## Conventions

Points are indexed by types: `vL : Y → Valuation L ℤᵐ⁰` and `vK : X → Valuation K ℤᵐ⁰` are
arbitrary valuations with values in `ℤᵐ⁰ = WithZero (Multiplicative ℤ)`, and `π : Y → X`. With
Mathlib's normalization (a uniformizer has value `exp (-1)`), the order of `y ≠ 0` at `P` is
`ord_P(y) = -log (vL P y)`, so

* `ord_P(y) > 0` ("`y` has a zero at `P`") is `vL P y < 1`, `ord_P(y) = 0` is `vL P y = 1`;
* `ord_P(y) = 1` ("a simple zero") is `vL P y = exp (-1)`;
* "`y ≡ 1` at `P`" (`ord_P(y - 1) > 0` or `y = 1`) is `vL P (y - 1) < 1`;
* the product formula `∑_P d_P ord_P(y) = 0` is `∏ᶠ P, vL P y ^ d P = 1`, together with the
  finiteness of `{P | ord_P(y) ≠ 0}`.

## Main statements

* `Kronecker.coe_map_one_sub_of_fibre`: Lemma 1 (fibre over one). Under (H1) `ψ` preserves
  orders, (H2) `ψ` matches the fibres over `1` at units, (H3) the product formula on `L` with
  positive weights `d`, (H4) a unit of `L` without zeros or poles which is `≡ 1` somewhere is
  `1`: if `f ≠ 0, 1` has a zero at some `P₀` and `1 - f` has only simple zeros, then
  `ψ (1 - f) = 1 - ψ f`.
* `Kronecker.isGood_of_fibre`: the same for `1 + t` (if `ψ (-1) = -1`).
* `Kronecker.IsGood`: `t ≠ 0, -1` with `ψ (1 + t) = 1 + ψ t`.
* `Kronecker.isGood_of_forall_exists`, `Kronecker.exists_ringHom_of_forall_exists`: Lemma 2
  (from generic additivity to a ring homomorphism). If `ψ (-1) = -1` and for every `t ≠ 0, -1`
  there is `s` such that `s`, `(t - s) / (1 + s)` and `-s / t` are good, then every `t ≠ 0, -1`
  is good, and `ψ` extended by `0 ↦ 0` is a ring homomorphism `K →+* L`.
* `Kronecker.exists_ringHom_of_fibre`: the two combined.

## Remarks on the proofs

In Lemma 1, at a point `P` over `Q = π P` where `f` and `1 - f` are both units, the argument
only needs `ord_P(1 - ψ f) ≥ 0`, which holds since `ψ f` is a unit at `P`; so (H2) is used only
at points where `1 - f` has a zero (for `x = f`) and at `P₀` (for `x = 1 - f`).

In Lemma 2 the conditions `s ≠ 0`, `s ≠ -1`, `s ≠ t` are not assumed separately: the first two
are part of "`s` is good", and `(t - s) / (1 + s) ≠ 0` (part of "`(t - s) / (1 + s)` is good")
forces `s ≠ t`.
-/

@[expose] public section

namespace MilnorAlgDep

namespace Kronecker

open Function WithZero

variable {K L : Type*} [Field K] [Field L]

/-- `1 + t ≠ 0` for `t ≠ -1`. -/
theorem one_add_ne_zero_of_ne_neg_one {t : K} (ht : t ≠ -1) : 1 + t ≠ 0 := by
  rw [add_comm]
  exact fun h ↦ ht (eq_neg_of_add_eq_zero_left h)

/-! ### The product formula -/

/-- If a function `w : Y → ℤᵐ⁰` with finite multiplicative support satisfies the product formula
`∏ᶠ P, w P ^ d P = 1` with positive weights `d` and `1 ≤ w P` for all `P`, then `w = 1`.
(Work package K3c-1 of the Kronecker programme, issue #35.) -/
theorem eq_one_of_finprod_pow_eq_one {Y : Type*} {w : Y → ℤᵐ⁰} {d : Y → ℕ}
    (hd : ∀ P, 0 < d P) (hfin : HasFiniteMulSupport w) (hprod : ∏ᶠ P, w P ^ d P = 1)
    (hle : ∀ P, 1 ≤ w P) (P : Y) : w P = 1 := by
  have hfin : (mulSupport w).Finite := hfin
  have hsub : mulSupport (fun P ↦ w P ^ d P) ⊆ Set.Finite.toFinset hfin := by
    intro Q hQ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro hQ1
    exact hQ (by simp only [hQ1, one_pow])
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
    Finset.prod_eq_one_iff_of_one_le fun Q _ ↦ one_le_pow₀ (hle Q)] at hprod
  by_cases hP : P ∈ Set.Finite.toFinset hfin
  · by_contra hne
    exact (one_lt_pow₀ (lt_of_le_of_ne (hle P) (Ne.symm hne)) (hd P).ne').ne' (hprod P hP)
  · rw [Set.Finite.mem_toFinset] at hP
    exact notMem_mulSupport.1 hP

/-! ### Lemma 1: the fibre over one -/

section FibreOverOne

variable {X Y : Type*} (ψ : Kˣ →* Lˣ) (vK : X → Valuation K ℤᵐ⁰) (vL : Y → Valuation L ℤᵐ⁰)
  (π : Y → X) (d : Y → ℕ)

/-- **Lemma 1 (fibre over one).** Let `ψ : Kˣ →* Lˣ`, with points `P : Y` of `L` (valuations
`vL P`), points `Q : X` of `K` (valuations `vK Q`), a map `π : Y → X` and positive weights
`d : Y → ℕ`, such that

* (H1) `ord_P (ψ x) = ord_{π P} x` for all `x : Kˣ`;
* (H2) for `x : Kˣ` with `ord_{π P} x = 0`: `ψ x ≡ 1` at `P` if and only if `x ≡ 1` at `π P`;
* (H3) the product formula `∑_P d P · ord_P y = 0` on `L` (a finite sum);
* (H4) a unit `y` of `L` with `ord_P y = 0` for all `P` and `y ≡ 1` at some `P₀` is `1`.

Let `f ≠ 0, 1` have a zero at some `π P₀`, and suppose `1 - f` has only simple zeros at the points
`π P`. Then `ψ (1 - f) = 1 - ψ f`. (Work package K3c-1 of the Kronecker programme, issue #35.)

Proof: `y = ψ (1 - f) / (1 - ψ f)` has no zeros (case analysis on `ord_{π P} f`; at the zeros of
`1 - f` this uses (H2) and simplicity), hence by (H3) no poles; it is `≡ 1` at `P₀` by (H2), so
`y = 1` by (H4). -/
theorem coe_map_one_sub_of_fibre (hd : ∀ P, 0 < d P)
    (hval : ∀ (P : Y) (x : Kˣ), vL P (ψ x) = vK (π P) x)
    (hfib : ∀ (P : Y) (x : Kˣ), vK (π P) x = 1 →
      (vL P ((ψ x : L) - 1) < 1 ↔ vK (π P) ((x : K) - 1) < 1))
    (hfin : ∀ y : Lˣ, HasFiniteMulSupport fun P ↦ vL P y)
    (hprod : ∀ y : Lˣ, ∏ᶠ P, vL P y ^ d P = 1)
    (hone : ∀ y : Lˣ, (∀ P, vL P y = 1) → ∀ P₀, vL P₀ ((y : L) - 1) < 1 → y = 1)
    {f : K} (hf0 : f ≠ 0) (hf1 : f ≠ 1) {P₀ : Y} (hzero : vK (π P₀) f < 1)
    (hsimple : ∀ P, vK (π P) (1 - f) < 1 → vK (π P) (1 - f) = exp (-1)) :
    (ψ (Units.mk0 (1 - f) (sub_ne_zero.2 hf1.symm)) : L) = 1 - ψ (Units.mk0 f hf0) := by
  set F : Kˣ := Units.mk0 f hf0 with hF
  set F' : Kˣ := Units.mk0 (1 - f) (sub_ne_zero.2 hf1.symm) with hF'
  set g : Lˣ := ψ F
  set h : Lˣ := ψ F'
  have hg (P : Y) : vL P (g : L) = vK (π P) f := hval P F
  have hh (P : Y) : vL P (h : L) = vK (π P) (1 - f) := hval P F'
  have hg1 : (g : L) ≠ 1 := by
    intro hg1
    have := hg P₀
    rw [hg1, map_one] at this
    exact hzero.ne this.symm
  set u : Lˣ := Units.mk0 (1 - (g : L)) (sub_ne_zero.2 (Ne.symm hg1)) with hu_def
  -- `1 - ψ f` has at least the zeros of `ψ (1 - f)`.
  have key (P : Y) : vL P (u : L) ≤ vL P (h : L) := by
    rw [hh, hu_def, Units.val_mk0]
    rcases lt_trichotomy (vK (π P) f) 1 with hlt | heq | hgt
    · rw [Valuation.map_one_sub_of_lt _ hlt, Valuation.map_one_sub_of_lt _ (by rwa [hg])]
    · by_cases h1 : vK (π P) (1 - f) < 1
      · rw [hsimple P h1]
        have hfib' : vL P ((g : L) - 1) < 1 :=
          (hfib P F (by rwa [hF, Units.val_mk0])).2
            (by rwa [hF, Units.val_mk0, Valuation.map_sub_swap])
        rw [Valuation.map_sub_swap] at hfib'
        rwa [← lt_mul_exp_iff_le exp_ne_zero, ← exp_add, neg_add_cancel, exp_zero]
      · calc vL P (1 - (g : L)) ≤ max (vL P 1) (vL P g) := Valuation.map_sub _ _ _
          _ = 1 := by rw [map_one, hg, heq, max_self]
          _ ≤ _ := not_lt.1 h1
    · have hK : vK (π P) (1 - f) = vK (π P) f :=
        Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one])
      have hL : vL P (1 - (g : L)) = vL P g :=
        Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one, hg])
      rw [hK, hL, hg]
  set y : Lˣ := h / u with hy_def
  have hy (P : Y) : 1 ≤ vL P (y : L) := by
    rw [hy_def, Units.val_div_eq_div_val, map_div₀,
      one_le_div₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 u.ne_zero))]
    exact key P
  have hy1 : ∀ P, vL P (y : L) = 1 :=
    eq_one_of_finprod_pow_eq_one hd (hfin y) (hprod y) hy
  -- `y ≡ 1` at `P₀`.
  have hyP₀ : vL P₀ ((y : L) - 1) < 1 := by
    have hu1 : vL P₀ (u : L) = 1 := by
      rw [hu_def, Units.val_mk0]
      exact Valuation.map_one_sub_of_lt _ (by rw [hg]; exact hzero)
    have hyu : (y : L) - 1 = ((h : L) - 1 + g) / u := by
      rw [hy_def, Units.val_div_eq_div_val, eq_div_iff u.ne_zero, sub_mul,
        div_mul_cancel₀ _ u.ne_zero, hu_def, Units.val_mk0]
      ring
    rw [hyu, map_div₀, hu1, div_one]
    refine Valuation.map_add_lt _ ?_ (by rw [hg]; exact hzero)
    have hF'1 : vK (π P₀) (F' : K) = 1 := by
      rw [hF', Units.val_mk0]
      exact Valuation.map_one_sub_of_lt _ hzero
    refine (hfib P₀ F' hF'1).2 ?_
    rwa [hF', Units.val_mk0, sub_sub_cancel_left, Valuation.map_neg]
  have hyone : h = u := div_eq_one.1 (hone y hy1 P₀ hyP₀)
  have := congrArg Units.val hyone
  rwa [hu_def, Units.val_mk0] at this

end FibreOverOne

/-! ### Lemma 2: from generic additivity to a ring homomorphism -/

/-- `t : K` is *good* for `ψ : Kˣ →* Lˣ` if `t ≠ 0`, `t ≠ -1` and `ψ (1 + t) = 1 + ψ t`.
(Work package K3c-1 of the Kronecker programme, issue #35.) -/
structure IsGood (ψ : Kˣ →* Lˣ) (t : K) : Prop where
  ne_zero : t ≠ 0
  ne_neg_one : t ≠ -1
  map_one_add : (ψ (Units.mk0 (1 + t) (one_add_ne_zero_of_ne_neg_one ne_neg_one)) : L) =
    1 + ψ (Units.mk0 t ne_zero)

namespace IsGood

variable {ψ : Kˣ →* Lˣ} {t : K}

/-- The defining identity of a good element, for arbitrary units with values `1 + t` and `t`. -/
theorem map_eq (ht : IsGood ψ t) {x z : Kˣ} (hx : (x : K) = 1 + t) (hz : (z : K) = t) :
    (ψ x : L) = 1 + ψ z := by
  have hx' : x = Units.mk0 (1 + t) (one_add_ne_zero_of_ne_neg_one ht.ne_neg_one) :=
    Units.ext (by rw [hx, Units.val_mk0])
  have hz' : z = Units.mk0 t ht.ne_zero := Units.ext (by rw [hz, Units.val_mk0])
  rw [hx', hz']
  exact ht.map_one_add

end IsGood

section Lemma2

variable (ψ : Kˣ →* Lˣ)

/-- **Lemma 2, first part.** If `ψ (-1) = -1` and, for every `t ≠ 0, -1`, there is `s` such that
`s`, `(t - s) / (1 + s)` and `-s / t` are good, then every `t ≠ 0, -1` is good.
(Then automatically `s ≠ 0, -1, t`.) (Work package K3c-1 of the Kronecker programme,
issue #35.)

Proof: `ψ (1 + t) = ψ (1 + s) ψ (1 + (t - s) / (1 + s)) = 1 + ψ s + ψ (t - s)` and
`ψ (t - s) = ψ t ψ (1 + (-s / t)) = ψ t - ψ s`. -/
theorem isGood_of_forall_exists (hψ : ψ (-1) = -1)
    (h : ∀ t : K, t ≠ 0 → t ≠ -1 →
      ∃ s : K, IsGood ψ s ∧ IsGood ψ ((t - s) / (1 + s)) ∧ IsGood ψ (-s / t))
    {t : K} (ht0 : t ≠ 0) (ht1 : t ≠ -1) : IsGood ψ t := by
  obtain ⟨s, hs, hu, hw⟩ := h t ht0 ht1
  have hs1 : 1 + s ≠ 0 := one_add_ne_zero_of_ne_neg_one hs.ne_neg_one
  have hts : t - s ≠ 0 := by
    intro hts
    exact hu.ne_zero (by rw [hts, zero_div])
  have ht1' : 1 + t ≠ 0 := one_add_ne_zero_of_ne_neg_one ht1
  refine ⟨ht0, ht1, ?_⟩
  -- The units involved.
  set S := Units.mk0 s hs.ne_zero
  set S1 := Units.mk0 (1 + s) hs1
  set T := Units.mk0 t ht0
  set T1 := Units.mk0 (1 + t) ht1'
  set D := Units.mk0 (t - s) hts
  set U := Units.mk0 ((t - s) / (1 + s)) hu.ne_zero
  set U1 := Units.mk0 (1 + (t - s) / (1 + s))
    (one_add_ne_zero_of_ne_neg_one hu.ne_neg_one)
  set W := Units.mk0 (-s / t) hw.ne_zero
  set W1 := Units.mk0 (1 + -s / t) (one_add_ne_zero_of_ne_neg_one hw.ne_neg_one)
  -- Multiplicative relations between them, transported by `ψ`.
  have rel {a b c : Kˣ} (habc : a * b = c) : (ψ a : L) * ψ b = ψ c := by
    rw [← Units.val_mul, ← map_mul, habc]
  have hU : (ψ U : L) * ψ S1 = ψ D :=
    rel (Units.ext (by simp only [Units.val_mul, Units.val_mk0, U, S1, D]; field_simp))
  have hU1 : (ψ U1 : L) * ψ S1 = ψ T1 :=
    rel (Units.ext (by simp only [Units.val_mul, Units.val_mk0, U1, S1, T1]; field_simp; ring))
  have hW : (ψ W : L) * ψ T = -ψ S := by
    have hWT : W * T = -1 * S := by
      ext
      simp only [Units.val_mul, Units.val_mk0, Units.val_neg, Units.val_one, W, T, S]
      field_simp
    rw [rel hWT, map_mul, hψ, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul]
  have hW1 : (ψ W1 : L) * ψ T = ψ D :=
    rel (Units.ext (by simp only [Units.val_mul, Units.val_mk0, W1, T, D]; field_simp; ring))
  -- The three good elements.
  have gS : (ψ S1 : L) = 1 + ψ S := hs.map_one_add
  have gU : (ψ U1 : L) = 1 + ψ U := hu.map_one_add
  have gW : (ψ W1 : L) = 1 + ψ W := hw.map_one_add
  change (ψ T1 : L) = 1 + ψ T
  linear_combination gS + hW + (ψ T : L) * gW - hW1 + hU + (ψ S1 : L) * gU - hU1

/-- If `ψ (-1) = -1` and every `t ≠ 0, -1` is good, then `ψ` extended by `0 ↦ 0` is a ring
homomorphism. (Work package K3c-1 of the Kronecker programme, issue #35.) -/
theorem exists_ringHom_of_forall_isGood (hψ : ψ (-1) = -1)
    (h : ∀ t : K, t ≠ 0 → t ≠ -1 → IsGood ψ t) : ∃ τ : K →+* L, ∀ x : Kˣ, τ x = ψ x := by
  classical
  let τ : K → L := fun x ↦ if hx : x = 0 then 0 else ψ (Units.mk0 x hx)
  have τ_unit (x : Kˣ) : τ x = ψ x := by
    simp only [τ, x.ne_zero, dite_false]
    congr 2
    exact Units.ext rfl
  have τ_neg (x : Kˣ) : τ (-(x : K)) = -τ x := by
    have : -(x : K) = ((-1 * x : Kˣ) : K) := by simp
    rw [this, τ_unit, τ_unit, map_mul, hψ, Units.val_mul, Units.val_neg, Units.val_one,
      neg_one_mul]
  -- Additivity on units with non-zero sum.
  have τ_add (x y : Kˣ) (hxy : (x : K) + y ≠ 0) : τ ((x : K) + y) = τ x + τ y := by
    have hxy' : (y : K) / x ≠ -1 := by
      intro hyx
      apply hxy
      rw [div_eq_iff x.ne_zero, neg_one_mul] at hyx
      rw [hyx, add_neg_cancel]
    have hgood := h _ (div_ne_zero y.ne_zero x.ne_zero) hxy'
    have hsum : (x : K) + y = ((x * Units.mk0 (1 + (y : K) / x)
        (one_add_ne_zero_of_ne_neg_one hxy') : Kˣ) : K) := by
      simp only [Units.val_mul, Units.val_mk0]
      field_simp
    rw [hsum, τ_unit, τ_unit, τ_unit, map_mul, Units.val_mul,
      hgood.map_eq (z := y / x) (Units.val_mk0 _) (by simp)]
    simp only [map_div, Units.val_div_eq_div_val]
    field_simp
  refine ⟨{ toFun := τ, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    τ_unit⟩
  · simpa using τ_unit 1
  · intro x y
    by_cases hx : x = 0
    · simp [τ, hx]
    by_cases hy : y = 0
    · simp [τ, hy]
    have := τ_unit (Units.mk0 x hx * Units.mk0 y hy)
    simp only [Units.val_mul, Units.val_mk0, map_mul] at this
    rw [this, ← τ_unit, ← τ_unit, Units.val_mk0, Units.val_mk0]
  · simp [τ]
  · intro x y
    by_cases hx : x = 0
    · simp [τ, hx]
    by_cases hy : y = 0
    · simp [τ, hy]
    by_cases hxy : x + y = 0
    · have hyx : y = -((Units.mk0 x hx : Kˣ) : K) := by
        rw [Units.val_mk0]
        exact eq_neg_of_add_eq_zero_right hxy
      change τ (x + y) = τ x + τ y
      rw [hxy, hyx, τ_neg, Units.val_mk0, add_neg_cancel]
      simp [τ]
    · have := τ_add (Units.mk0 x hx) (Units.mk0 y hy) (by simpa using hxy)
      simpa using this

/-- **Lemma 2 (from generic additivity to a ring homomorphism).** If `ψ (-1) = -1` and, for every
`t ≠ 0, -1`, there is `s` such that `s`, `(t - s) / (1 + s)` and `-s / t` are good, then `ψ`
extended by `0 ↦ 0` is a ring homomorphism `K →+* L`. (Every `t ≠ 0, -1` is good by
`isGood_of_forall_exists`.) (Work package K3c-1 of the Kronecker programme, issue #35.) -/
theorem exists_ringHom_of_forall_exists (hψ : ψ (-1) = -1)
    (h : ∀ t : K, t ≠ 0 → t ≠ -1 →
      ∃ s : K, IsGood ψ s ∧ IsGood ψ ((t - s) / (1 + s)) ∧ IsGood ψ (-s / t)) :
    ∃ τ : K →+* L, ∀ x : Kˣ, τ x = ψ x :=
  exists_ringHom_of_forall_isGood ψ hψ fun _ ht0 ht1 ↦ isGood_of_forall_exists ψ hψ h ht0 ht1

end Lemma2

/-! ### Lemma 1 for `1 + t`, and the two lemmas combined -/

section Combined

variable {X Y : Type*} (ψ : Kˣ →* Lˣ) (vK : X → Valuation K ℤᵐ⁰) (vL : Y → Valuation L ℤᵐ⁰)
  (π : Y → X) (d : Y → ℕ)

/-- **Lemma 1 for `1 + t`.** Under the hypotheses (H1)–(H4) of `coe_map_one_sub_of_fibre` and
`ψ (-1) = -1`: if `t ≠ 0, -1` has a zero at some `π P₀` and `1 + t` has only simple zeros at the
points `π P`, then `t` is good. (Work package K3c-1 of the Kronecker programme, issue #35.) -/
theorem isGood_of_fibre (hd : ∀ P, 0 < d P)
    (hval : ∀ (P : Y) (x : Kˣ), vL P (ψ x) = vK (π P) x)
    (hfib : ∀ (P : Y) (x : Kˣ), vK (π P) x = 1 →
      (vL P ((ψ x : L) - 1) < 1 ↔ vK (π P) ((x : K) - 1) < 1))
    (hfin : ∀ y : Lˣ, HasFiniteMulSupport fun P ↦ vL P y)
    (hprod : ∀ y : Lˣ, ∏ᶠ P, vL P y ^ d P = 1)
    (hone : ∀ y : Lˣ, (∀ P, vL P y = 1) → ∀ P₀, vL P₀ ((y : L) - 1) < 1 → y = 1)
    (hψ : ψ (-1) = -1) {t : K} (ht0 : t ≠ 0) (ht1 : t ≠ -1) {P₀ : Y}
    (hzero : vK (π P₀) t < 1)
    (hsimple : ∀ P, vK (π P) (1 + t) < 1 → vK (π P) (1 + t) = exp (-1)) :
    IsGood ψ t := by
  have hf0 : -t ≠ 0 := neg_ne_zero.2 ht0
  have hf1 : -t ≠ 1 := fun h ↦ ht1 (by rw [← h, neg_neg])
  have h1 := coe_map_one_sub_of_fibre ψ vK vL π d hd hval hfib hfin hprod hone hf0 hf1
    (P₀ := P₀) (by rwa [Valuation.map_neg]) (by simpa only [sub_neg_eq_add] using hsimple)
  refine ⟨ht0, ht1, ?_⟩
  have hneg : Units.mk0 (-t) hf0 = -1 * Units.mk0 t ht0 := Units.ext (by simp)
  have hone_add : Units.mk0 (1 - -t) (sub_ne_zero.2 hf1.symm) =
      Units.mk0 (1 + t) (one_add_ne_zero_of_ne_neg_one ht1) := Units.ext (by simp)
  rw [hneg, hone_add, map_mul, hψ, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul,
    sub_neg_eq_add] at h1
  exact h1

/-- `t : K` is *admissible* (for `vK` and `π`): `t ≠ 0`, `t ≠ -1`, `t` has a zero at some point
`π P₀`, and `1 + t` has only simple zeros at the points `π P`. These are the conditions of
`isGood_of_fibre`. (Work package K3c-1 of the Kronecker programme, issue #35.) -/
def IsAdmissible (t : K) : Prop :=
  t ≠ 0 ∧ t ≠ -1 ∧ (∃ P₀, vK (π P₀) t < 1) ∧
    ∀ P, vK (π P) (1 + t) < 1 → vK (π P) (1 + t) = exp (-1)

/-- **Lemmas 1 and 2 combined.** Under the hypotheses (H1)–(H4) of `coe_map_one_sub_of_fibre` and
`ψ (-1) = -1`: if for every `t ≠ 0, -1` there is `s` such that `s`, `(t - s) / (1 + s)` and
`-s / t` are admissible, then `ψ` extended by `0 ↦ 0` is a ring homomorphism `K →+* L`.
(Work package K3c-1 of the Kronecker programme, issue #35.) -/
theorem exists_ringHom_of_fibre (hd : ∀ P, 0 < d P)
    (hval : ∀ (P : Y) (x : Kˣ), vL P (ψ x) = vK (π P) x)
    (hfib : ∀ (P : Y) (x : Kˣ), vK (π P) x = 1 →
      (vL P ((ψ x : L) - 1) < 1 ↔ vK (π P) ((x : K) - 1) < 1))
    (hfin : ∀ y : Lˣ, HasFiniteMulSupport fun P ↦ vL P y)
    (hprod : ∀ y : Lˣ, ∏ᶠ P, vL P y ^ d P = 1)
    (hone : ∀ y : Lˣ, (∀ P, vL P y = 1) → ∀ P₀, vL P₀ ((y : L) - 1) < 1 → y = 1)
    (hψ : ψ (-1) = -1)
    (h : ∀ t : K, t ≠ 0 → t ≠ -1 → ∃ s : K, IsAdmissible vK π s ∧
      IsAdmissible vK π ((t - s) / (1 + s)) ∧ IsAdmissible vK π (-s / t)) :
    ∃ τ : K →+* L, ∀ x : Kˣ, τ x = ψ x := by
  have good {r : K} (hr : IsAdmissible vK π r) : IsGood ψ r := by
    obtain ⟨hr0, hr1, ⟨P₀, hzero⟩, hsimple⟩ := hr
    exact isGood_of_fibre ψ vK vL π d hd hval hfib hfin hprod hone hψ hr0 hr1 hzero hsimple
  refine exists_ringHom_of_forall_exists ψ hψ fun t ht0 ht1 ↦ ?_
  obtain ⟨s, hs, hu, hw⟩ := h t ht0 ht1
  exact ⟨s, good hs, good hu, good hw⟩

end Combined

end Kronecker

end MilnorAlgDep
