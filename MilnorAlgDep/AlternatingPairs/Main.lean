module

public import MilnorAlgDep.AlternatingPairs.KeyClaim
public import MilnorAlgDep.AlternatingPairs.RigidElements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The alternating pair theorem: map form and pair form

This file belongs to the port of the alternating pair theorem, **not** to the blueprint. It
proves the map form of A. Topaz, *Algebraic dependence and Milnor K-theory*, arXiv:2211.14665,
Theorem 3.1 (it implies Theorem 3.1, see `Subspace.lean`), which is the analogue of Claim 11.1 of
A. Topaz, *Commuting-liftable subgroups of Galois groups II*, arXiv:1208.0583, for field
coefficients: for an alternating homomorphism `Ψ : Kˣ → V` into a vector space over a field `Λ`
with `2 ≠ 0` for which the Key Claim holds, there is a valuation ring `R` of `K` with
`Ψ(1 + 𝔪_R) = 0` and `Ψ(Rˣ)` contained in a line.

Proof (Lean 3: `src/recover.lean`, `main_theorem_mul_char_ne_two`): with `T = ker Ψ`, the Key
Claim puts the images of all non-rigid elements on a line `Λ ∙ w`
(`KeyClaim.exists_mem_span_of_isNonrigid`); then `(T, Ψ⁻¹(Λ ∙ w))` is a rigid pair, and
`Ψ⁻¹(Λ ∙ w)` is 2-saturated because `2 ≠ 0`, so the theorem of Arason–Elman–Jacob
(`RigidPair.exists_valuationSubring`) gives `R`. No duality and no topology are needed. The
converse (Lean 3 `src/main_converse.lean`) is a case distinction on the valuation of `x` when
`x + y = 1` (`principalUnitGroup_or_of_add_eq_one`).

## Main results

* `MilnorAlgDep.AlternatingPairs.exists_valuationSubring_of_isAlternating`: the map form.
* `MilnorAlgDep.AlternatingPairs.exists_valuationSubring_of_forall_isNonrigid_mem_span`: its
  second half, without the Key Claim (the rank-one case of the valuation-or-derivation theorem,
  `ValDer.lean`); `MilnorAlgDep.AlternatingPairs.IsNonrigid.mem_unitGroup`: non-rigid elements
  are units of every valuation ring whose principal units are killed.
* `MilnorAlgDep.AlternatingPairs.isAlternating_of_valuationSubring`: the converse.
* `MilnorAlgDep.AlternatingPairs.isAlternating_iff`
* `MilnorAlgDep.AlternatingPairs.IsAlternatingPair.exists_valuationSubring`,
  `MilnorAlgDep.AlternatingPairs.isAlternatingPair_iff`: the pair form.
* `..._rat` versions for `Λ = ℚ`.
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

variable {K Λ V : Type*} [Field K] [Field Λ] [AddCommGroup V] [Module Λ V]

/-! ### Linear algebra -/

/-- Two vectors on a common line are linearly dependent. -/
theorem not_linearIndependent_of_mem_span_singleton {a b w : V} (ha : a ∈ Λ ∙ w)
    (hb : b ∈ Λ ∙ w) : ¬ LinearIndependent Λ ![a, b] := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hb
  intro h
  have h0 := h.ne_zero 0
  simp only [Matrix.cons_val_zero, ne_eq, smul_eq_zero, not_or] at h0
  have := (LinearIndependent.pair_iff.1 h s (-r) (by
    rw [smul_smul, smul_smul, mul_comm s r, neg_mul, neg_smul, add_neg_cancel])).2
  exact h0.1 (neg_eq_zero.1 this)

/-- If `a ≠ 0` and `a, b` are linearly dependent, then `b ∈ Λ ∙ a`. -/
theorem mem_span_singleton_of_not_linearIndependent {a b : V} (ha : a ≠ 0)
    (h : ¬ LinearIndependent Λ ![a, b]) : b ∈ Λ ∙ a := by
  rw [LinearIndependent.pair_iff' ha] at h
  push Not at h
  obtain ⟨c, hc⟩ := h
  exact Submodule.mem_span_singleton.2 ⟨c, hc⟩

/-! ### The Key Claim for `V`-valued maps -/

/-- The Key Claim for maps into an arbitrary `Λ`-vector space `V`: two non-rigid elements have
linearly dependent images. Reduction to `Λ²` by a linear projection (Lean 3 `bridge`,
`bridge.setup`). -/
theorem KeyClaim.not_linearIndependent (hkey : KeyClaim K Λ) {Ψ : Additive Kˣ →+ V}
    (hΨ : IsAlternating Λ Ψ) (hneg : Ψ (.ofMul (-1)) = 0) {x y : Kˣ} (hx : IsNonrigid Ψ x)
    (hy : IsNonrigid Ψ y) : ¬ LinearIndependent Λ ![Ψ (.ofMul x), Ψ (.ofMul y)] := by
  intro hind
  -- a projection `g : V → Λ²` with `g (Ψ x) = (1, 0)`, `g (Ψ y) = (0, 1)`
  set f : Λ × Λ →ₗ[Λ] V := (LinearMap.toSpanSingleton Λ V (Ψ (.ofMul x))).coprod
    (LinearMap.toSpanSingleton Λ V (Ψ (.ofMul y))) with hf
  have hf_apply (a b : Λ) : f (a, b) = a • Ψ (.ofMul x) + b • Ψ (.ofMul y) := by
    simp [hf]
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ hab
    rw [hf_apply] at hab
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 hind a b hab
    rw [ha, hb, Prod.mk_zero_zero]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
  have hgx : g (Ψ (.ofMul x)) = (1, 0) := by
    have := congrArg (· (1, 0)) hg
    simpa [hf_apply] using this
  have hgy : g (Ψ (.ofMul y)) = (0, 1) := by
    have := congrArg (· (0, 1)) hg
    simpa [hf_apply] using this
  set ψ : Additive Kˣ →+ Λ × Λ := g.toAddMonoidHom.comp Ψ with hψ
  have hψ_apply (z : Kˣ) : ψ (.ofMul z) = g (Ψ (.ofMul z)) := rfl
  have hψalt : IsAlternating Λ ψ := by
    intro a b hab hlin
    apply hΨ a b hab
    refine LinearIndependent.of_comp g ?_
    convert hlin using 1
    funext i
    fin_cases i <;> rfl
  have hψneg : ψ (.ofMul (-1)) = 0 := by rw [hψ_apply, hneg, map_zero]
  have hnonrigid {z : Kˣ} (hz : IsNonrigid Ψ z) (e : Λ × Λ) (he : g (Ψ (.ofMul z)) = e)
      (he0 : e ≠ 0) : IsNonrigid ψ z := by
    obtain ⟨z₁, hz₁, A, hA0, hA1, hzA⟩ := hz.exists_smul hΨ hneg
    refine ⟨by rw [hψ_apply, he]; exact he0, fun w hw ↦ ?_⟩
    have hwz : w = z₁ := Units.ext (hw.trans hz₁.symm)
    rw [hwz, hψ_apply, hψ_apply, hzA, map_smul, he]
    refine ⟨smul_ne_zero hA0 he0, fun h ↦ hA1 ?_⟩
    have : (A - 1) • e = 0 := by rw [sub_smul, one_smul, h, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right he0)
  have := hkey ψ hψalt hψneg x y (hnonrigid hx _ hgx (by simp)) (hnonrigid hy _ hgy (by simp))
  rw [hψ_apply, hψ_apply, hgx, hgy, linearIndependent_pair_prod_iff] at this
  exact this (by norm_num)

/-- The Key Claim gives a line `Λ ∙ w` containing the images of all non-rigid elements. -/
theorem KeyClaim.exists_mem_span_of_isNonrigid (hkey : KeyClaim K Λ) {Ψ : Additive Kˣ →+ V}
    (hΨ : IsAlternating Λ Ψ) (hneg : Ψ (.ofMul (-1)) = 0) :
    ∃ w : V, ∀ x : Kˣ, IsNonrigid Ψ x → Ψ (.ofMul x) ∈ Λ ∙ w := by
  by_cases h : ∃ x₀ : Kˣ, IsNonrigid Ψ x₀
  · obtain ⟨x₀, hx₀⟩ := h
    exact ⟨Ψ (.ofMul x₀), fun x hx ↦ mem_span_singleton_of_not_linearIndependent hx₀.1
      (hkey.not_linearIndependent hΨ hneg hx₀ hx)⟩
  · push Not at h
    exact ⟨0, fun x hx ↦ absurd hx (h x)⟩

/-! ### The map form -/

/-- **The rank-one case of the valuation-or-derivation theorem** (the second half of the proof of
the map form, which uses neither the Key Claim nor alternation; `notes/valuation-derivation.md`
§7, case (I)): let `Λ` be a
field with `2 ≠ 0` and `Ψ : Kˣ → V` a homomorphism such that the images of all non-rigid elements
lie on one line `Λ ∙ w`. Then there is a valuation ring `R` of `K` such that `Ψ` kills the
principal units `1 + 𝔪_R` and maps the units `Rˣ` into `Λ ∙ w`. -/
theorem exists_valuationSubring_of_forall_isNonrigid_mem_span (h2 : (2 : Λ) ≠ 0)
    (Ψ : Additive Kˣ →+ V) (w : V) (hw : ∀ x : Kˣ, IsNonrigid Ψ x → Ψ (.ofMul x) ∈ Λ ∙ w) :
    ∃ R : ValuationSubring K, (∀ u ∈ R.principalUnitGroup, Ψ (.ofMul u) = 0) ∧
      ∀ u ∈ R.unitGroup, Ψ (.ofMul u) ∈ Λ ∙ w := by
  have hneg := map_neg_one_eq_zero h2 Ψ
  set T : Set K := {x | x ≠ 0 ∧ toFun Ψ x = 0}
  set H : Set K := {x | x ≠ 0 ∧ toFun Ψ x ∈ Λ ∙ w}
  have hT : IsMulSubgroup T :=
    { zero_notMem := fun h ↦ h.1 rfl
      one_mem := ⟨one_ne_zero, toFun_one Ψ⟩
      mul_mem := fun hx hy ↦ ⟨mul_ne_zero hx.1 hy.1, by
        rw [toFun_mul Ψ hx.1 hy.1, hx.2, hy.2, add_zero]⟩
      inv_mem := fun hx ↦ ⟨inv_ne_zero hx.1, by rw [toFun_inv Ψ hx.1, hx.2, neg_zero]⟩ }
  have hH : IsMulSubgroup H :=
    { zero_notMem := fun h ↦ h.1 rfl
      one_mem := ⟨one_ne_zero, by rw [toFun_one]; exact zero_mem _⟩
      mul_mem := fun hx hy ↦ ⟨mul_ne_zero hx.1 hy.1, by
        rw [toFun_mul Ψ hx.1 hy.1]; exact add_mem hx.2 hy.2⟩
      inv_mem := fun hx ↦ ⟨inv_ne_zero hx.1, by rw [toFun_inv Ψ hx.1]; exact neg_mem hx.2⟩ }
  have rp : RigidPair T H :=
    { isMulSubgroup_T := hT
      isMulSubgroup_H := hH
      subset := fun x hx ↦ ⟨hx.1, by rw [hx.2]; exact zero_mem _⟩
      neg_one_mem := ⟨neg_ne_zero.2 one_ne_zero, by rw [toFun_neg Ψ hneg, toFun_one]⟩
      rigid := fun x hx0 hxH ↦ by
        set u := Units.mk0 x hx0
        have hux : toFun Ψ x = Ψ (.ofMul u) := toFun_of_ne_zero Ψ hx0
        have hnr : ¬ IsNonrigid Ψ u := fun h ↦ hxH ⟨hx0, hux ▸ hw u h⟩
        have hu0 : Ψ (.ofMul u) ≠ 0 := fun h ↦ hxH ⟨hx0, by rw [hux, h]; exact zero_mem _⟩
        simp only [IsNonrigid, not_and, not_forall] at hnr
        obtain ⟨y, hy, hy'⟩ := hnr hu0
        have hy0 := y.ne_zero
        by_cases hΨy : Ψ (.ofMul y) = 0
        · left
          rw [Units.val_mk0] at hy
          exact ⟨hy ▸ hy0, by rw [← hy, toFun_coe, hΨy]⟩
        · right
          have hyu : Ψ (.ofMul y) = Ψ (.ofMul u) := by
            by_contra h
            exact hy' hΨy h
          rw [Units.val_mk0] at hy
          have e : 1 + x⁻¹ = (y : K) / x := by rw [hy]; field_simp; ring
          refine ⟨by rw [e]; exact div_ne_zero hy0 hx0, ?_⟩
          rw [e, toFun_div Ψ hy0 hx0, toFun_coe, hux, hyu, sub_self] }
  have hsat : ∀ x : K, x * x ∈ H → x ∈ H := by
    intro x hx
    have hx0 : x ≠ 0 := fun h ↦ hx.1 (by rw [h, mul_zero])
    refine ⟨hx0, ?_⟩
    have h2x : (2 : Λ) • toFun Ψ x ∈ Λ ∙ w := by
      rw [two_smul, ← toFun_mul Ψ hx0 hx0]
      exact hx.2
    have := Submodule.smul_mem _ (2 : Λ)⁻¹ h2x
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
  obtain ⟨R, hRU, hRP⟩ := rp.exists_valuationSubring hsat
  refine ⟨R, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have := (hRP x hx).2
    rwa [toFun_coe] at this
  · have := (hRU x hx).2
    rwa [toFun_coe] at this

/-- **The alternating pair theorem, map form** (2211.14665, Theorem 3.1; 1208.0583, Claim 11.1;
Lean 3 `main_theorem_mul`): let `Λ` be a field with `2 ≠ 0` for which the Key Claim holds (for
instance a prime field, `keyClaim_of_isPrimeField`), and `Ψ : Kˣ → V` a homomorphism into a
`Λ`-vector space such that `Ψ x`, `Ψ y` are linearly dependent whenever `x + y = 1`. Then there is
a valuation ring `R` of `K` such that `Ψ` kills the principal units `1 + 𝔪_R` and maps the units
`Rˣ` into a line `Λ ∙ w`. -/
theorem exists_valuationSubring_of_isAlternating (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ)
    {Ψ : Additive Kˣ →+ V} (hΨ : IsAlternating Λ Ψ) :
    ∃ R : ValuationSubring K, (∀ x ∈ R.principalUnitGroup, Ψ (.ofMul x) = 0) ∧
      ∃ w : V, ∀ x ∈ R.unitGroup, Ψ (.ofMul x) ∈ Λ ∙ w := by
  obtain ⟨w, hw⟩ := hkey.exists_mem_span_of_isNonrigid hΨ (map_neg_one_eq_zero h2 Ψ)
  obtain ⟨R, h1, hU⟩ := exists_valuationSubring_of_forall_isNonrigid_mem_span h2 Ψ w hw
  exact ⟨R, h1, w, hU⟩

/-- (L4) of the valuation-or-derivation theorem (`notes/valuation-derivation.md` §3): a non-rigid
element is a unit of every
valuation ring `R` such that `Ψ` kills the principal units `1 + 𝔪_R`. -/
theorem IsNonrigid.mem_unitGroup {Ψ : Additive Kˣ →+ V} {x : Kˣ} (hx : IsNonrigid Ψ x)
    (R : ValuationSubring K) (h1 : ∀ u ∈ R.principalUnitGroup, Ψ (.ofMul u) = 0) :
    x ∈ R.unitGroup := by
  rw [ValuationSubring.mem_unitGroup_iff]
  set v := R.valuation
  have hx0 : (x : K) ≠ 0 := x.ne_zero
  rcases lt_trichotomy (v x) 1 with hlt | heq | hgt
  · -- `1 + x` is a principal unit
    have h1x : (1 : K) + x ≠ 0 := by
      intro h
      have : v (x : K) = 1 := by
        rw [show (x : K) = -1 by linear_combination h, Valuation.map_neg, map_one]
      exact hlt.ne this
    have hp : Units.mk0 _ h1x ∈ R.principalUnitGroup := by
      rw [ValuationSubring.mem_principalUnitGroup_iff, Units.val_mk0, add_sub_cancel_left]
      exact hlt
    exact absurd (h1 _ hp) (hx.2 _ rfl).1
  · exact heq
  · -- `1 + x⁻¹` is a principal unit and `1 + x = x (1 + x⁻¹)`
    have hinv : v (x : K)⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hgt
    have h1x : (1 : K) + (x : K)⁻¹ ≠ 0 := by
      intro h
      have : v (x : K)⁻¹ = 1 := by
        rw [show (x : K)⁻¹ = -1 by linear_combination h, Valuation.map_neg, map_one]
      exact hinv.ne this
    have hp : Units.mk0 _ h1x ∈ R.principalUnitGroup := by
      rw [ValuationSubring.mem_principalUnitGroup_iff, Units.val_mk0, add_sub_cancel_left]
      exact hinv
    have hy : ((x * Units.mk0 _ h1x : Kˣ) : K) = 1 + x := by
      rw [Units.val_mul, Units.val_mk0, mul_add, mul_inv_cancel₀ hx0, mul_one, add_comm]
    have := (hx.2 _ hy).2
    rw [ofMul_mul, map_add, h1 _ hp, add_zero] at this
    exact absurd rfl this

/-! ### The converse -/

/-- If `x + y = 1` in `K`, then for every valuation ring `R`: `y ∈ 1 + 𝔪`, or `x ∈ 1 + 𝔪`, or
`(-x)⁻¹ y ∈ 1 + 𝔪`, or `x` and `y` are both units (the ultrametric case distinction behind the
"easy" direction of 2211.14665, Theorem 3.1, and Lemma 3.2). -/
theorem principalUnitGroup_or_of_add_eq_one (R : ValuationSubring K) {x y : Kˣ}
    (h : (x : K) + y = 1) :
    y ∈ R.principalUnitGroup ∨ x ∈ R.principalUnitGroup ∨ (-x)⁻¹ * y ∈ R.principalUnitGroup ∨
      (x ∈ R.unitGroup ∧ y ∈ R.unitGroup) := by
  simp only [ValuationSubring.mem_principalUnitGroup_iff, ValuationSubring.mem_unitGroup_iff]
  set v := R.valuation
  have hy : (y : K) = 1 - x := by linear_combination h
  by_cases hx1 : v x < 1
  · left
    rwa [hy, sub_sub_cancel_left, Valuation.map_neg]
  by_cases hy1 : v y < 1
  · right; left
    rwa [show (x : K) = 1 - y by linear_combination h, sub_sub_cancel_left, Valuation.map_neg]
  by_cases hx2 : 1 < v x
  · right; right; left
    have e : ((((-x)⁻¹ * y : Kˣ) : K) - 1) = -(x : K)⁻¹ := by
      push_cast
      rw [hy]
      field_simp
      ring
    rw [e, Valuation.map_neg, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hx2
  · right; right; right
    push Not at hx1 hy1 hx2
    have hvx : v x = 1 := le_antisymm hx2 hx1
    refine ⟨hvx, le_antisymm ?_ hy1⟩
    rw [hy]
    exact Valuation.map_sub_le _ (by rw [map_one]) hvx.le

/-- **The converse of the map form** (Lean 3 `valuation_implies_alternating`): if `Ψ(-1) = 0`,
`Ψ` kills `1 + 𝔪_R` and maps `Rˣ` into a line, then `Ψ` is alternating. -/
theorem isAlternating_of_valuationSubring {Ψ : Additive Kˣ →+ V} (hneg : Ψ (.ofMul (-1)) = 0)
    (R : ValuationSubring K) (h1 : ∀ x ∈ R.principalUnitGroup, Ψ (.ofMul x) = 0) (w : V)
    (hU : ∀ x ∈ R.unitGroup, Ψ (.ofMul x) ∈ Λ ∙ w) : IsAlternating Λ Ψ := by
  intro x y hxy hlin
  rcases principalUnitGroup_or_of_add_eq_one R hxy with h | h | h | ⟨hx, hy⟩
  · exact hlin.ne_zero 1 (by simpa using h1 y h)
  · exact hlin.ne_zero 0 (by simpa using h1 x h)
  · have e : Ψ (.ofMul y) = Ψ (.ofMul x) := by
      have := h1 _ h
      rw [ofMul_mul, map_add, ofMul_inv, map_neg, ← neg_one_mul, ofMul_mul, map_add, hneg,
        zero_add, neg_add_eq_zero] at this
      exact this.symm
    rw [e] at hlin
    exact not_linearIndependent_of_mem_span_singleton (Submodule.mem_span_singleton_self _)
      (Submodule.mem_span_singleton_self _) hlin
  · exact not_linearIndependent_of_mem_span_singleton (hU x hx) (hU y hy) hlin

/-- **The alternating pair theorem, map form, as an equivalence.** -/
theorem isAlternating_iff (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ) (Ψ : Additive Kˣ →+ V) :
    IsAlternating Λ Ψ ↔ ∃ R : ValuationSubring K,
      (∀ x ∈ R.principalUnitGroup, Ψ (.ofMul x) = 0) ∧
        ∃ w : V, ∀ x ∈ R.unitGroup, Ψ (.ofMul x) ∈ Λ ∙ w :=
  ⟨exists_valuationSubring_of_isAlternating h2 hkey, fun ⟨R, h1, w, hU⟩ ↦
    isAlternating_of_valuationSubring (map_neg_one_eq_zero h2 Ψ) R h1 w hU⟩

/-- The map form for `Λ = ℚ`. -/
theorem exists_valuationSubring_of_isAlternating_rat [Module ℚ V] {Ψ : Additive Kˣ →+ V}
    (hΨ : IsAlternating ℚ Ψ) :
    ∃ R : ValuationSubring K, (∀ x ∈ R.principalUnitGroup, Ψ (.ofMul x) = 0) ∧
      ∃ w : V, ∀ x ∈ R.unitGroup, Ψ (.ofMul x) ∈ ℚ ∙ w :=
  exists_valuationSubring_of_isAlternating (by norm_num) keyClaim_of_isPrimeField hΨ

/-! ### The pair form -/

/-- If `(f, g)` maps `Rˣ` into a line of `Λ²`, a non-trivial linear combination of `f, g` kills
`Rˣ`. -/
theorem exists_linear_combination_eq_zero {f g : Additive Kˣ →+ Λ} {R : ValuationSubring K}
    {w : Λ × Λ} (hU : ∀ x ∈ R.unitGroup, f.prod g (.ofMul x) ∈ Λ ∙ w) :
    ∃ a b : Λ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x ∈ R.unitGroup, a * f (.ofMul x) + b * g (.ofMul x) = 0 := by
  by_cases hw : w = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, fun x hx ↦ ?_⟩
    have := hU x hx
    rw [hw, Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
    simp only [AddMonoidHom.prod_apply, Prod.mk_eq_zero] at this
    rw [this.1, mul_zero, zero_mul, add_zero]
  · refine ⟨w.2, -w.1, ?_, fun x hx ↦ ?_⟩
    · by_contra hc
      push Not at hc
      exact hw (Prod.ext (neg_eq_zero.1 hc.2) hc.1)
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hU x hx)
      simp only [AddMonoidHom.prod_apply, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hc
      rw [← hc.1, ← hc.2]
      ring

/-- **The alternating pair theorem, pair form** (2211.14665, Theorem 3.1 for `D = ⟨f, g⟩`): if
`f, g : Kˣ → Λ` are an alternating pair (`Λ` with `2 ≠ 0` satisfying the Key Claim), there is a
valuation ring `R` of `K` such that `f` and `g` kill `1 + 𝔪_R` and a non-trivial linear
combination of `f` and `g` kills `Rˣ`. -/
theorem IsAlternatingPair.exists_valuationSubring (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ)
    {f g : Additive Kˣ →+ Λ} (h : IsAlternatingPair f g) :
    ∃ R : ValuationSubring K,
      (∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0 ∧ g (.ofMul x) = 0) ∧
      ∃ a b : Λ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x ∈ R.unitGroup, a * f (.ofMul x) + b * g (.ofMul x) = 0 := by
  obtain ⟨R, h1, w, hU⟩ :=
    exists_valuationSubring_of_isAlternating h2 hkey ((isAlternating_prod_iff f g).2 h)
  refine ⟨R, fun x hx ↦ ?_, exists_linear_combination_eq_zero hU⟩
  have := h1 x hx
  simp only [AddMonoidHom.prod_apply, Prod.mk_eq_zero] at this
  exact this

/-- **The alternating pair theorem, pair form, as an equivalence.** -/
theorem isAlternatingPair_iff (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ)
    (f g : Additive Kˣ →+ Λ) :
    IsAlternatingPair f g ↔ ∃ R : ValuationSubring K,
      (∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0 ∧ g (.ofMul x) = 0) ∧
      ∃ a b : Λ, (a ≠ 0 ∨ b ≠ 0) ∧
        ∀ x ∈ R.unitGroup, a * f (.ofMul x) + b * g (.ofMul x) = 0 := by
  refine ⟨IsAlternatingPair.exists_valuationSubring h2 hkey, fun ⟨R, h1, a, b, hab, hU⟩ ↦ ?_⟩
  rw [← isAlternating_prod_iff]
  refine isAlternating_of_valuationSubring (map_neg_one_eq_zero h2 _) R
    (fun x hx ↦ by simp [h1 x hx]) (-b, a) fun x hx ↦ ?_
  have e := hU x hx
  rw [Submodule.mem_span_singleton]
  rcases hab with ha | hb
  · refine ⟨g (.ofMul x) / a, ?_⟩
    simp only [AddMonoidHom.prod_apply, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    constructor
    · field_simp
      linear_combination -e
    · field_simp
  · refine ⟨-f (.ofMul x) / b, ?_⟩
    simp only [AddMonoidHom.prod_apply, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    constructor
    · field_simp
    · field_simp
      linear_combination -e

/-- The pair form for `Λ = ℚ` (2211.14665, Theorem 3.1 for a two-dimensional `D`). -/
theorem IsAlternatingPair.exists_valuationSubring_rat {f g : Additive Kˣ →+ ℚ}
    (h : IsAlternatingPair f g) :
    ∃ R : ValuationSubring K,
      (∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0 ∧ g (.ofMul x) = 0) ∧
      ∃ a b : ℚ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x ∈ R.unitGroup, a * f (.ofMul x) + b * g (.ofMul x) = 0 :=
  h.exists_valuationSubring (by norm_num) keyClaim_of_isPrimeField

end MilnorAlgDep.AlternatingPairs
