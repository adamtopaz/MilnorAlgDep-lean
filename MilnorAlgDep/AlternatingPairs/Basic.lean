module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Alternating pairs: definitions

This file belongs to the port of the alternating pair theorem (A. Topaz, *Algebraic dependence
and Milnor K-theory*, arXiv:2211.14665, Theorem 3.1), **not** to the blueprint. It contains the
definitions shared by the files of `MilnorAlgDep/AlternatingPairs/`; see `README.md` there for the
plan.

* `IsAlternatingPair f g`: 2211.14665 §2.3, `f(x) g(y) = f(y) g(x)` whenever `x + y = 1`.
* `IsAlternating Λ Ψ`: for `Ψ : Kˣ → V`, `Ψ x` and `Ψ y` are linearly dependent whenever
  `x + y = 1` (all pairs of coordinates of `Ψ` are alternating).
* `IsNonrigid Ψ x`: `x ∉ T` and `1 + x ∉ T ∪ x T` for `T = ker Ψ` (1208.0583, §11).
* `IsPrimeField Λ`: every element of `Λ` is a quotient of two integers.
* `KeyClaim K Λ`: the conclusion of the Key Claim (1208.0583, Claim 11.2) for coefficients `Λ`.
* `toFun Ψ`: the extension of `Ψ : Kˣ → V` to `K` by `0` at `0`.

Homomorphisms out of `Kˣ` are bundled as `Additive Kˣ →+ V`.
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

variable {K Λ V : Type*} [Field K] [Field Λ] [AddCommGroup V] [Module Λ V]

/-- 2211.14665 §2.3: `f, g : Kˣ → Λ` are an *alternating pair* if `f(x) g(y) = f(y) g(x)` whenever
`x + y = 1`. -/
def IsAlternatingPair (f g : Additive Kˣ →+ Λ) : Prop :=
  ∀ x y : Kˣ, (x : K) + y = 1 → f (.ofMul x) * g (.ofMul y) = f (.ofMul y) * g (.ofMul x)

/-- A homomorphism `Ψ : Kˣ → V` into a `Λ`-vector space is *alternating* if `Ψ x` and `Ψ y` are
linearly dependent whenever `x + y = 1`. For `V = Λ × Λ` this says that the two coordinates are
an alternating pair (`isAlternating_prod_iff`); in general, that all pairs of coordinates of `Ψ`
are alternating. -/
def IsAlternating (Λ : Type*) [Field Λ] [Module Λ V] (Ψ : Additive Kˣ →+ V) : Prop :=
  ∀ x y : Kˣ, (x : K) + y = 1 → ¬ LinearIndependent Λ ![Ψ (.ofMul x), Ψ (.ofMul y)]

/-- `x` is *non-rigid* for `Ψ`: with `T = ker Ψ`, `x ∉ T` and `1 + x ∉ T ∪ x T`
(1208.0583, §11; Lean 3 `submodule.nonrig_condition`). -/
def IsNonrigid (Ψ : Additive Kˣ →+ V) (x : Kˣ) : Prop :=
  Ψ (.ofMul x) ≠ 0 ∧ ∀ y : Kˣ, (y : K) = 1 + x → Ψ (.ofMul y) ≠ 0 ∧ Ψ (.ofMul y) ≠ Ψ (.ofMul x)

/-- A *prime field*: every element is a quotient of two integers. Instances: `ℚ` and `ZMod p`. -/
class IsPrimeField (Λ : Type*) [Field Λ] : Prop where
  exists_eq_intCast_div : ∀ a : Λ, ∃ p q : ℤ, (q : Λ) ≠ 0 ∧ a = p / q

instance : IsPrimeField ℚ where
  exists_eq_intCast_div a := ⟨a.num, a.den, by simp, by simp [Rat.num_div_den]⟩

instance (p : ℕ) [Fact p.Prime] : IsPrimeField (ZMod p) where
  exists_eq_intCast_div a := ⟨a.val, 1, by simp, by simp⟩

/-- The conclusion of the **Key Claim** (1208.0583, Claim 11.2) for coefficients `Λ`: for every
alternating `ψ : Kˣ → Λ²` with `ψ(-1) = 0`, two non-rigid elements have linearly dependent
images. The main theorems take this as a hypothesis; it holds when `Λ` is a prime field
(`keyClaim_of_isPrimeField`), when `2 ≠ 0` in `Λ` and `Λ` is algebraic over its prime field
(`keyClaim_of_isAlgebraic`), and when `char K = p > 0` is invertible in `Λ` and `2 ≠ 0` in `Λ`
(`keyClaim_of_charP`). For `2 ≠ 0` it is equivalent to the map form
(`exists_valuationSubring_of_isAlternating`) for `Λ²`-valued maps, and it fails exactly when some
logarithmic derivation of a valuation with values in `Λ²` has residual rank `≥ 2`
(`keyClaim_iff_forall_not_residualRankTwo`; see the valuation-or-derivation theorem,
`notes/valuation-derivation.md`).

It is **false** for general coefficient fields (formalized: `not_keyClaim_of_algebraicIndependent`,
`not_keyClaim_fractionRing_mvPolynomial`): for `K = Λ = ℚ(s, t)` and the logarithmic derivatives
`ψ x = (∂ₛ x / x, ∂ₜ x / x)`, one has `ψ(-1) = 0`, `ψ` is alternating (`x + y = 1` gives
`ψ y = -(x / y) ψ x`), `s` and `t` are non-rigid, and `ψ s = (1/s, 0)`, `ψ t = (0, 1/t)` are
independent. The map form also fails for this `ψ`: a valuation ring `R ≠ K` with
`ψ(1 + 𝔪_R) = 0` would force `𝔪_R ⊆ ℚ`. -/
def KeyClaim (K Λ : Type*) [Field K] [Field Λ] : Prop :=
  ∀ ψ : Additive Kˣ →+ Λ × Λ, IsAlternating Λ ψ → ψ (.ofMul (-1)) = 0 →
    ∀ x y : Kˣ, IsNonrigid ψ x → IsNonrigid ψ y →
      ¬ LinearIndependent Λ ![ψ (.ofMul x), ψ (.ofMul y)]

/-! ### Two vectors in `Λ²` -/

/-- Two vectors of `Λ²` are linearly independent iff their determinant is non-zero. -/
theorem linearIndependent_pair_prod_iff (p q : Λ × Λ) :
    LinearIndependent Λ ![p, q] ↔ p.1 * q.2 - p.2 * q.1 ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h hdet
    by_cases hp : p = 0
    · exact one_ne_zero (h 1 0 (by simp [hp])).1
    by_cases h2 : q.2 = 0 ∧ p.2 = 0
    · have hp1 : p.1 ≠ 0 := fun c ↦ hp (Prod.ext c h2.2)
      have := (h q.1 (-p.1) (by
        ext
        · simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_add, Prod.fst_zero]
          ring
        · simp [h2.1, h2.2])).2
      exact hp1 (neg_eq_zero.1 this)
    · have := h q.2 (-p.2) (by
        ext
        · simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_add, Prod.fst_zero]
          linear_combination hdet
        · simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_add, Prod.snd_zero]
          ring)
      exact h2 ⟨this.1, neg_eq_zero.1 this.2⟩
  · intro hdet s t hst
    have h1 : s * p.1 + t * q.1 = 0 := by simpa using congrArg Prod.fst hst
    have h2 : s * p.2 + t * q.2 = 0 := by simpa using congrArg Prod.snd hst
    constructor
    · have : s * (p.1 * q.2 - p.2 * q.1) = 0 := by linear_combination q.2 * h1 - q.1 * h2
      exact (mul_eq_zero.1 this).resolve_right hdet
    · have : t * (p.1 * q.2 - p.2 * q.1) = 0 := by linear_combination p.1 * h2 - p.2 * h1
      exact (mul_eq_zero.1 this).resolve_right hdet

/-- For `V = Λ × Λ`, `IsAlternating` of `(f, g)` is `IsAlternatingPair f g`. -/
theorem isAlternating_prod_iff (f g : Additive Kˣ →+ Λ) :
    IsAlternating Λ (f.prod g) ↔ IsAlternatingPair f g := by
  simp only [IsAlternating, IsAlternatingPair, linearIndependent_pair_prod_iff,
    AddMonoidHom.prod_apply, not_not, sub_eq_zero]
  refine forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linear_combination h

/-! ### Elementary facts -/

/-- If `2 ≠ 0` in `Λ`, every homomorphism `Kˣ → V` kills `-1`. -/
theorem map_neg_one_eq_zero (h2 : (2 : Λ) ≠ 0) (Ψ : Additive Kˣ →+ V) :
    Ψ (.ofMul (-1)) = 0 := by
  have h : (2 : Λ) • Ψ (.ofMul (-1)) = 0 := by
    rw [two_smul, ← map_add, ← ofMul_mul, neg_one_mul, neg_neg, ofMul_one, map_zero]
  exact (smul_eq_zero.1 h).resolve_left h2

/-- A non-rigid `x` has `1 + x ≠ 0`, and `Ψ(1 + x) = A Ψ(x)` with `A ≠ 0, 1`. -/
theorem IsNonrigid.exists_smul {Ψ : Additive Kˣ →+ V} (hΨ : IsAlternating Λ Ψ)
    (hneg : Ψ (.ofMul (-1)) = 0) {x : Kˣ} (hx : IsNonrigid Ψ x) :
    ∃ y : Kˣ, (y : K) = 1 + x ∧ ∃ A : Λ, A ≠ 0 ∧ A ≠ 1 ∧ Ψ (.ofMul y) = A • Ψ (.ofMul x) := by
  have h1 : (1 : K) + x ≠ 0 := by
    intro h
    apply hx.1
    have : x = -1 := Units.ext (by simpa using (by linear_combination h : (x : K) = -1))
    rw [this, hneg]
  set y := Units.mk0 _ h1
  have hy : (y : K) = 1 + x := rfl
  refine ⟨y, hy, ?_⟩
  have hdep := hΨ (-x) y (by rw [hy, Units.val_neg]; ring)
  have hnx : Ψ (.ofMul (-x)) = Ψ (.ofMul x) := by
    rw [← neg_one_mul, ofMul_mul, map_add, hneg, zero_add]
  rw [hnx, LinearIndependent.pair_iff] at hdep
  push Not at hdep
  obtain ⟨s, t, hst, hne⟩ := hdep
  have ht : t ≠ 0 := by
    intro ht
    rw [ht, zero_smul, add_zero] at hst
    exact hx.1 ((smul_eq_zero.1 hst).resolve_left (hne · ht))
  have hyx : Ψ (.ofMul y) = (-s / t) • Ψ (.ofMul x) := by
    rw [div_eq_inv_mul, mul_smul, neg_smul, ← smul_neg, eq_inv_smul_iff₀ ht]
    linear_combination (norm := module) hst
  refine ⟨-s / t, fun h ↦ ?_, fun h ↦ ?_, hyx⟩
  · exact (hx.2 y hy).1 (by rw [hyx, h, zero_smul])
  · exact (hx.2 y hy).2 (by rw [hyx, h, one_smul])

/-! ### Extension by zero -/

open scoped Classical in
/-- The extension of `Ψ : Kˣ → V` to a function `K → V` with value `0` at `0`. -/
noncomputable def toFun (Ψ : Additive Kˣ →+ V) (x : K) : V :=
  if h : x = 0 then 0 else Ψ (.ofMul (Units.mk0 x h))

variable (Ψ : Additive Kˣ →+ V) {x y : K}

@[simp] lemma toFun_zero : toFun Ψ 0 = 0 := by simp [toFun]

lemma toFun_of_ne_zero (hx : x ≠ 0) : toFun Ψ x = Ψ (.ofMul (Units.mk0 x hx)) := by
  simp [toFun, hx]

@[simp] lemma toFun_coe (u : Kˣ) : toFun Ψ u = Ψ (.ofMul u) := by
  rw [toFun_of_ne_zero Ψ u.ne_zero, Units.mk0_val]

lemma toFun_mul (hx : x ≠ 0) (hy : y ≠ 0) : toFun Ψ (x * y) = toFun Ψ x + toFun Ψ y := by
  rw [toFun_of_ne_zero Ψ hx, toFun_of_ne_zero Ψ hy, toFun_of_ne_zero Ψ (mul_ne_zero hx hy),
    ← map_add, ← ofMul_mul]
  congr 2
  ext
  simp

@[simp] lemma toFun_one : toFun Ψ (1 : K) = 0 := by
  have := toFun_coe Ψ 1
  rw [Units.val_one] at this
  rw [this, ofMul_one, map_zero]

lemma toFun_inv (hx : x ≠ 0) : toFun Ψ x⁻¹ = -toFun Ψ x := by
  have := toFun_mul Ψ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, toFun_one] at this
  linear_combination (norm := module) -this

lemma toFun_div (hx : x ≠ 0) (hy : y ≠ 0) : toFun Ψ (x / y) = toFun Ψ x - toFun Ψ y := by
  rw [div_eq_mul_inv, toFun_mul Ψ hx (inv_ne_zero hy), toFun_inv Ψ hy, sub_eq_add_neg]

lemma toFun_neg (hneg : Ψ (.ofMul (-1)) = 0) (x : K) : toFun Ψ (-x) = toFun Ψ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [neg_zero]
  have h1 : toFun Ψ (-1 : K) = 0 := by
    have := toFun_coe Ψ (-1)
    rwa [Units.val_neg, Units.val_one, hneg] at this
  rw [← neg_one_mul, toFun_mul Ψ (neg_ne_zero.2 one_ne_zero) hx, h1, zero_add]

end MilnorAlgDep.AlternatingPairs
