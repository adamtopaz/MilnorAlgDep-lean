module

public import MilnorAlgDep.AlternatingPairs.Collinear
public import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Key Claim

This file belongs to the port of the alternating pair theorem (A. Topaz, *Algebraic dependence
and Milnor K-theory*, arXiv:2211.14665, Theorem 3.1), **not** to the blueprint. It formalizes
layer (C) of the proof, the Key Claim (A. Topaz, *Commuting-liftable subgroups of Galois groups
II*, arXiv:1208.0583, Claim 11.2; Lean 3 `bridge` and `bridge_char` in `src/bridge.lean`,
`src/bridge_char.lean` of `adamtopaz/lean-acl-pairs`): for an alternating `ψ : Kˣ → Λ²` with
`ψ(-1) = 0`, two non-rigid elements have linearly dependent images.

This is the only step of the proof where the coefficient field `Λ` matters. The normalization of
`Collinear.lean` gives `Φ (a + b u) ∈ Λ · (a(1-A) + bA, bA, 0)` for `b ≠ 0`, `a ≠ 0` in `Λ`
(up to the factor `1 - B`), while the first coordinate of `Φ` is always `1`:

* if `Λ` is a prime field, write `A = p / q`; then `(a, b) = (p, p - q)` gives
  `a(1-A) + bA = 0` with `bA ≠ 0`: contradiction (`Normalized.false_of_isPrimeField`);
* if `m ≠ 0` is an integer with `m = 0` in `K` and `m, m - 1 ≠ 0` in `Λ`, then
  `(m - 1) + m u = -1` in `K`, so `Φ = (1, 0, 0)`, but the second coordinate of the prediction is
  `mA(1-B) ≠ 0` (`Normalized.false_of_intCast_eq_zero`); for `char K = p` take `m = p` or `2p`.

## Main results

* `MilnorAlgDep.AlternatingPairs.keyClaim_of_forall_normalized`: the Key Claim follows from the
  non-existence of normalized data.
* `MilnorAlgDep.AlternatingPairs.keyClaim_of_isPrimeField`: `Λ` a prime field (`ℚ`, `ZMod p`).
* `MilnorAlgDep.AlternatingPairs.keyClaim_of_charP`: `char K = p > 0`, `p ≠ 0` and `2 ≠ 0` in `Λ`.
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

variable {K Λ : Type*} [Field K] [Field Λ]

namespace Normalized

variable {d : CollinearData K Λ} (n : Normalized d)
include n

/-- The Key Claim over a prime field (1208.0583, §11, end of the proof of Claim 11.2 for `n = 1`;
Lean 3 `bridge`). -/
theorem false_of_isPrimeField [IsPrimeField Λ] : False := by
  obtain ⟨p, q, hq, hA⟩ := IsPrimeField.exists_eq_intCast_div n.A
  have hp : (p : Λ) ≠ 0 := by
    intro h
    apply n.A_ne_zero
    rw [hA, h, zero_div]
  have hpq : p - q ≠ 0 := by
    intro h
    apply n.A_ne_one
    rw [hA, show p = q by omega, div_self hq]
  obtain ⟨α, hα⟩ := n.Q_of_ne_zero hpq hp
  have h0 := congrFun hα 0
  have hzero : (p : Λ) * (1 - n.A) * (1 - n.B) + ((p - q : ℤ) : Λ) * n.A * (1 - n.B) = 0 := by
    rw [hA]
    push_cast
    field_simp
    ring
  simp only [CollinearData.Φ_zero_apply, N, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
    Int.cast_zero, zero_mul, add_zero] at h0
  rw [hzero, mul_zero] at h0
  exact one_ne_zero h0

/-- The Key Claim when some integer `m ≠ 0` vanishes in `K` but `m` and `m - 1` do not vanish in
`Λ` (Lean 3 `bridge_char`, via `setup.main_theorem_char`). -/
theorem false_of_intCast_eq_zero {m : ℤ} (hm : m ≠ 0) (hmK : (m : K) = 0) (hmΛ : (m : Λ) ≠ 0)
    (hm1 : ((m - 1 : ℤ) : Λ) ≠ 0) : False := by
  obtain ⟨α, hα⟩ := n.Q_of_ne_zero hm hm1
  have ht : n.t (m - 1) m 0 = -1 := by
    simp only [t]
    push_cast
    rw [hmK]
    ring
  rw [ht, CollinearData.Φ, d.map_neg, d.map_one] at hα
  have h0 := congrFun hα 0
  have h1 := congrFun hα 1
  simp only [N, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    smul_eq_mul, Prod.fst_zero] at h0 h1
  have hα0 : α = 0 := by
    have := mul_ne_zero (mul_ne_zero hmΛ n.A_ne_zero) n.one_sub_B_ne_zero
    exact (mul_eq_zero.1 h1.symm).resolve_right this
  rw [hα0, zero_mul] at h0
  exact one_ne_zero h0

/-- The Key Claim when `char K = p > 0` and `p ≠ 0`, `2 ≠ 0` in `Λ`. -/
theorem false_of_charP (p : ℕ) [hp : Fact p.Prime] [CharP K p] (hpΛ : (p : Λ) ≠ 0)
    (h2 : (2 : Λ) ≠ 0) : False := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  by_cases h1 : (p : Λ) - 1 = 0
  · refine n.false_of_intCast_eq_zero (m := 2 * p) (mul_ne_zero two_ne_zero hp0) ?_ ?_ ?_
    · push_cast
      rw [CharP.cast_eq_zero, mul_zero]
    · push_cast
      rw [show (p : Λ) = 1 by linear_combination h1, mul_one]
      exact h2
    · push_cast
      rw [show (p : Λ) = 1 by linear_combination h1]
      norm_num
  · refine n.false_of_intCast_eq_zero (m := p) hp0 ?_ ?_ ?_
    · exact_mod_cast CharP.cast_eq_zero K p
    · exact_mod_cast hpΛ
    · push_cast
      exact h1

end Normalized

/-- The determinant identity for the change of coordinates in the proof of
`keyClaim_of_forall_normalized`. -/
private lemma det_coordChange (p q r s : Λ × Λ) (δ : Λ) (hδ : δ ≠ 0) :
    ((q.2 * r.1 - q.1 * r.2) / δ) * ((p.1 * s.2 - p.2 * s.1) / δ) -
      ((p.1 * r.2 - p.2 * r.1) / δ) * ((q.2 * s.1 - q.1 * s.2) / δ) =
    (p.1 * q.2 - p.2 * q.1) * (r.1 * s.2 - r.2 * s.1) / δ ^ 2 := by
  field_simp
  ring

/-- **The Key Claim follows from the non-existence of normalized data.** Given an alternating
`ψ : Kˣ → Λ²` with `ψ(-1) = 0` and non-rigid `x, y` with independent images, the linear change of
coordinates sending `ψ x, ψ y` to `(1,0), (0,1)` produces normalized data (Lean 3
`bridge.setup.make`). -/
theorem keyClaim_of_forall_normalized (H : ∀ d : CollinearData K Λ, Normalized d → False) :
    KeyClaim K Λ := by
  intro ψ hψ hneg x y hx hy hind
  obtain ⟨x₁, hx₁, A, hA0, hA1, hxA⟩ := hx.exists_smul hψ hneg
  obtain ⟨y₁, hy₁, B, hB0, hB1, hyB⟩ := hy.exists_smul hψ hneg
  set p := ψ (.ofMul x) with hp
  set q := ψ (.ofMul y) with hq
  set δ := p.1 * q.2 - p.2 * q.1 with hδ
  have hδ0 : δ ≠ 0 := (linearIndependent_pair_prod_iff p q).1 hind
  -- the change of coordinates
  let M : Λ × Λ → Λ × Λ := fun r ↦ ((q.2 * r.1 - q.1 * r.2) / δ, (p.1 * r.2 - p.2 * r.1) / δ)
  have M_zero : M 0 = 0 := by simp [M]
  have M_add (r s : Λ × Λ) : M (r + s) = M r + M s := by
    simp only [M, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    congr 1 <;> ring
  have M_smul (c : Λ) (r : Λ × Λ) : M (c • r) = c • M r := by
    simp only [M, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
    congr 1 <;> ring
  have Mp : M p = (1, 0) := by
    simp only [M]
    congr 1
    · rw [show q.2 * p.1 - q.1 * p.2 = δ by rw [hδ]; ring]
      exact div_self hδ0
    · rw [show p.1 * p.2 - p.2 * p.1 = 0 by ring, zero_div]
  have Mq : M q = (0, 1) := by
    simp only [M]
    congr 1
    · rw [show q.2 * q.1 - q.1 * q.2 = 0 by ring, zero_div]
    · exact div_self hδ0
  let d : CollinearData K Λ :=
    { ψ := fun t ↦ M (toFun ψ t)
      map_zero := by simp only [toFun_zero, M_zero]
      map_mul := fun a b ha hb ↦ by simp only [toFun_mul ψ ha hb, M_add]
      map_neg_one := by
        have := toFun_coe ψ (-1)
        rw [Units.val_neg, Units.val_one, hneg] at this
        simp only [this, M_zero]
      det_eq_zero := fun z hz0 hz1 ↦ by
        have hz1' : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
        have halt := hψ (Units.mk0 z hz0) (Units.mk0 (1 - z) hz1') (by simp)
        rw [linearIndependent_pair_prod_iff, not_not] at halt
        rw [toFun_of_ne_zero ψ hz0, toFun_of_ne_zero ψ hz1']
        have := det_coordChange p q (ψ (.ofMul (Units.mk0 z hz0)))
          (ψ (.ofMul (Units.mk0 (1 - z) hz1'))) δ hδ0
        rw [halt, mul_zero, zero_div, sub_eq_zero] at this
        simpa only [M] using this }
  refine H d
    { u := x
      v := y
      A := A
      B := B
      map_u := by simp only [d, toFun_coe, ← hp, Mp]
      map_v := by simp only [d, toFun_coe, ← hq, Mq]
      map_one_add_u := by
        simp only [d, ← hx₁, toFun_coe, hxA, M_smul, Mp, Prod.smul_mk, smul_eq_mul,
          mul_one, mul_zero]
      map_one_add_v := by
        simp only [d, ← hy₁, toFun_coe, hyB, M_smul, Mq, Prod.smul_mk, smul_eq_mul,
          mul_one, mul_zero]
      A_ne_zero := hA0
      A_ne_one := hA1
      B_ne_zero := hB0
      B_ne_one := hB1 }

/-- **The Key Claim over a prime field** (1208.0583, Claim 11.2 for `n = 1`; Lean 3 `bridge`). -/
theorem keyClaim_of_isPrimeField [IsPrimeField Λ] : KeyClaim K Λ :=
  keyClaim_of_forall_normalized fun _ n ↦ n.false_of_isPrimeField

/-- **The Key Claim in characteristic `p`** (Lean 3 `bridge_char`): if `char K = p > 0` and
`p ≠ 0`, `2 ≠ 0` in `Λ`, the Key Claim holds for any coefficient field `Λ`. -/
theorem keyClaim_of_charP (p : ℕ) [Fact p.Prime] [CharP K p] (hpΛ : (p : Λ) ≠ 0)
    (h2 : (2 : Λ) ≠ 0) : KeyClaim K Λ :=
  keyClaim_of_forall_normalized fun _ n ↦ n.false_of_charP p hpΛ h2

end MilnorAlgDep.AlternatingPairs
