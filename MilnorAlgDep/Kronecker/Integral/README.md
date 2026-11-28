# Integral Kronecker theorem for curves: abstract core

Issue #35. Follows the written proof R5 ("Integral Milnor K-rings of function fields of curves
over fields algebraic over ℚ"), §§1–4, items E1–E16 of its formalization list §9.

**Status: E1, E3–E10, E12–E16 are proved, with no `sorry`.** (E2, E7, E11 and E17–E22 were not
part of this work package.)

## Files

| File | Content | R5 |
|---|---|---|
| `Defs.lean` | `CurveData`, `CurveData.C4`, `CurveData.C5`, `C5.c4`, `ord`, `oneUnits`, `tameUnit`, `IsTameCompatible`, its consequences `zpow_mem_oneUnits` and `smul_cls_eq` | §1.3, §9 |
| `Basic.lean` | constants congruent at a point are equal, product formula `∑ᶠ deg · ord = 0`, zeros and poles of non-constants, `exists_eq_one_sub_mul_one_sub`, `map_mem_of_oneUnits`, `eq_of_ord_eq_mul` | E1 |
| `TamePair.lean` | `tamePair` (`m = ord_P ∘ ψ`, `u = [ψ]`), `ord_map_eq_zero_of_isAlgebraic` | E3, 4.1(b) |
| `Constants.lean` | `eq_zero_of_div_pow_eq_one`, `InConst`, `InConst.one_sub`, `InConst.of_isAlgebraic`, `constSubfield`, `map_mem_iff_mem`, `map_mem_iff_mem_of_le` | E4–E6, Prop. 4.1 |
| `Local.lean` | `exists_ord_map_eq_mul`, `map_mem_oneUnits_of_ord_eq`, `LocalCorrespondence`, `exists_localCorrespondence` | E8–E10, Lemma 2.2 |
| `Signs.lean` | `LocalCorrespondence.finsum_zero_le_finsum_pole`, `LocalCorrespondence.r_eq_r` | E12–E13, Prop. 4.2 |
| `Global.lean` | `ext0`, `ext0_one_sub`, `ext0_sub_of_simple`, `ext0_sub_of_mem`, `ext0_add_of_mem`, `ext0_sub_of_notMem`, `LocalCorrespondence.exists_ringEquiv` | E14–E15, Lemmas 3.1–3.3, §3.4 |
| `Theorem.lean` | `exists_ringEquiv_of_map_mem_iff` (with (T1)), `exists_ringEquiv_of_isAlgebraic` | E16 |

## Changes relative to R5

* `CurveData` has two fields not in R5 §9: `nonempty` (without points `K = k`, and the theorem
  fails for `K = k`, `L = l`) and `not_algebraicIndependent` (`trdeg (K | k) ≤ 1`, needed by the
  places theorem in Lemma 2.2 (1)).
* E3: `u = [ψ (·)]` in `VOf (1 + 𝔪_P) = ℚ ⊗ (Lˣ ⧸ (1 + 𝔪_P))`, no uniformizer and no residue field.
* Prop. 4.2: the identity (i) is not used. With `a P = deg P · [F ≡ 1 at π P]`,
  `b P = deg P · [F ≡ 0 at π P]`, `s P = [r_P = -1]`, the inequality (ii) for `F` and `1 - F`
  gives `∑ a ≤ ∑ s b` and `∑ b ≤ ∑ s a`, so `∑ (1 - s)(a + b) ≤ 0`, false at `P₊`. Inequality
  (ii) itself (`finsum_zero_le_finsum_pole`) needs no reducedness.
* Lemma 3.3: `e'` is chosen so that both `t' - e'` and `t - e''` have only simple zeros (C3 for
  `t` and `t'`), rather than proving `t'^*(e') = t^*(e'')`.
* Theorem 2: only `k` needs to be algebraic over `ℚ` (Prop. 4.1 (d) is applied to `ψ` only), and
  only (C5) on `K` is used.

## What is next

* E17: curve data for `k(t)` (`RatFunc`), including (C2), (C3), (C5) and
  `not_algebraicIndependent`; this makes `exists_ringEquiv_of_isAlgebraic` unconditional in
  genus 0 (other agents).
* E2: tame compatibility of the degree-one part of a graded ring isomorphism of integral Milnor
  rings (needs the integral Milnor ring).
* E11 (Lemma 2.3, signs when all degrees are 1) is not needed: Prop. 4.2 covers it.
