module

public import MilnorAlgDep.Kronecker.TameValues
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The partial places are places

This file proves Blueprint Theorem 9.12 (Places), used for the integral theorem of Blueprint
Section 9, together with some complements which the blueprint does not need. It is also
Theorem 5.1 (`thm:places`) of the working notes `notes/kronecker.tex` (branch `kronecker`;
"Steinberg-compatible homomorphisms: notes towards Kronecker dimension two"). The steps (1)–(6)
cited below are those of the proof of Blueprint Theorem 9.12.

Let `P = (m, u)` be a `MilnorAlgDep.TamePair` for `k ⊆ K` of characteristic `0`. Put
* `S = {z ≠ 0 | m z ≠ 0, m (1 + z) = 0}` (small elements, `TamePair.S`),
* `L = {z ≠ 0 | m z ≠ 0, m (1 + z) = m z}` (large elements, `TamePair.L`; the set `B` of the
  blueprint),
* `N = {z ≠ 0 | m z = 0}` (neutral elements, `TamePair.N`),
* `U = {t ∈ N | t S ⊆ S}` (`TamePair.U`).

The trichotomy of Blueprint Lemma 9.10 (`MilnorAlgDep.TamePair.rationalValues`) gives (R):
`m z ≠ 0 → m (1 + z) ∈ {0, m z}`, so `Kˣ = S ⊔ L ⊔ N`, and `L = S⁻¹`, `kˣ S = S`
(Blueprint Corollary 9.11, steps (1)–(3)). From these facts alone, `S ∪ U ∪ {0}` is a valuation
ring of `K` containing `k`, whose units lie in `ker m` (Blueprint Theorem 9.12 (a),
`TamePair.valuationSubring`); hence `m` factors through its valuation. This holds in every
transcendence degree. The argument is the torsion-free case of the rigid-element theorem of
Arason–Elman–Jacob (J. Kr. Arason, R. Elman, B. Jacob, *Rigid elements, valuations, and realization
of Witt rings*, J. Algebra 110 (1987), Theorem 2.16), with `T = ker m`; here triviality on `k` comes
from `kˣ S = S`.

If no two elements of `K` are algebraically independent over `k` (for example if
`trdeg(K | k) ≤ 1`), then `m` has constant sign on `S`, so for `m ≠ 0` the function `w = ε m`
(`ε = ±1`) is a `ℚ`-valued valuation of `K` trivial on `k` (Blueprint Theorem 9.12 (b)).
Complements not needed in the blueprint: the trichotomy of Blueprint Lemma 9.10 is the place of
`w`: `x` is a pole iff `w x < 0`, has the value `e` iff `w (x - e) > 0`, and is generic otherwise;
values are additive and multiplicative; and `u` vanishes on `1 + 𝔪`.

## Main results

* `MilnorAlgDep.TamePair.m_one_add_eq_zero_or_eq`, `MilnorAlgDep.TamePair.hasValue_zero_iff`,
  `MilnorAlgDep.TamePair.isPole_iff_mem_L`, `MilnorAlgDep.TamePair.inv_mem_L_of_mem_S`,
  `MilnorAlgDep.TamePair.const_mul_mem_S`: Blueprint Corollary 9.11 and steps (1)–(3) of the
  proof of Blueprint Theorem 9.12, and the relation with the rational values.
* `MilnorAlgDep.TamePair.mul_mem_S`, `MilnorAlgDep.TamePair.mul_one_add_mem_S`,
  `MilnorAlgDep.TamePair.m_one_add_add_of_mem_S`: steps (4), (5), (6).
* `MilnorAlgDep.TamePair.valuationSubring`: Blueprint Theorem 9.12 (a), with
  `mem_valuationSubring_of_mem`, `m_eq_zero_of_valuation_eq_one`,
  `m_one_add_eq_zero_of_valuation_lt_one`, `mem_S_iff`, `valuationSubring_eq_top_iff`.
* `MilnorAlgDep.TamePair.m_eq_of_valuation_eq`,
  `MilnorAlgDep.TamePair.existsUnique_valueGroup_hom`: `m` factors through the valuation.
* `MilnorAlgDep.TamePair.m_pos_iff_of_mem_S`: sign consistency (proof of Blueprint
  Theorem 9.12 (b)).
* `MilnorAlgDep.TamePair.exists_sign`, `MilnorAlgDep.TamePair.min_le_m_add`,
  `MilnorAlgDep.TamePair.isPole_iff_neg`, `MilnorAlgDep.TamePair.hasValue_iff_pos`,
  `MilnorAlgDep.TamePair.generic_iff`: Blueprint Theorem 9.12 (b), and the place of `w`.
* `MilnorAlgDep.TamePair.HasValue.add`, `MilnorAlgDep.TamePair.HasValue.mul` and the variants for
  sums and products in `k`: values are additive and multiplicative.
* `MilnorAlgDep.TamePair.u_one_add_of_mem_S`,
  `MilnorAlgDep.TamePair.u_one_add_of_valuation_lt_one`, `MilnorAlgDep.TamePair.u_eq_of_unit`:
  `u` vanishes on `1 + S`, and on `1 + 𝔪` when no two elements are algebraically independent,
  so it factors through the residue field on units.

Not formalized: discreteness of the valuation for finitely generated `K`, a formula for `u` on
units through the residue field and its converse, examples and a classification.
-/

@[expose] public section

namespace MilnorAlgDep

namespace TamePair

variable {K : Type*} [Field K] {k : Subfield K} {A : Type*} [AddCommGroup A] [Module ℚ A]
variable (P : TamePair K k A) {a c e e' s t x y z : K}

/-! ### Small, large and neutral elements -/

/-- The *small* elements (the set `S` of Blueprint Theorem 9.12) `z ≠ 0` with `m z ≠ 0` and
`m (1 + z) = 0` ("positive valuation and seen by `m`"). -/
def S : Set K := {z | z ≠ 0 ∧ P.m z ≠ 0 ∧ P.m (1 + z) = 0}

/-- The *large* elements (the set `B` of the proof of Blueprint Theorem 9.12) `z ≠ 0` with `m z ≠ 0`
and `m (1 + z) = m z` ("negative valuation"). -/
def L : Set K := {z | z ≠ 0 ∧ P.m z ≠ 0 ∧ P.m (1 + z) = P.m z}

/-- The *neutral* elements, `ker m ∖ {0}` (the set `N` of Blueprint Theorem 9.12). -/
def N : Set K := {z | z ≠ 0 ∧ P.m z = 0}

/-- The neutral elements `t` with `t S ⊆ S` (the set `U` of Blueprint Theorem 9.12). -/
def U : Set K := {t | t ∈ P.N ∧ ∀ s ∈ P.S, t * s ∈ P.S}

variable {P}

lemma m_pow (hx : x ≠ 0) (n : ℕ) : P.m (x ^ n) = n * P.m x := by
  induction n with
  | zero => simp [P.m_one]
  | succ n ih =>
    rw [pow_succ, P.m_mul _ _ (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

lemma notMem_of_m_ne_zero (hz : z ≠ 0) (hm : P.m z ≠ 0) : z ∉ k := fun h ↦
  hm (P.m_eq_zero_of_mem z h hz)

lemma notMem_of_mem_S (hz : z ∈ P.S) : z ∉ k := notMem_of_m_ne_zero hz.1 hz.2.1

lemma notMem_of_mem_L (hz : z ∈ P.L) : z ∉ k := notMem_of_m_ne_zero hz.1 hz.2.1

lemma mul_one_add_div_eq (hx : x ≠ 0) : x * (1 + y / x) = x + y := by
  field_simp

lemma one_add_div_eq (hx : x ≠ 0) : 1 + y / x = (x + y) / x := by
  field_simp

omit [Module ℚ A] in
lemma ne_zero_of_notMem (hz : z ∉ k) : z ≠ 0 := fun h ↦ hz (h ▸ zero_mem k)

omit [Module ℚ A] in
lemma one_add_ne_zero_of_notMem (hz : z ∉ k) : 1 + z ≠ 0 := by
  intro h
  apply hz
  rw [show z = -1 by linear_combination h]
  exact neg_mem (one_mem k)

omit [Module ℚ A] in
lemma one_sub_ne_zero_of_notMem (hz : z ∉ k) : 1 - z ≠ 0 := by
  intro h
  apply hz
  rw [show z = 1 by linear_combination -h]
  exact one_mem k

lemma not_mem_L_of_mem_S (hz : z ∈ P.S) : z ∉ P.L := fun h ↦
  hz.2.1 (h.2.2.symm.trans hz.2.2)

lemma not_mem_N_of_mem_S (hz : z ∈ P.S) : z ∉ P.N := fun h ↦ hz.2.1 h.2

lemma not_mem_N_of_mem_L (hz : z ∈ P.L) : z ∉ P.N := fun h ↦ hz.2.1 h.2

lemma not_mem_U_of_mem_S (hz : z ∈ P.S) : z ∉ P.U := fun h ↦ hz.2.1 h.1.2

lemma not_mem_U_of_mem_L (hz : z ∈ P.L) : z ∉ P.U := fun h ↦ hz.2.1 h.1.2

/-- Step (2) of the proof of Blueprint Theorem 9.12: `S⁻¹ ⊆ L`. -/
lemma inv_mem_L_of_mem_S (hz : z ∈ P.S) : z⁻¹ ∈ P.L := by
  have hz0 := hz.1
  have h1z := one_add_ne_zero_of_notMem (notMem_of_mem_S hz)
  refine ⟨inv_ne_zero hz0, by rw [P.m_inv hz0, neg_ne_zero]; exact hz.2.1, ?_⟩
  rw [show 1 + z⁻¹ = (1 + z) / z by field_simp; ring, P.m_div h1z hz0, hz.2.2, zero_sub,
    P.m_inv hz0]

/-- Step (2) of the proof of Blueprint Theorem 9.12: `L⁻¹ ⊆ S`. -/
lemma inv_mem_S_of_mem_L (hz : z ∈ P.L) : z⁻¹ ∈ P.S := by
  have hz0 := hz.1
  have h1z := one_add_ne_zero_of_notMem (notMem_of_mem_L hz)
  refine ⟨inv_ne_zero hz0, by rw [P.m_inv hz0, neg_ne_zero]; exact hz.2.1, ?_⟩
  rw [show 1 + z⁻¹ = (1 + z) / z by field_simp; ring, P.m_div h1z hz0, hz.2.2, sub_self]

/-- In any transcendence degree, `u (1 + z) = 0` for `z ∈ S` (not needed in the blueprint). This is
hypothesis (ii) for `-z`. -/
theorem u_one_add_of_mem_S (hz : z ∈ P.S) : P.u (1 + z) = 0 := by
  have hz0 := hz.1
  have hzk := notMem_of_mem_S hz
  have h1 : -z ≠ 1 := fun h ↦ hzk (by
    rw [show z = -1 by linear_combination -h]
    exact neg_mem (one_mem k))
  have h := P.m_one_sub_smul_u (-z) (neg_ne_zero.2 hz0) h1
  rw [sub_neg_eq_add, hz.2.2, zero_smul, P.m_neg hz0, eq_comm, smul_eq_zero] at h
  exact h.resolve_left hz.2.1

/-! ### Blueprint Corollary 9.11 and steps (1)–(3) of the proof of Theorem 9.12 -/

variable [CharZero K]

/-- Blueprint Corollary 9.11, first statement (property (R)): if `m z ≠ 0` then
`m (1 + z) ∈ {0, m z}`. -/
theorem m_one_add_eq_zero_or_eq (hm : P.m z ≠ 0) : P.m (1 + z) = 0 ∨ P.m (1 + z) = P.m z := by
  have h := m_one_sub_const_mul_eq_zero_or_eq (P := P) hm (neg_mem (one_mem k))
    (neg_ne_zero.2 one_ne_zero)
  rwa [neg_one_mul, sub_neg_eq_add] at h

/-- Step (1) of the proof of Blueprint Theorem 9.12: an element with `m z ≠ 0` is small or large. -/
theorem mem_S_or_mem_L (hz : z ≠ 0) (hm : P.m z ≠ 0) : z ∈ P.S ∨ z ∈ P.L :=
  (m_one_add_eq_zero_or_eq hm).imp (fun h ↦ ⟨hz, hm, h⟩) (fun h ↦ ⟨hz, hm, h⟩)

/-- Step (1) of the proof of Blueprint Theorem 9.12: `Kˣ = S ⊔ L ⊔ N` (disjointness:
`not_mem_L_of_mem_S`, `not_mem_N_of_mem_S`, `not_mem_N_of_mem_L`). -/
theorem mem_S_or_mem_L_or_mem_N (hz : z ≠ 0) : z ∈ P.S ∨ z ∈ P.L ∨ z ∈ P.N := by
  by_cases hm : P.m z = 0
  · exact Or.inr (Or.inr ⟨hz, hm⟩)
  · exact (mem_S_or_mem_L hz hm).elim Or.inl fun h ↦ Or.inr (Or.inl h)

/-- Relation with the rational values of Blueprint Lemma 9.10: for `x ∉ k`, `x(P) = 0` if and only
if `x ∈ S`. -/
theorem hasValue_zero_iff (hx : x ∉ k) : P.HasValue x 0 ↔ x ∈ P.S := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ zero_mem k)
  have hneg1 : (-1 : K) ∈ k := neg_mem (one_mem k)
  have hm1 : P.m (1 + x) = P.m (x - -1) := by rw [sub_neg_eq_add, add_comm]
  constructor
  · intro h
    refine ⟨hx0, by simpa using h.m_ne_zero, ?_⟩
    rw [hm1]
    exact h.m_sub_eq_zero hneg1 (by norm_num)
  · intro h
    rcases P.generic_or_hasValue_or_isPole hx with hG | ⟨e₀, hV⟩ | hP
    · exact absurd (by simpa using hG 0 (zero_mem k)) h.2.1
    · have he₀ : e₀ = 0 := by
        by_contra hne
        exact h.2.1 (by simpa using hV.m_sub_eq_zero (zero_mem k) (Ne.symm hne))
      exact he₀ ▸ hV
    · exact absurd ((hP.m_sub hneg1).symm.trans (hm1.symm.trans h.2.2)) h.2.1

/-- Relation with the rational values of Blueprint Lemma 9.10: for `x ∉ k`, `x(P) = ∞` if and only
if `x ∈ L`. -/
theorem isPole_iff_mem_L (hx : x ∉ k) : P.IsPole x ↔ x ∈ P.L := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ zero_mem k)
  have hneg1 : (-1 : K) ∈ k := neg_mem (one_mem k)
  have hm1 : P.m (1 + x) = P.m (x - -1) := by rw [sub_neg_eq_add, add_comm]
  constructor
  · intro h
    exact ⟨hx0, h.1, by rw [hm1]; exact h.m_sub hneg1⟩
  · intro h
    rcases P.generic_or_hasValue_or_isPole hx with hG | ⟨e₀, hV⟩ | hP
    · exact absurd (by simpa using hG 0 (zero_mem k)) h.2.1
    · have he₀ : e₀ = 0 := by
        by_contra hne
        exact h.2.1 (by simpa using hV.m_sub_eq_zero (zero_mem k) (Ne.symm hne))
      subst he₀
      exact absurd (h.2.2.symm.trans (hm1.trans (hV.m_sub_eq_zero hneg1 (by norm_num)))) h.2.1
    · exact hP

/-- Relation with the rational values of Blueprint Lemma 9.10: for `x ∉ k` and `e ∈ k`, `x(P) = e`
if and only if `x - e ∈ S`. -/
theorem hasValue_iff_sub_mem_S (hx : x ∉ k) (he : e ∈ k) : P.HasValue x e ↔ x - e ∈ P.S := by
  have h := hasValue_affine_iff (P := P) (e₀ := e) hx (one_mem k) one_ne_zero (neg_mem he)
  rw [one_mul, one_mul, add_neg_cancel, ← sub_eq_add_neg] at h
  rw [← h, hasValue_zero_iff]
  exact fun h' ↦ hx (by simpa using add_mem h' he)

/-- Relation with the rational values of Blueprint Lemma 9.10: for `x ∉ k`, `x(P) ∈ kˣ ∪ {∗}` if and
only if `x ∈ N`. -/
theorem mem_N_iff (hx : x ∉ k) : x ∈ P.N ↔ P.Generic x ∨ ∃ e, e ≠ 0 ∧ P.HasValue x e := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ zero_mem k)
  constructor
  · intro h
    rcases P.generic_or_hasValue_or_isPole hx with hG | ⟨e₀, hV⟩ | hP
    · exact Or.inl hG
    · refine Or.inr ⟨e₀, fun he₀ ↦ ?_, hV⟩
      subst he₀
      exact hV.m_ne_zero (by simpa using h.2)
    · exact absurd h.2 hP.1
  · rintro (hG | ⟨e, he, hV⟩)
    · exact ⟨hx0, by simpa using hG 0 (zero_mem k)⟩
    · exact ⟨hx0, hV.m_eq_zero he⟩

/-- Step (3) of the proof of Blueprint Theorem 9.12 (Blueprint Corollary 9.11, second statement):
`kˣ S = S`. -/
theorem const_mul_mem_S (hc : c ∈ k) (hc0 : c ≠ 0) (hz : z ∈ P.S) : c * z ∈ P.S := by
  have hzk := notMem_of_mem_S hz
  have h := (hasValue_affine_iff (P := P) (e₀ := 0) (d := 0) hzk hc hc0 (zero_mem k)).2
    ((hasValue_zero_iff hzk).2 hz)
  rw [mul_zero, add_zero, add_zero] at h
  refine (hasValue_zero_iff fun h' ↦ hzk ?_).1 h
  have := div_mem h' hc
  rwa [mul_div_cancel_left₀ z hc0] at this

/-- Step (3) of the proof of Blueprint Theorem 9.12: `-S = S`. -/
theorem neg_mem_S (hz : z ∈ P.S) : -z ∈ P.S := by
  simpa using const_mul_mem_S (neg_mem (one_mem k)) (neg_ne_zero.2 one_ne_zero) hz

/-- Step (3) of the proof of Blueprint Theorem 9.12: `-L = L`. -/
theorem neg_mem_L (hz : z ∈ P.L) : -z ∈ P.L := by
  rcases mem_S_or_mem_L (neg_ne_zero.2 hz.1) (by rw [P.m_neg hz.1]; exact hz.2.1) with h | h
  · exact absurd hz (not_mem_L_of_mem_S (by simpa using neg_mem_S h))
  · exact h

lemma m_one_sub_of_mem_S (hz : z ∈ P.S) : P.m (1 - z) = 0 := by
  simpa [sub_eq_add_neg] using (neg_mem_S hz).2.2

lemma m_one_sub_of_mem_L (hz : z ∈ P.L) : P.m (1 - z) = P.m z := by
  have := (neg_mem_L hz).2.2
  rwa [← sub_eq_add_neg, P.m_neg hz.1] at this

/-! ### Steps (4)–(6) of the proof of Blueprint Theorem 9.12 -/

/-- Step (4) of the proof of Blueprint Theorem 9.12 (products): if `x, y ∈ S` and `m (x y) ≠ 0`,
then `x y ∈ S`. -/
theorem mul_mem_S (hx : x ∈ P.S) (hy : y ∈ P.S) (hxy : P.m (x * y) ≠ 0) : x * y ∈ P.S := by
  have hx0 := hx.1
  have hy0 := hy.1
  have h1x := one_sub_ne_zero_of_notMem (notMem_of_mem_S hx)
  have h1y := one_sub_ne_zero_of_notMem (notMem_of_mem_S hy)
  have hxy0 : x * y ≠ 0 := mul_ne_zero hx0 hy0
  have hmw : P.m (x * (1 - y) / (1 - x)) = P.m x := by
    rw [P.m_div (mul_ne_zero hx0 h1y) h1x, P.m_mul _ _ hx0 h1y, m_one_sub_of_mem_S hy,
      m_one_sub_of_mem_S hx, add_zero, sub_zero]
  have hdec : 1 - x * y = (1 - x) * (1 + x * (1 - y) / (1 - x)) := by
    field_simp
    ring
  have h1w : 1 + x * (1 - y) / (1 - x) ≠ 0 := by
    intro h
    rw [h, mul_zero, sub_eq_zero] at hdec
    exact hxy (by rw [← hdec, P.m_one])
  have h1xy : P.m (1 - x * y) = P.m (1 + x * (1 - y) / (1 - x)) := by
    rw [hdec, P.m_mul _ _ h1x h1w, m_one_sub_of_mem_S hx, zero_add]
  rcases mem_S_or_mem_L hxy0 hxy with h | h
  · exact h
  exfalso
  have hL := m_one_sub_of_mem_L h
  rw [P.m_mul _ _ hx0 hy0] at hxy hL
  rcases m_one_add_eq_zero_or_eq (by rw [hmw]; exact hx.2.1 :
      P.m (x * (1 - y) / (1 - x)) ≠ 0) with h' | h'
  · rw [h1xy, h'] at hL
    exact hxy hL.symm
  · rw [h1xy, h', hmw] at hL
    exact hy.2.1 (by linarith)

/-- Step (4) of the proof of Blueprint Theorem 9.12: `x ^ 2 ∈ S` for `x ∈ S`. -/
theorem mul_self_mem_S (hx : x ∈ P.S) : x * x ∈ P.S :=
  mul_mem_S hx hx (by
    rw [P.m_mul _ _ hx.1 hx.1]
    intro h
    exact hx.2.1 (by linarith))

/-- Step (5) of the proof of Blueprint Theorem 9.12, first case: if `x, s ∈ S` and `m x + m s ≠ 0`,
then `x (1 + s) ∈ S`. -/
theorem mul_one_add_mem_S_of_add_ne_zero (hx : x ∈ P.S) (hs : s ∈ P.S)
    (hxs : P.m x + P.m s ≠ 0) : x * (1 + s) ∈ P.S := by
  have hx0 := hx.1
  have hs0 := hs.1
  have h1x := one_sub_ne_zero_of_notMem (notMem_of_mem_S hx)
  have h1s := one_add_ne_zero_of_notMem (notMem_of_mem_S hs)
  have hy0 : x * (1 + s) ≠ 0 := mul_ne_zero hx0 h1s
  have hmy : P.m (x * (1 + s)) = P.m x := by rw [P.m_mul _ _ hx0 h1s, hs.2.2, add_zero]
  have hxs0 : -(x * s) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hx0 hs0)
  have hmw : P.m (-(x * s) / (1 - x)) = P.m x + P.m s := by
    rw [P.m_div hxs0 h1x, P.m_neg (mul_ne_zero hx0 hs0), P.m_mul _ _ hx0 hs0,
      m_one_sub_of_mem_S hx, sub_zero]
  have hdec : 1 - x * (1 + s) = (1 - x) * (1 + -(x * s) / (1 - x)) := by
    field_simp
    ring
  have h1w : 1 + -(x * s) / (1 - x) ≠ 0 := by
    intro h
    rw [h, mul_zero, sub_eq_zero] at hdec
    exact hx.2.1 (by rw [← hmy, ← hdec, P.m_one])
  have h1y : P.m (1 - x * (1 + s)) = P.m (1 + -(x * s) / (1 - x)) := by
    rw [hdec, P.m_mul _ _ h1x h1w, m_one_sub_of_mem_S hx, zero_add]
  rcases mem_S_or_mem_L hy0 (by rw [hmy]; exact hx.2.1) with h | h
  · exact h
  exfalso
  have hL := m_one_sub_of_mem_L h
  rw [hmy, h1y] at hL
  rcases m_one_add_eq_zero_or_eq (by rw [hmw]; exact hxs :
      P.m (-(x * s) / (1 - x)) ≠ 0) with h' | h'
  · rw [h'] at hL
    exact hx.2.1 hL.symm
  · rw [h', hmw] at hL
    exact hs.2.1 (by linarith)

/-- Step (5) of the proof of Blueprint Theorem 9.12: if `x, s ∈ S`, then `x (1 + s) ∈ S`. In the
case `m x + m s = 0` the tie is broken by passing to `x ^ 2` and `(1 + s) ^ 2 - 1`. -/
theorem mul_one_add_mem_S (hx : x ∈ P.S) (hs : s ∈ P.S) : x * (1 + s) ∈ P.S := by
  by_cases hxs : P.m x + P.m s = 0
  swap
  · exact mul_one_add_mem_S_of_add_ne_zero hx hs hxs
  have hx0 := hx.1
  have hs0 := hs.1
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h2k : (2 : K) ∈ k := by exact_mod_cast natCast_mem k 2
  have hh : (2 : K)⁻¹ ∈ k := inv_mem h2k
  have hs2 : (2 : K)⁻¹ * s ∈ P.S := const_mul_mem_S hh (inv_ne_zero h2) hs
  have hms2 : P.m ((2 : K)⁻¹ * s) = P.m s := P.m_const_mul hh (inv_ne_zero h2) hs0
  have hss : s * (1 + (2 : K)⁻¹ * s) ∈ P.S :=
    mul_one_add_mem_S_of_add_ne_zero hs hs2 (by
      rw [hms2]
      intro h
      exact hs.2.1 (by linarith))
  have hs₂ : 2 * (s * (1 + (2 : K)⁻¹ * s)) ∈ P.S := const_mul_mem_S h2k h2 hss
  have hms₂ : P.m (2 * (s * (1 + (2 : K)⁻¹ * s))) = P.m s := by
    rw [P.m_const_mul h2k h2 hss.1,
      P.m_mul _ _ hs0 (one_add_ne_zero_of_notMem (notMem_of_mem_S hs2)), hs2.2.2, add_zero]
  have hy2 : x * x * (1 + 2 * (s * (1 + (2 : K)⁻¹ * s))) ∈ P.S :=
    mul_one_add_mem_S_of_add_ne_zero (mul_self_mem_S hx) hs₂ (by
      rw [P.m_mul _ _ hx0 hx0, hms₂]
      intro h
      exact hx.2.1 (by linarith))
  have hy2' : x * (1 + s) * (x * (1 + s)) ∈ P.S := by
    convert hy2 using 1
    field_simp
    ring
  have h1s := one_add_ne_zero_of_notMem (notMem_of_mem_S hs)
  have hy0 : x * (1 + s) ≠ 0 := mul_ne_zero hx0 h1s
  have hmy : P.m (x * (1 + s)) = P.m x := by rw [P.m_mul _ _ hx0 h1s, hs.2.2, add_zero]
  rcases mem_S_or_mem_L hy0 (by rw [hmy]; exact hx.2.1) with h | h
  · exact h
  exfalso
  have hii := mul_self_mem_S (inv_mem_S_of_mem_L h)
  have := inv_mem_L_of_mem_S hii
  rw [← mul_inv, inv_inv] at this
  exact not_mem_L_of_mem_S hy2' this

omit [CharZero K] in
/-- In step (6) of the proof of Blueprint Theorem 9.12: if `y ∈ S`, then `(1 + y)⁻¹ = 1 + y'` with
`y' = -y / (1 + y) ∈ S`. -/
theorem neg_div_one_add_mem_S (hy : y ∈ P.S) : -y / (1 + y) ∈ P.S := by
  have hy0 := hy.1
  have h1y := one_add_ne_zero_of_notMem (notMem_of_mem_S hy)
  refine ⟨div_ne_zero (neg_ne_zero.2 hy0) h1y, ?_, ?_⟩
  · rw [P.m_div (neg_ne_zero.2 hy0) h1y, P.m_neg hy0, hy.2.2, sub_zero]
    exact hy.2.1
  · rw [show 1 + -y / (1 + y) = (1 + y)⁻¹ by field_simp; ring, P.m_inv h1y, hy.2.2, neg_zero]

/-- Step (6) of the proof of Blueprint Theorem 9.12: if `x, y ∈ S`, then `m (1 + x + y) = 0` (and
`1 + x + y ≠ 0`). -/
theorem m_one_add_add_of_mem_S (hx : x ∈ P.S) (hy : y ∈ P.S) :
    1 + x + y ≠ 0 ∧ P.m (1 + x + y) = 0 := by
  have h1y := one_add_ne_zero_of_notMem (notMem_of_mem_S hy)
  have hxy' : x * (1 + -y / (1 + y)) ∈ P.S := mul_one_add_mem_S hx (neg_div_one_add_mem_S hy)
  have h2 : 1 + x * (1 + -y / (1 + y)) ≠ 0 := one_add_ne_zero_of_notMem (notMem_of_mem_S hxy')
  have hdec : 1 + x + y = (1 + y) * (1 + x * (1 + -y / (1 + y))) := by
    field_simp
    ring
  rw [hdec]
  exact ⟨mul_ne_zero h1y h2, by rw [P.m_mul _ _ h1y h2, hy.2.2, hxy'.2.2, add_zero]⟩

/-- Step (6) of the proof of Blueprint Theorem 9.12: the sum of two small elements is not large. -/
theorem add_notMem_L (hx : x ∈ P.S) (hy : y ∈ P.S) : x + y ∉ P.L := fun h ↦
  h.2.1 (by rw [← h.2.2, ← add_assoc]; exact (m_one_add_add_of_mem_S hx hy).2)

/-! ### Blueprint Theorem 9.12 (a): the valuation ring -/

lemma one_mem_U : (1 : K) ∈ P.U :=
  ⟨⟨one_ne_zero, P.m_one⟩, fun s hs ↦ by rwa [one_mul]⟩

/-- Proof of Blueprint Theorem 9.12 (a): `kˣ ⊆ U`. -/
lemma const_mem_U (hc : c ∈ k) (hc0 : c ≠ 0) : c ∈ P.U :=
  ⟨⟨hc0, P.m_eq_zero_of_mem c hc hc0⟩, fun _ hs ↦ const_mul_mem_S hc hc0 hs⟩

/-- Proof of Blueprint Theorem 9.12 (a): `1 + S ⊆ U`. -/
lemma one_add_mem_U (hs : s ∈ P.S) : 1 + s ∈ P.U :=
  ⟨⟨one_add_ne_zero_of_notMem (notMem_of_mem_S hs), hs.2.2⟩, fun t ht ↦ by
    rw [mul_comm]
    exact mul_one_add_mem_S ht hs⟩

omit [CharZero K] in
lemma mul_mem_U (ht : t ∈ P.U) (ht' : s ∈ P.U) : t * s ∈ P.U :=
  ⟨⟨mul_ne_zero ht.1.1 ht'.1.1, by rw [P.m_mul _ _ ht.1.1 ht'.1.1, ht.1.2, ht'.1.2, add_zero]⟩,
    fun z hz ↦ by
      rw [mul_assoc]
      exact ht.2 _ (ht'.2 z hz)⟩

/-- Proof of Blueprint Theorem 9.12 (a): if `x, y ∈ S` and `m (x y) = 0`, then `x y ∈ U`. -/
lemma mul_mem_U_of_mem_S (hx : x ∈ P.S) (hy : y ∈ P.S) (hxy : P.m (x * y) = 0) :
    x * y ∈ P.U := by
  have hx0 := hx.1
  have hy0 := hy.1
  refine ⟨⟨mul_ne_zero hx0 hy0, hxy⟩, fun z hz ↦ ?_⟩
  rw [P.m_mul _ _ hx0 hy0] at hxy
  have hz0 := hz.1
  by_cases hyz : P.m y + P.m z = 0
  · have h1 := mul_mem_S hx hz (by
      rw [P.m_mul _ _ hx0 hz0]
      intro h
      exact hx.2.1 (by linarith))
    have := mul_mem_S h1 hy (by
      rw [P.m_mul _ _ (mul_ne_zero hx0 hz0) hy0, P.m_mul _ _ hx0 hz0]
      intro h
      exact hz.2.1 (by linarith))
    rwa [mul_right_comm] at this
  · have h1 := mul_mem_S hy hz (by rwa [P.m_mul _ _ hy0 hz0])
    have := mul_mem_S hx h1 (by
      rw [P.m_mul _ _ hx0 (mul_ne_zero hy0 hz0), P.m_mul _ _ hy0 hz0]
      intro h
      exact hz.2.1 (by linarith))
    rwa [← mul_assoc] at this

lemma exists_mul_mem_L_of_notMem_U (ht : t ∈ P.N) (htU : t ∉ P.U) :
    ∃ y ∈ P.S, t * y ∈ P.L := by
  obtain ⟨y, hy, hty⟩ : ∃ y ∈ P.S, t * y ∉ P.S := by
    by_contra h
    push Not at h
    exact htU ⟨ht, h⟩
  have hmty : P.m (t * y) = P.m y := by rw [P.m_mul _ _ ht.1 hy.1, ht.2, zero_add]
  exact ⟨y, hy, (mem_S_or_mem_L (mul_ne_zero ht.1 hy.1) (by rw [hmty]; exact hy.2.1)).resolve_left
    hty⟩

/-- Proof of Blueprint Theorem 9.12 (a): if `t ∈ N ∖ U`, then `t⁻¹ ∈ U`. -/
lemma inv_mem_U_of_notMem_U (ht : t ∈ P.N) (htU : t ∉ P.U) : t⁻¹ ∈ P.U := by
  have ht0 := ht.1
  obtain ⟨y, hy, hL⟩ := exists_mul_mem_L_of_notMem_U ht htU
  have hy0 := hy.1
  have hw := inv_mem_S_of_mem_L hL
  have hmw : P.m (t * y)⁻¹ = -P.m y := by
    rw [P.m_inv (mul_ne_zero ht0 hy0), P.m_mul _ _ ht0 hy0, ht.2, zero_add]
  refine ⟨⟨inv_ne_zero ht0, by rw [P.m_inv ht0, ht.2, neg_zero]⟩, fun z hz ↦ ?_⟩
  have hz0 := hz.1
  by_cases hyz : P.m y + P.m z = 0
  · have h1 := mul_mem_S hw hz (by
      rw [P.m_mul _ _ hw.1 hz0, hmw]
      intro h
      exact hy.2.1 (by linarith))
    rw [show t⁻¹ * z = (t * y)⁻¹ * z * y by field_simp]
    exact mul_mem_S h1 hy (by
      rw [P.m_mul _ _ h1.1 hy0, P.m_mul _ _ hw.1 hz0, hmw]
      intro h
      exact hz.2.1 (by linarith))
  · have h1 := mul_mem_S hy hz (by rwa [P.m_mul _ _ hy0 hz0])
    rw [show t⁻¹ * z = (t * y)⁻¹ * (y * z) by field_simp]
    exact mul_mem_S hw h1 (by
      rw [P.m_mul _ _ hw.1 h1.1, P.m_mul _ _ hy0 hz0, hmw]
      intro h
      exact hz.2.1 (by linarith))

variable (P) in
/-- The carrier `S ∪ U ∪ {0}` of the valuation ring of Blueprint Theorem 9.12. -/
def Ocarrier : Set K := {x | x ∈ P.S ∨ x ∈ P.U ∨ x = 0}

/-- Proof of Blueprint Theorem 9.12 (a): `1 + U ⊆ S ∪ U ∪ {0}`. -/
lemma one_add_mem_Ocarrier_of_mem_U (ha : a ∈ P.U) : 1 + a ∈ P.Ocarrier := by
  have ha0 := ha.1.1
  by_cases h0 : 1 + a = 0
  · exact Or.inr (Or.inr h0)
  by_cases hm : P.m (1 + a) = 0
  · by_cases hU : 1 + a ∈ P.U
    · exact Or.inr (Or.inl hU)
    exfalso
    obtain ⟨y, hy, hL⟩ := exists_mul_mem_L_of_notMem_U ⟨h0, hm⟩ hU
    rw [add_mul, one_mul] at hL
    exact add_notMem_L hy (ha.2 y hy) hL
  · rcases mem_S_or_mem_L h0 hm with h | h
    · exact Or.inl h
    exfalso
    have := (neg_mem_S (inv_mem_S_of_mem_L h)).2.2
    rw [show 1 + -(1 + a)⁻¹ = a / (1 + a) by field_simp; ring, P.m_div ha0 h0, ha.1.2,
      zero_sub, neg_eq_zero] at this
    exact hm this

lemma mul_mem_Ocarrier (hx : x ∈ P.Ocarrier) (hy : y ∈ P.Ocarrier) : x * y ∈ P.Ocarrier := by
  rcases hx with hx | hx | rfl
  · rcases hy with hy | hy | rfl
    · by_cases hxy : P.m (x * y) = 0
      · exact Or.inr (Or.inl (mul_mem_U_of_mem_S hx hy hxy))
      · exact Or.inl (mul_mem_S hx hy hxy)
    · exact Or.inl (by rw [mul_comm]; exact hy.2 x hx)
    · exact Or.inr (Or.inr (mul_zero x))
  · rcases hy with hy | hy | rfl
    · exact Or.inl (hx.2 y hy)
    · exact Or.inr (Or.inl (mul_mem_U hx hy))
    · exact Or.inr (Or.inr (mul_zero x))
  · exact Or.inr (Or.inr (zero_mul y))

lemma mem_or_inv_mem_Ocarrier (t : K) : t ∈ P.Ocarrier ∨ t⁻¹ ∈ P.Ocarrier := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact Or.inl (Or.inr (Or.inr rfl))
  rcases mem_S_or_mem_L_or_mem_N (P := P) ht0 with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl (inv_mem_S_of_mem_L h))
  · by_cases hU : t ∈ P.U
    · exact Or.inl (Or.inr (Or.inl hU))
    · exact Or.inr (Or.inr (Or.inl (inv_mem_U_of_notMem_U h hU)))

lemma one_add_mem_Ocarrier (ha : a ∈ P.Ocarrier) : 1 + a ∈ P.Ocarrier := by
  rcases ha with ha | ha | rfl
  · exact Or.inr (Or.inl (one_add_mem_U ha))
  · exact one_add_mem_Ocarrier_of_mem_U ha
  · exact Or.inr (Or.inl (by rw [add_zero]; exact one_mem_U))

lemma add_mem_Ocarrier (hx : x ∈ P.Ocarrier) (hy : y ∈ P.Ocarrier) : x + y ∈ P.Ocarrier := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rwa [zero_add]
  rcases eq_or_ne y 0 with rfl | hy0
  · rwa [add_zero]
  rcases mem_or_inv_mem_Ocarrier (P := P) (y / x) with h | h
  · rw [← mul_one_add_div_eq hx0]
    exact mul_mem_Ocarrier hx (one_add_mem_Ocarrier h)
  · rw [inv_div] at h
    rw [add_comm, ← mul_one_add_div_eq hy0]
    exact mul_mem_Ocarrier hy (one_add_mem_Ocarrier h)

variable (P) in
/-- **Blueprint Theorem 9.12 (a)** (Places): `S ∪ U ∪ {0}` is a valuation ring of `K`. It contains
`k` (`mem_valuationSubring_of_mem`), its units lie in `ker m` (`m_eq_zero_of_valuation_eq_one`),
`1 + 𝔪 ⊆ ker m` (`m_one_add_eq_zero_of_valuation_lt_one`), `S` is the set of non-zero elements
of its maximal ideal on which `m ≠ 0` (`mem_S_iff`), and it is all of `K` if and only if
`m = 0` (`valuationSubring_eq_top_iff`). This is the torsion-free case of the rigid-element
theorem of Arason–Elman–Jacob, for `T = ker m`. -/
def valuationSubring : ValuationSubring K where
  carrier := P.Ocarrier
  mul_mem' := mul_mem_Ocarrier
  one_mem' := Or.inr (Or.inl one_mem_U)
  add_mem' := add_mem_Ocarrier
  zero_mem' := Or.inr (Or.inr rfl)
  neg_mem' {x} hx := by
    have := mul_mem_Ocarrier (Or.inr (Or.inl (const_mem_U (P := P) (neg_mem (one_mem k))
      (neg_ne_zero.2 one_ne_zero)))) hx
    rwa [neg_one_mul] at this
  mem_or_inv_mem' := mem_or_inv_mem_Ocarrier

lemma mem_valuationSubring : x ∈ P.valuationSubring ↔ x ∈ P.S ∨ x ∈ P.U ∨ x = 0 := Iff.rfl

lemma notMem_valuationSubring_of_mem_L (hz : z ∈ P.L) : z ∉ P.valuationSubring := by
  rintro (h | h | h)
  · exact not_mem_L_of_mem_S h hz
  · exact not_mem_U_of_mem_L hz h
  · exact hz.1 h

omit [CharZero K] in
lemma valuation_eq_one_of_mem_of_inv_mem {R : ValuationSubring K} (hx0 : x ≠ 0) (hx : x ∈ R)
    (hx' : x⁻¹ ∈ R) : R.valuation x = 1 :=
  (R.valuation_eq_one_iff ⟨x, hx⟩).1
    (IsUnit.of_mul_eq_one ⟨x⁻¹, hx'⟩ (Subtype.ext (mul_inv_cancel₀ hx0)))

/-- Blueprint Theorem 9.12 (a): `k ⊆ S ∪ U ∪ {0}`. -/
theorem mem_valuationSubring_of_mem (hc : c ∈ k) : c ∈ P.valuationSubring := by
  rcases eq_or_ne c 0 with rfl | hc0
  · exact P.valuationSubring.zero_mem
  · exact Or.inr (Or.inl (const_mem_U hc hc0))

/-- Blueprint Theorem 9.12 (a): `k ⊆ S ∪ U ∪ {0}`, as subrings. -/
theorem subring_le_valuationSubring : k.toSubring ≤ P.valuationSubring.toSubring :=
  fun _ hc ↦ mem_valuationSubring_of_mem hc

/-- The valuation is trivial on `k` (from Blueprint Theorem 9.12 (a)). -/
theorem valuation_eq_one_of_mem (hc : c ∈ k) (hc0 : c ≠ 0) :
    P.valuationSubring.valuation c = 1 :=
  valuation_eq_one_of_mem_of_inv_mem hc0 (mem_valuationSubring_of_mem hc)
    (mem_valuationSubring_of_mem (inv_mem hc))

/-- Blueprint Theorem 9.12 (a): the units of the valuation ring lie in `ker m`. -/
theorem m_eq_zero_of_valuation_eq_one (h : P.valuationSubring.valuation x = 1) : P.m x = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at h
  have hinv : x⁻¹ ∈ P.valuationSubring :=
    P.valuationSubring.mem_of_valuation_le_one _ (by rw [map_inv₀, h, inv_one])
  rcases mem_valuationSubring.1 (P.valuationSubring.mem_of_valuation_le_one _ h.le) with
    hS | hU | h0
  · exact absurd hinv (notMem_valuationSubring_of_mem_L (inv_mem_L_of_mem_S hS))
  · exact hU.1.2
  · exact absurd h0 hx0

/-- Proof of Blueprint Theorem 9.12 (a): small elements lie in the maximal ideal. -/
theorem valuation_lt_one_of_mem_S (hz : z ∈ P.S) : P.valuationSubring.valuation z < 1 :=
  lt_of_le_of_ne ((P.valuationSubring.valuation_le_one_iff z).2 (Or.inl hz))
    fun h ↦ hz.2.1 (m_eq_zero_of_valuation_eq_one h)

/-- `1 + 𝔪 ⊆ ker m` (from Blueprint Theorem 9.12 (a)). -/
theorem m_one_add_eq_zero_of_valuation_lt_one (hz : P.valuationSubring.valuation z < 1) :
    P.m (1 + z) = 0 := by
  apply m_eq_zero_of_valuation_eq_one
  rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]

/-- Proof of Blueprint Theorem 9.12: `S` is the set of non-zero elements `z` of the maximal ideal
with `m z ≠ 0`. -/
theorem mem_S_iff : z ∈ P.S ↔ z ≠ 0 ∧ P.valuationSubring.valuation z < 1 ∧ P.m z ≠ 0 := by
  refine ⟨fun hz ↦ ⟨hz.1, valuation_lt_one_of_mem_S hz, hz.2.1⟩, fun ⟨hz0, hv, hm⟩ ↦ ?_⟩
  rcases mem_S_or_mem_L hz0 hm with h | h
  · exact h
  · exact absurd ((P.valuationSubring.valuation_le_one_iff z).1 hv.le)
      (notMem_valuationSubring_of_mem_L h)

/-- Blueprint Theorem 9.12 (a): the valuation ring is all of `K` if and only if `m = 0`. -/
theorem valuationSubring_eq_top_iff : P.valuationSubring = ⊤ ↔ ∀ x, x ≠ 0 → P.m x = 0 := by
  constructor
  · intro h x hx0
    by_contra hm
    have htop (y : K) : y ∈ P.valuationSubring := by
      rw [h]
      exact ValuationSubring.mem_top y
    rcases mem_S_or_mem_L hx0 hm with hS | hL
    · exact notMem_valuationSubring_of_mem_L (inv_mem_L_of_mem_S hS) (htop _)
    · exact notMem_valuationSubring_of_mem_L hL (htop _)
  · intro h
    refine top_unique fun x _ ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · exact P.valuationSubring.zero_mem
    · exact Or.inr (Or.inl ⟨⟨hx0, h x hx0⟩, fun s hs ↦ absurd (h s hs.1) hs.2.1⟩)

/-! ### `m` factors through the valuation -/

/-- `m` factors through the valuation of `S ∪ U ∪ {0}` (used in the proof of Blueprint Theorem 9.12
(b)): elements with the same value have the same `m`. -/
theorem m_eq_of_valuation_eq (hx : x ≠ 0) (hy : y ≠ 0)
    (h : P.valuationSubring.valuation x = P.valuationSubring.valuation y) : P.m x = P.m y := by
  have hv : P.valuationSubring.valuation (x / y) = 1 := by
    rw [map_div₀, h, div_self ((Valuation.ne_zero_iff _).2 hy)]
  have := m_eq_zero_of_valuation_eq_one hv
  rwa [P.m_div hx hy, sub_eq_zero] at this

/-- `m = χ ∘ v` for a unique homomorphism `χ` from the value group of the
valuation ring `S ∪ U ∪ {0}` to `ℚ` (written multiplicatively). -/
theorem existsUnique_valueGroup_hom :
    ∃! χ : P.valuationSubring.ValueGroupˣ →* Multiplicative ℚ, ∀ x (hx : x ≠ 0),
      χ (Units.mk0 (P.valuationSubring.valuation x) ((Valuation.ne_zero_iff _).2 hx)) =
        Multiplicative.ofAdd (P.m x) := by
  classical
  set v := P.valuationSubring.valuation
  let pre : P.valuationSubring.ValueGroup → K :=
    Function.surjInv P.valuationSubring.valuation_surjective
  have hpre (γ) : v (pre γ) = γ := Function.surjInv_eq _ γ
  have hpre0 (γ : P.valuationSubring.ValueGroupˣ) : pre γ ≠ 0 := fun h ↦
    γ.ne_zero (by rw [← hpre γ, h, map_zero])
  refine ⟨{ toFun := fun γ ↦ Multiplicative.ofAdd (P.m (pre γ))
            map_one' := ?_
            map_mul' := fun γ δ ↦ ?_ }, ?_, ?_⟩
  · rw [m_eq_zero_of_valuation_eq_one (by rw [hpre, Units.val_one]), ofAdd_zero]
  · rw [← ofAdd_add, ← P.m_mul _ _ (hpre0 γ) (hpre0 δ)]
    congr 1
    exact m_eq_of_valuation_eq (hpre0 _) (mul_ne_zero (hpre0 γ) (hpre0 δ))
      (by rw [map_mul, hpre, hpre, hpre, Units.val_mul])
  · intro x hx
    change Multiplicative.ofAdd (P.m (pre _)) = _
    congr 1
    exact m_eq_of_valuation_eq (hpre0 _) hx (by rw [hpre, Units.val_mk0])
  · intro χ hχ
    ext γ
    obtain ⟨x, hx⟩ := P.valuationSubring.valuation_surjective (γ : P.valuationSubring.ValueGroup)
    have hx0 : x ≠ 0 := fun h ↦ γ.ne_zero (by rw [← hx, h, map_zero])
    have hγ : γ = Units.mk0 (v x) ((Valuation.ne_zero_iff _).2 hx0) := Units.ext hx.symm
    rw [hγ, hχ x hx0]
    change _ = Multiplicative.ofAdd (P.m (pre _))
    congr 1
    exact m_eq_of_valuation_eq hx0 (hpre0 _) (by rw [hpre, Units.val_mk0])

/-! ### Blueprint Theorem 9.12 (b): sign consistency -/

omit [CharZero K] in
lemma valuation_mul_lt_self {R : ValuationSubring K} (hb : b ≠ 0) (hc : R.valuation c < 1) :
    R.valuation (b * c) < R.valuation b := by
  rw [map_mul]
  exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hb)) hc

lemma lt_aux (hx : x ∈ P.S) (hz : z ∈ P.S) (hmx : 0 < P.m x) (hmz : P.m z < 0) {i j i' j' : ℕ}
    (hii : i' < i) (hm : (i : ℚ) * P.m x + j * P.m z = i' * P.m x + j' * P.m z) :
    P.valuationSubring.valuation (x ^ i * z ^ j) <
      P.valuationSubring.valuation (x ^ i' * z ^ j') := by
  have hjj : j' < j := by
    by_contra hle
    push Not at hle
    have h1 : (0 : ℚ) < ((i : ℚ) - i') * P.m x :=
      mul_pos (sub_pos.2 (by exact_mod_cast hii)) hmx
    have h2 : ((j' : ℚ) - j) * P.m z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (by exact_mod_cast hle)) hmz.le
    linarith
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt hii
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hjj
  have hv : P.valuationSubring.valuation (x ^ (a + 1) * z ^ (b + 1)) < 1 := by
    rw [map_mul, map_pow, map_pow]
    refine (mul_le_mul_right (pow_le_one₀ zero_le (valuation_lt_one_of_mem_S hz).le) _).trans_lt ?_
    rw [mul_one]
    exact pow_lt_one₀ zero_le (valuation_lt_one_of_mem_S hx) (by omega)
  rw [show x ^ (i' + a + 1) * z ^ (j' + b + 1) = x ^ i' * z ^ j' * (x ^ (a + 1) * z ^ (b + 1)) by
    ring]
  exact valuation_mul_lt_self (mul_ne_zero (pow_ne_zero _ hx.1) (pow_ne_zero _ hz.1)) hv

/-- In the proof of Blueprint Theorem 9.12 (b): if `x, z ∈ S` with `m x > 0 > m z`, then the
monomials `x ^ i * z ^ j` have pairwise distinct values. -/
theorem eq_of_valuation_monomial_eq (hx : x ∈ P.S) (hz : z ∈ P.S) (hmx : 0 < P.m x)
    (hmz : P.m z < 0) {i j i' j' : ℕ}
    (h : P.valuationSubring.valuation (x ^ i * z ^ j) =
      P.valuationSubring.valuation (x ^ i' * z ^ j')) : i = i' ∧ j = j' := by
  have hx0 := hx.1
  have hz0 := hz.1
  have hm := m_eq_of_valuation_eq (mul_ne_zero (pow_ne_zero i hx0) (pow_ne_zero j hz0))
    (mul_ne_zero (pow_ne_zero i' hx0) (pow_ne_zero j' hz0)) h
  rw [P.m_mul _ _ (pow_ne_zero _ hx0) (pow_ne_zero _ hz0),
    P.m_mul _ _ (pow_ne_zero _ hx0) (pow_ne_zero _ hz0), m_pow hx0, m_pow hx0, m_pow hz0,
    m_pow hz0] at hm
  rcases lt_trichotomy i i' with hlt | rfl | hgt
  · exact absurd h.symm (lt_aux hx hz hmx hmz hlt hm.symm).ne
  · refine ⟨rfl, ?_⟩
    have : ((j : ℚ) - j') * P.m z = 0 := by linarith
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hmz.ne)
  · exact absurd h (lt_aux hx hz hmx hmz hgt hm).ne

/-- In the proof of Blueprint Theorem 9.12 (b): if `x, z ∈ S` with `m x > 0 > m z`, then `x` and `z`
are algebraically independent over `k`. -/
theorem algebraicIndependent_of_mem_S (hx : x ∈ P.S) (hz : z ∈ P.S) (hmx : 0 < P.m x)
    (hmz : P.m z < 0) : AlgebraicIndependent k ![x, z] := by
  classical
  rw [algebraicIndependent_iff]
  intro F hF
  by_contra hne
  set v := P.valuationSubring.valuation
  let T : (Fin 2 →₀ ℕ) → K := fun d ↦ algebraMap k K (F.coeff d) * (x ^ d 0 * z ^ d 1)
  have hsum : MvPolynomial.aeval ![x, z] F = ∑ d ∈ F.support, T d := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp [T, Fin.prod_univ_two]
  have hc0 (d) (hd : d ∈ F.support) : (F.coeff d : K) ≠ 0 := by
    simpa using MvPolynomial.mem_support_iff.1 hd
  have hT0 (d) (hd : d ∈ F.support) : T d ≠ 0 :=
    mul_ne_zero (hc0 d hd) (mul_ne_zero (pow_ne_zero _ hx.1) (pow_ne_zero _ hz.1))
  have hvT (d) (hd : d ∈ F.support) : v (T d) = v (x ^ d 0 * z ^ d 1) := by
    simp only [T, map_mul]
    rw [show algebraMap k K (F.coeff d) = (F.coeff d : K) from rfl,
      valuation_eq_one_of_mem (F.coeff d).property (hc0 d hd), one_mul]
  have hsupp : F.support.Nonempty :=
    Finset.ne_empty_iff_nonempty.1 fun h ↦ hne (MvPolynomial.support_eq_empty.1 h)
  obtain ⟨d₀, hd₀, hmax⟩ := F.support.exists_max_image (fun d ↦ v (T d)) hsupp
  have hlt : ∀ d ∈ F.support \ {d₀}, v (T d) < v (T d₀) := by
    intro d hd
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hd
    refine lt_of_le_of_ne (hmax d hd.1) fun heq ↦ hd.2 ?_
    rw [hvT d hd.1, hvT d₀ hd₀] at heq
    obtain ⟨h0, h1⟩ := eq_of_valuation_monomial_eq hx hz hmx hmz heq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hv := Valuation.map_sum_eq_of_lt v hd₀ hlt
  rw [← hsum, hF, map_zero] at hv
  exact hT0 d₀ hd₀ ((Valuation.zero_iff _).1 hv.symm)

/-- Sign consistency, the first step of the proof of **Blueprint Theorem 9.12 (b)**: if no two
elements of `K` are algebraically independent over `k` (for example if `trdeg(K | k) ≤ 1`, see
`not_algebraicIndependent_of_trdeg_le_one`), then `m` has constant sign on `S`. -/
theorem m_pos_iff_of_mem_S (halg : ∀ x y : K, ¬ AlgebraicIndependent k ![x, y])
    (hx : x ∈ P.S) (hz : z ∈ P.S) : 0 < P.m x ↔ 0 < P.m z := by
  constructor
  · intro h
    by_contra h'
    exact halg x z (algebraicIndependent_of_mem_S hx hz h (lt_of_le_of_ne (not_lt.1 h') hz.2.1))
  · intro h
    by_contra h'
    exact halg z x (algebraicIndependent_of_mem_S hz hx h (lt_of_le_of_ne (not_lt.1 h') hx.2.1))

omit [CharZero K] in
/-- If `trdeg(K | k) ≤ 1`, no two elements of `K` are algebraically independent over `k`. -/
theorem not_algebraicIndependent_of_trdeg_le_one (h : Algebra.trdeg k K ≤ 1) (x y : K) :
    ¬ AlgebraicIndependent k ![x, y] := fun hxy ↦ by
  have := hxy.lift_cardinalMk_le_trdeg
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at this
  have h2 := this.trans h
  norm_cast at h2

/-! ### Blueprint Theorem 9.12 (b), and the place of a tame pair -/

section TrdegOne

variable (halg : ∀ x y : K, ¬ AlgebraicIndependent k ![x, y])
include halg

/-- Proof of Blueprint Theorem 9.12 (b): if no two elements of `K` are algebraically independent
over `k`, then `U = N`. -/
theorem mem_U_of_mem_N (ht : t ∈ P.N) : t ∈ P.U := by
  by_contra htU
  obtain ⟨y, hy, hL⟩ := exists_mul_mem_L_of_notMem_U ht htU
  have hw := inv_mem_S_of_mem_L hL
  have hmw : P.m (t * y)⁻¹ = -P.m y := by
    rw [P.m_inv (mul_ne_zero ht.1 hy.1), P.m_mul _ _ ht.1 hy.1, ht.2, zero_add]
  have := m_pos_iff_of_mem_S halg hy hw
  rw [hmw] at this
  rcases lt_or_gt_of_ne hy.2.1 with h | h
  · linarith [this.2 (by linarith)]
  · linarith [this.1 h]

/-- Blueprint Theorem 9.12 (b): the units of the valuation ring are exactly `ker m`. -/
theorem valuation_eq_one_iff (hx : x ≠ 0) :
    P.valuationSubring.valuation x = 1 ↔ P.m x = 0 := by
  refine ⟨m_eq_zero_of_valuation_eq_one, fun hm ↦ ?_⟩
  exact valuation_eq_one_of_mem_of_inv_mem hx (Or.inr (Or.inl (mem_U_of_mem_N halg ⟨hx, hm⟩)))
    (Or.inr (Or.inl (mem_U_of_mem_N halg ⟨inv_ne_zero hx, by rw [P.m_inv hx, hm, neg_zero]⟩)))

/-- Proof of Blueprint Theorem 9.12 (b): the non-zero elements of the maximal ideal are exactly
`S`. -/
theorem mem_S_iff_valuation_lt_one (hz : z ≠ 0) :
    z ∈ P.S ↔ P.valuationSubring.valuation z < 1 :=
  ⟨valuation_lt_one_of_mem_S, fun hv ↦
    mem_S_iff.2 ⟨hz, hv, fun hm ↦ hv.ne ((valuation_eq_one_iff halg hz).2 hm)⟩⟩

/-- Blueprint Theorem 9.12 (b): if moreover `m ≠ 0`, there is a sign `ε = ±1` with `ε m > 0` on
`S`. -/
theorem exists_sign (hm0 : ∃ z, z ≠ 0 ∧ P.m z ≠ 0) :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ ∀ s ∈ P.S, 0 < ε * P.m s := by
  obtain ⟨z, hz0, hmz⟩ := hm0
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ ∈ P.S :=
    (mem_S_or_mem_L hz0 hmz).elim (fun h ↦ ⟨z, h⟩) fun h ↦ ⟨z⁻¹, inv_mem_S_of_mem_L h⟩
  rcases lt_or_gt_of_ne hs₀.2.1 with h | h
  · refine ⟨-1, Or.inr rfl, fun s hs ↦ ?_⟩
    have h' := m_pos_iff_of_mem_S halg hs₀ hs
    have : P.m s < 0 := lt_of_le_of_ne (not_lt.1 fun h'' ↦ absurd (h'.2 h'') (not_lt.2 h.le))
      hs.2.1
    linarith
  · exact ⟨1, Or.inl rfl, fun s hs ↦ by rw [one_mul]; exact (m_pos_iff_of_mem_S halg hs₀ hs).1 h⟩

variable {ε : ℚ} (hε : ε = 1 ∨ ε = -1) (hS : ∀ s ∈ P.S, 0 < ε * P.m s)
include hε hS

omit halg hS [CharZero K] in
lemma sign_ne_zero : ε ≠ 0 := by
  rcases hε with rfl | rfl <;> norm_num

omit halg hε in
/-- Proof of Blueprint Theorem 9.12 (b): `w = ε m` is positive exactly on `S`. -/
theorem pos_iff_mem_S (hx : x ≠ 0) : 0 < ε * P.m x ↔ x ∈ P.S := by
  refine ⟨fun h ↦ ?_, hS x⟩
  rcases mem_S_or_mem_L_or_mem_N (P := P) hx with h' | h' | h'
  · exact h'
  · have := hS _ (inv_mem_S_of_mem_L h')
    rw [P.m_inv hx] at this
    linarith
  · rw [h'.2, mul_zero] at h
    exact absurd h (lt_irrefl 0)

omit halg hε in
/-- Proof of Blueprint Theorem 9.12 (b): `w = ε m` is negative exactly on `L`. -/
theorem neg_iff_mem_L (hx : x ≠ 0) : ε * P.m x < 0 ↔ x ∈ P.L := by
  constructor
  · intro h
    have hm : P.m x ≠ 0 := fun h' ↦ by rw [h', mul_zero] at h; exact lt_irrefl 0 h
    refine (mem_S_or_mem_L hx hm).resolve_left fun h' ↦ ?_
    linarith [hS x h']
  · intro h
    have := hS _ (inv_mem_S_of_mem_L h)
    rw [P.m_inv hx] at this
    linarith

/-- Blueprint Theorem 9.12 (b): the valuation ring is `{x | w x ≥ 0} ∪ {0}`. -/
theorem mem_valuationSubring_iff_nonneg (hx : x ≠ 0) :
    x ∈ P.valuationSubring ↔ 0 ≤ ε * P.m x := by
  constructor
  · rintro (h | h | h)
    · exact (hS x h).le
    · rw [h.1.2, mul_zero]
    · exact absurd h hx
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl ((pos_iff_mem_S hS hx).1 h)
    · refine Or.inr (Or.inl (mem_U_of_mem_N halg ⟨hx, ?_⟩))
      exact (mul_eq_zero.1 h.symm).resolve_left (sign_ne_zero hε)

omit hε in
/-- Blueprint Theorem 9.12 (b): the maximal ideal is `{x | w x > 0} ∪ {0}`. -/
theorem valuation_lt_one_iff_pos (hx : x ≠ 0) :
    P.valuationSubring.valuation x < 1 ↔ 0 < ε * P.m x := by
  rw [← mem_S_iff_valuation_lt_one halg hx, pos_iff_mem_S hS hx]

/-- Consequence of **Blueprint Theorem 9.12 (b)**: `w = ε m` satisfies the ultrametric inequality,
so it is a `ℚ`-valued valuation of `K` (trivial on `k`, since `m` vanishes on `kˣ`). -/
theorem min_le_m_add (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (ε * P.m x) (ε * P.m y) ≤ ε * P.m (x + y) := by
  rcases P.valuationSubring.mem_or_inv_mem (y / x) with h | h
  · have h1 : 1 + y / x ≠ 0 := by
      rw [one_add_div_eq hx]
      exact div_ne_zero hxy hx
    have h2 := (mem_valuationSubring_iff_nonneg halg hε hS h1).1
      (P.valuationSubring.add_mem _ _ P.valuationSubring.one_mem h)
    rw [← mul_one_add_div_eq hx, P.m_mul _ _ hx h1, mul_add]
    exact (min_le_left _ _).trans (by linarith)
  · rw [inv_div] at h
    have h1 : 1 + x / y ≠ 0 := by
      rw [one_add_div_eq hy, add_comm]
      exact div_ne_zero hxy hy
    have h2 := (mem_valuationSubring_iff_nonneg halg hε hS h1).1
      (P.valuationSubring.add_mem _ _ P.valuationSubring.one_mem h)
    rw [add_comm x y, ← mul_one_add_div_eq hy, P.m_mul _ _ hy h1, mul_add]
    exact (min_le_right _ _).trans (by linarith)

omit halg hε in
/-- The place of `w` (not needed in the blueprint): for `x ∉ k`, `x(P) = ∞` if and only if
`w x < 0`. -/
theorem isPole_iff_neg (hx : x ∉ k) : P.IsPole x ↔ ε * P.m x < 0 := by
  rw [isPole_iff_mem_L hx, neg_iff_mem_L hS (ne_zero_of_notMem hx)]

omit halg hε in
/-- The place of `w` (not needed in the blueprint): for `x ∉ k` and `e ∈ k`, `x(P) = e` if and only
if `w (x - e) > 0`. -/
theorem hasValue_iff_pos (hx : x ∉ k) (he : e ∈ k) :
    P.HasValue x e ↔ 0 < ε * P.m (x - e) := by
  rw [hasValue_iff_sub_mem_S hx he, pos_iff_mem_S hS (sub_ne_zero_of_notMem hx he)]

/-- The place of `w` (not needed in the blueprint): for `x ∉ k`, `x(P) = ∗` if and only if `w x ≥ 0`
and `w (x - e) ≤ 0` for every `e ∈ k` (the residue of `x` is not in `k`). -/
theorem generic_iff (hx : x ∉ k) :
    P.Generic x ↔ 0 ≤ ε * P.m x ∧ ∀ e ∈ k, ¬ 0 < ε * P.m (x - e) := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ zero_mem k)
  have hε0 := sign_ne_zero hε
  constructor
  · intro h
    refine ⟨by rw [show P.m x = 0 by simpa using h 0 (zero_mem k), mul_zero], fun e he ↦ ?_⟩
    rw [h e he, mul_zero]
    exact lt_irrefl 0
  · rintro ⟨h0, h⟩ e he
    have hle : ε * P.m (x - e) ≤ 0 := not_lt.1 (h e he)
    have hge : 0 ≤ ε * P.m (x - e) := by
      rcases eq_or_ne e 0 with rfl | he0
      · rwa [sub_zero]
      have := min_le_m_add halg hε hS hx0 (neg_ne_zero.2 he0)
        (by rw [← sub_eq_add_neg]; exact sub_ne_zero_of_notMem hx he)
      rw [P.m_neg he0, P.m_eq_zero_of_mem e he he0, mul_zero, ← sub_eq_add_neg] at this
      exact (le_min h0 le_rfl).trans this
    exact (mul_eq_zero.1 (le_antisymm hle hge)).resolve_left hε0

end TrdegOne

/-- **Blueprint Theorem 9.12 (b)**, bundled, with the place of `w`: if no two elements of `K` are
algebraically independent over `k` (for example `trdeg(K | k) ≤ 1`) and `m ≠ 0`, there is a sign
`ε = ±1` such that `w = ε m` is a non-trivial `ℚ`-valued valuation of `K`, trivial on `k`, and the
trichotomy of Blueprint Lemma 9.10 is the place of `w`: for `x ∉ k`, `x(P) = ∞` iff `w x < 0`,
`x(P) = e ∈ k` iff `w (x - e) > 0`, and `x(P) = ∗` iff `w x ≥ 0` and no `w (x - e)` is positive. -/
theorem exists_sign_valuation (halg : ∀ x y : K, ¬ AlgebraicIndependent k ![x, y])
    (hm0 : ∃ z, z ≠ 0 ∧ P.m z ≠ 0) :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ (∀ c ∈ k, c ≠ 0 → ε * P.m c = 0) ∧
      (∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (ε * P.m x) (ε * P.m y) ≤ ε * P.m (x + y)) ∧
      (∃ x, x ≠ 0 ∧ ε * P.m x ≠ 0) ∧
      ∀ x ∉ k, (P.IsPole x ↔ ε * P.m x < 0) ∧
        (∀ e ∈ k, P.HasValue x e ↔ 0 < ε * P.m (x - e)) ∧
        (P.Generic x ↔ 0 ≤ ε * P.m x ∧ ∀ e ∈ k, ¬ 0 < ε * P.m (x - e)) := by
  obtain ⟨ε, hε, hS⟩ := exists_sign halg hm0
  obtain ⟨z, hz0, hmz⟩ := hm0
  refine ⟨ε, hε, fun c hc hc0 ↦ by rw [P.m_eq_zero_of_mem c hc hc0, mul_zero],
    fun x y hx hy hxy ↦ min_le_m_add halg hε hS hx hy hxy,
    ⟨z, hz0, mul_ne_zero (sign_ne_zero hε) hmz⟩, fun x hx ↦
    ⟨isPole_iff_neg hS hx, fun e he ↦ hasValue_iff_pos hS hx he, generic_iff halg hε hS hx⟩⟩

section Values

variable (halg : ∀ x y : K, ¬ AlgebraicIndependent k ![x, y])
include halg

/-- The place of `w`: for `x ∉ k` and `e ∈ k`, `x(P) = e` if and only if `x - e` lies in the
maximal ideal, i.e. the residue of `x` is `e`. -/
theorem hasValue_iff_valuation_lt_one (hx : x ∉ k) (he : e ∈ k) :
    P.HasValue x e ↔ P.valuationSubring.valuation (x - e) < 1 := by
  rw [hasValue_iff_sub_mem_S hx he, mem_S_iff_valuation_lt_one halg (sub_ne_zero_of_notMem hx he)]

omit halg in
lemma eq_of_mem_of_valuation_lt_one (hd : c ∈ k) (hv : P.valuationSubring.valuation c < 1) :
    c = 0 := by
  by_contra hc0
  exact hv.ne (valuation_eq_one_of_mem hd hc0)

omit halg [CharZero K] in
lemma valuation_mul_lt_one {R : ValuationSubring K} (ha : R.valuation a ≤ 1)
    (hb : R.valuation b < 1) : R.valuation (a * b) < 1 := by
  rw [map_mul]
  refine (mul_le_mul_left ha _).trans_lt ?_
  rwa [one_mul]

lemma valuation_sub_add_lt_one (hx : x ∉ k) (hy : y ∉ k) (h : P.HasValue x e)
    (h' : P.HasValue y e') :
    P.valuationSubring.valuation (x + y - (e + e')) < 1 := by
  rw [show x + y - (e + e') = (x - e) + (y - e') by ring]
  exact Valuation.map_add_lt _ ((hasValue_iff_valuation_lt_one halg hx h.mem).1 h)
    ((hasValue_iff_valuation_lt_one halg hy h'.mem).1 h')

lemma valuation_sub_mul_lt_one (hx : x ∉ k) (hy : y ∉ k) (h : P.HasValue x e)
    (h' : P.HasValue y e') :
    P.valuationSubring.valuation (x * y - e * e') < 1 := by
  have hvx := (hasValue_iff_valuation_lt_one halg hx h.mem).1 h
  have hvy := (hasValue_iff_valuation_lt_one halg hy h'.mem).1 h'
  have hxA : x ∈ P.valuationSubring := by
    rw [show x = (x - e) + e by ring]
    exact P.valuationSubring.add_mem _ _
      ((P.valuationSubring.valuation_le_one_iff _).1 hvx.le) (mem_valuationSubring_of_mem h.mem)
  rw [show x * y - e * e' = x * (y - e') + e' * (x - e) by ring]
  exact Valuation.map_add_lt _
    (valuation_mul_lt_one ((P.valuationSubring.valuation_le_one_iff _).2 hxA) hvy)
    (valuation_mul_lt_one ((P.valuationSubring.valuation_le_one_iff _).2
      (mem_valuationSubring_of_mem h'.mem)) hvx)

/-- The partial place is a place (not needed in the blueprint), sums: `(x + y)(P) = x(P) + y(P)`
when `x(P), y(P) ∈ k` and `x + y ∉ k`. The case `x ∈ k` (with the convention `x(P) = x`) follows
from `hasValue_affine_iff`. -/
theorem HasValue.add (hx : x ∉ k) (hy : y ∉ k) (h : P.HasValue x e) (h' : P.HasValue y e')
    (hxy : x + y ∉ k) : P.HasValue (x + y) (e + e') :=
  (hasValue_iff_valuation_lt_one halg hxy (add_mem h.mem h'.mem)).2
    (valuation_sub_add_lt_one halg hx hy h h')

/-- The partial place is a place, sums landing in `k` (where `(x + y)(P) := x + y`): if `x(P) = e`,
`y(P) = e'` and `x + y ∈ k`, then `x + y = e + e'`. -/
theorem HasValue.add_eq (hx : x ∉ k) (hy : y ∉ k) (h : P.HasValue x e) (h' : P.HasValue y e')
    (hxy : x + y ∈ k) : x + y = e + e' :=
  sub_eq_zero.1 (eq_of_mem_of_valuation_lt_one (sub_mem hxy (add_mem h.mem h'.mem))
    (valuation_sub_add_lt_one halg hx hy h h'))

/-- The partial place is a place (not needed in the blueprint), products: `(x y)(P) = x(P) y(P)`
when `x(P), y(P) ∈ k` and `x y ∉ k`. The case `x ∈ k` (with the convention `x(P) = x`) follows from
`hasValue_affine_iff`. -/
theorem HasValue.mul (hx : x ∉ k) (hy : y ∉ k) (h : P.HasValue x e) (h' : P.HasValue y e')
    (hxy : x * y ∉ k) : P.HasValue (x * y) (e * e') :=
  (hasValue_iff_valuation_lt_one halg hxy (mul_mem h.mem h'.mem)).2
    (valuation_sub_mul_lt_one halg hx hy h h')

/-- The partial place is a place, products landing in `k`: if `x(P) = e`, `y(P) = e'` and `x y ∈ k`,
then `x y = e e'`. -/
theorem HasValue.mul_eq (hx : x ∉ k) (hy : y ∉ k) (h : P.HasValue x e) (h' : P.HasValue y e')
    (hxy : x * y ∈ k) : x * y = e * e' :=
  sub_eq_zero.1 (eq_of_mem_of_valuation_lt_one (sub_mem hxy (mul_mem h.mem h'.mem))
    (valuation_sub_mul_lt_one halg hx hy h h'))

/-! ### `u` on principal units (not needed in the blueprint) -/

/-- If no two elements of `K` are algebraically independent over `k`,
then `u` vanishes on `1 + 𝔪`. -/
theorem u_one_add_of_valuation_lt_one (hz : P.valuationSubring.valuation z < 1) :
    P.u (1 + z) = 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [add_zero, P.u_one]
  · exact u_one_add_of_mem_S ((mem_S_iff_valuation_lt_one halg hz0).2 hz)

/-- Well-definedness of the map `β : κ(w)ˣ → A` induced by `u`: `u` is constant on the classes
of units modulo `1 + 𝔪`, i.e. `u x = u y` for units `x, y` with the same residue. -/
theorem u_eq_of_unit (hy : P.valuationSubring.valuation y = 1)
    (h : P.valuationSubring.valuation (x - y) < 1) : P.u x = P.u y := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have hxy : P.valuationSubring.valuation ((x - y) / y) < 1 := by
    rwa [map_div₀, hy, div_one]
  have h1 := u_one_add_of_valuation_lt_one halg hxy
  rw [show 1 + (x - y) / y = x / y by field_simp; ring] at h1
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_sub, Valuation.map_neg, hy] at h
    exact lt_irrefl 1 h
  rw [P.u_div hx0 hy0, sub_eq_zero] at h1
  exact h1

end Values

end TamePair

end MilnorAlgDep
