module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Localization.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Tame pairs and rational values

This file belongs to the working notes `notes/kronecker.tex` (branch `kronecker`;
"Steinberg-compatible homomorphisms: notes towards Kronecker dimension two"). It formalizes
Lemma 4.1 (`lem:values`, "Rational values") and Corollary 4.2 (`cor:values`) of the notes, in the
abstract form in which the notes state them. The trichotomy is also Blueprint Lemma 9.10
(Rational values), used for the integral theorem of Blueprint Section 9.

Let `k ⊆ K` be fields of characteristic `0`, `A` a `ℚ`-vector space, and `m : Kˣ → ℚ`,
`u : Kˣ → A` homomorphisms such that

* (i) `m c = 0` for `c ∈ kˣ`, and `u c = 0` for `c ∈ kˣ` only if `c` is a root of unity;
* (ii) `m (1 - z) • u z = m z • u (1 - z)` for all `z ≠ 0, 1`

(structure `MilnorAlgDep.TamePair`). For `x ∈ K ∖ k`, exactly one of the following holds:
(a) `m (x - e) = 0` for all `e ∈ k` (`TamePair.Generic`); (b) there is a unique `e₀ ∈ k` with
`m (x - e₀) ≠ 0` (`TamePair.HasValue`), and then `u (x - e) = u (e - e₀)` for `e ≠ e₀`;
(c) `m (x - e)` is non-zero and independent of `e` (`TamePair.IsPole`), and then so is `u (x - e)`.

## Main results

* `MilnorAlgDep.TamePair.rel`: the relation (eq:R) of the notes.
* `MilnorAlgDep.three_term`, `MilnorAlgDep.smul_eq_smul_of_rel`: the three-term identity and its
  consequence (eq:BC), pure algebra in a `ℚ`-vector space.
* `MilnorAlgDep.TamePair.linearIndependent_u_natCast`: Step 1 of the proof, the values of `u` at
  `s` and `s - 1` are linearly independent for an integer `s ≥ 3`; its arithmetic input is
  `MilnorAlgDep.eq_zero_of_zpow_mul_zpow_pow_eq_one`.
* `MilnorAlgDep.eq_zero_of_pow_eq_one_of_pow_eq_one`: the arithmetic input of Step 2: if
  `1 - γ` and `1 - 3 γ` are roots of unity in a field of characteristic `0`, then `γ = 0`.
* `MilnorAlgDep.TamePair.rationalValues`: **notes Lemma 4.1**.
* `MilnorAlgDep.TamePair.HasValue.m_eq_zero`, `MilnorAlgDep.TamePair.HasValue.u_eq`,
  `MilnorAlgDep.TamePair.generic_affine_iff` and its relatives,
  `MilnorAlgDep.TamePair.m_one_sub_eq_zero_or_eq`: notes Corollary 4.2 (a), (b), (c).

## Implementation notes

As in `MilnorAlgDep.StepBData`, `m` and `u` are total functions on `K` which are homomorphisms on
`Kˣ`; their values at `0` are arbitrary and never used. A constructor from bundled homomorphisms
`Additive Kˣ →+ ℚ`, `Additive Kˣ →+ A` is `MilnorAlgDep.TamePair.ofAddMonoidHom`.

The notes phrase Step 1 as "`[s]` and `[s - 1]` are linearly independent in `kˣ ⊗ ℚ`"; in the
abstract setting this is derived from hypothesis (i): an integer relation `i u(s) + j u(s-1) = 0`
makes `sⁱ (s-1)ʲ` a root of unity in `ℚ`, hence `i = j = 0` by looking at `p`-adic valuations
for a prime `p ∣ s` and a prime `p ∣ s - 1`. Step 2 is proved as in the notes, through an
embedding of `ℚ(γ)` into `ℂ`.
-/

@[expose] public section

namespace MilnorAlgDep

open IntermediateField

/-! ### Arithmetic preliminaries -/

/-- The arithmetic input of Step 1 of notes Lemma 4.1 (Blueprint Lemma 9.10): if `s ≥ 3` is an
integer and `(sⁱ (s - 1)ʲ)ᴺ = 1` in `ℚ` with `N ≠ 0`, then `i = j = 0` (`s` and `s - 1` are coprime
integers `≥ 2`). -/
theorem eq_zero_of_zpow_mul_zpow_pow_eq_one {s : ℕ} (hs : 3 ≤ s) {i j : ℤ} {N : ℕ} (hN : N ≠ 0)
    (h : ((s : ℚ) ^ i * ((s : ℚ) - 1) ^ j) ^ N = 1) : i = 0 ∧ j = 0 := by
  have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hs1' : (s : ℚ) - 1 = ((s - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hs1 : (s : ℚ) - 1 ≠ 0 := by
    rw [hs1']
    exact_mod_cast (by omega : s - 1 ≠ 0)
  -- the `p`-adic valuation of the relation
  have key (p : ℕ) (hp : p.Prime) :
      i * (multiplicity p s : ℤ) + j * (multiplicity p (s - 1) : ℤ) = 0 := by
    have : Fact p.Prime := ⟨hp⟩
    have h' := congrArg (padicValRat p) h
    rw [padicValRat.pow, padicValRat.mul (zpow_ne_zero _ hs0) (zpow_ne_zero _ hs1),
      padicValRat.zpow, padicValRat.zpow, hs1', padicValRat.of_nat, padicValRat.of_nat,
      padicValRat.one] at h'
    exact (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hN)
  have hcop (p : ℕ) (hp : p.Prime) (h₁ : p ∣ s) (h₂ : p ∣ s - 1) : False := by
    have := Nat.dvd_sub h₁ h₂
    rw [show s - (s - 1) = 1 by omega] at this
    exact hp.not_dvd_one this
  obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by omega)
  obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd (show s - 1 ≠ 1 by omega)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp₁ := key p hp
  have hq₁ := key q hq
  rw [multiplicity_eq_zero_of_not_dvd (hcop p hp hps)] at hp₁
  rw [multiplicity_eq_zero_of_not_dvd (fun h ↦ hcop q hq h hqs)] at hq₁
  have hp₂ : (multiplicity p s : ℤ) ≠ 0 := by
    have := one_le_multiplicity_of_dvd (p := p) (show s ≠ 0 by omega) hps
    omega
  have hq₂ : (multiplicity q (s - 1) : ℤ) ≠ 0 := by
    have := one_le_multiplicity_of_dvd (p := q) (show s - 1 ≠ 0 by omega) hqs
    omega
  simp only [Nat.cast_zero, mul_zero, add_zero, zero_add] at hp₁ hq₁
  exact ⟨(mul_eq_zero.1 hp₁).resolve_right hp₂, (mul_eq_zero.1 hq₁).resolve_right hq₂⟩

/-- The arithmetic input of Step 2 of notes Lemma 4.1 (Blueprint Lemma 9.10): if `γ` lies in a field
of characteristic `0` and `1 - γ` and `1 - 3 γ` are both roots of unity, then `γ = 0`. As in the
notes, `γ` is algebraic over `ℚ`, and under an embedding of `ℚ(γ)` into `ℂ` the two equations
`|1 - γ| = |1 - 3γ| = 1` force `γ = 0`. -/
theorem eq_zero_of_pow_eq_one_of_pow_eq_one {L : Type*} [Field L] [CharZero L] {γ : L} {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (h₁ : (1 - γ) ^ a = 1) (h₃ : (1 - 3 * γ) ^ b = 1) : γ = 0 := by
  have hint₁ : IsIntegral ℚ (1 - γ) :=
    ⟨Polynomial.X ^ a - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 ha, by simp [h₁]⟩
  have hint : IsIntegral ℚ γ := by
    have := isIntegral_one.sub hint₁
    rwa [sub_sub_cancel] at this
  have : FiniteDimensional ℚ ℚ⟮γ⟯ := adjoin.finiteDimensional hint
  let φ : ℚ⟮γ⟯ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let g : ℚ⟮γ⟯ := ⟨γ, mem_adjoin_simple_self ℚ γ⟩
  -- write `3 γ = γ + γ + γ` to avoid casting numerals through `ℚ⟮γ⟯`
  rw [show (3 : L) * γ = γ + γ + γ by ring] at h₃
  have hg₁ : (1 - g) ^ a = 1 := Subtype.ext (by simpa [g] using h₁)
  have hg₃ : (1 - (g + g + g)) ^ b = 1 := Subtype.ext (by simpa [g] using h₃)
  have hw₁ : (1 - φ g) ^ a = 1 := by simpa using congrArg φ hg₁
  have hw₃ : (1 - (φ g + φ g + φ g)) ^ b = 1 := by simpa using congrArg φ hg₃
  have hw : φ g = 0 := by
    have e₁ := Complex.normSq_eq_norm_sq (1 - φ g)
    have e₃ := Complex.normSq_eq_norm_sq (1 - (φ g + φ g + φ g))
    rw [Complex.norm_eq_one_of_pow_eq_one hw₁ ha, one_pow] at e₁
    rw [Complex.norm_eq_one_of_pow_eq_one hw₃ hb, one_pow] at e₃
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, Complex.add_re, Complex.add_im] at e₁ e₃
    have hre : (φ g).re = 0 := by nlinarith
    have him : (φ g).im = 0 := by nlinarith
    exact Complex.ext hre him
  have hg : g = 0 := (map_eq_zero_iff φ φ.toRingHom.injective).1 hw
  exact congrArg Subtype.val hg

/-! ### The three-term identity -/

section Algebra

variable {A : Type*} [AddCommGroup A] [Module ℚ A]

/-- The three-term identity in the proof of notes Lemma 4.1 (Blueprint Lemma 9.10): multiplying the
three relations (eq:R) for the pairs `(1, 2)`, `(1, 3)`, `(2, 3)` by `m₃`, `-m₂`, `m₁` and adding,
the `uᵢ` cancel. -/
theorem three_term {m₁ m₂ m₃ : ℚ} {u₁ u₂ u₃ c₁₂ c₁₃ c₂₃ : A}
    (h₁₂ : m₂ • (u₁ - c₁₂) = m₁ • (u₂ - c₁₂))
    (h₁₃ : m₃ • (u₁ - c₁₃) = m₁ • (u₃ - c₁₃))
    (h₂₃ : m₃ • (u₂ - c₂₃) = m₂ • (u₃ - c₂₃)) :
    (m₃ * (m₂ - m₁)) • c₁₂ - (m₂ * (m₃ - m₁)) • c₁₃ + (m₁ * (m₃ - m₂)) • c₂₃ = 0 := by
  linear_combination (norm := module) -(m₃ • h₁₂ - m₂ • h₁₃ + m₁ • h₂₃)

/-- The equation (eq:BC) in the proof of notes Lemma 4.1 (the displayed identity in the proof of
Blueprint Lemma 9.10): in the three-term identity, write
`c₁₃ = a + c₁₂` and `c₂₃ = b + c₁₂`; since the three coefficients add up to `0`,
`m₂ (m₃ - m₁) a = m₁ (m₃ - m₂) b`. -/
theorem smul_eq_smul_of_rel {m₁ m₂ m₃ : ℚ} {u₁ u₂ u₃ c a b : A}
    (h₁₂ : m₂ • (u₁ - c) = m₁ • (u₂ - c))
    (h₁₃ : m₃ • (u₁ - (a + c)) = m₁ • (u₃ - (a + c)))
    (h₂₃ : m₃ • (u₂ - (b + c)) = m₂ • (u₃ - (b + c))) :
    (m₂ * (m₃ - m₁)) • a = (m₁ * (m₃ - m₂)) • b := by
  have h := three_term h₁₂ h₁₃ h₂₃
  linear_combination (norm := module) -h

end Algebra

/-! ### Tame pairs -/

/-- **Blueprint Definition 9.8** (Tame pair): the hypotheses of notes Lemma 4.1 (`lem:values`,
Rational values). `k` is a subfield of `K`,
`A` a `ℚ`-vector space, `m : Kˣ → ℚ` and `u : Kˣ → A` homomorphisms (total functions on `K` whose
values at `0` are irrelevant), such that

* (i) `m c = 0` for `c ∈ kˣ` (`m_eq_zero_of_mem`), and `u c = 0` for `c ∈ kˣ` only if `c` is a
  root of unity (`exists_pow_eq_one_of_u_eq_zero`);
* (ii) `m (1 - z) • u z = m z • u (1 - z)` for all `z ≠ 0, 1` (`m_one_sub_smul_u`).

In the notes, `(m, u) = (m_P, u_P) ∘ ψ` for a discrete valuation `P` of `L` (order and leading
coefficient), and (ii) is the vanishing of the tame symbol of `{ψ z, ψ (1 - z)}` at `P`. -/
structure TamePair (K : Type*) [Field K] (k : Subfield K) (A : Type*) [AddCommGroup A]
    [Module ℚ A] where
  /-- The homomorphism `m : Kˣ → ℚ` (in the notes: the order at `P`). -/
  m : K → ℚ
  /-- The homomorphism `u : Kˣ → A` (in the notes: the leading coefficient at `P`). -/
  u : K → A
  /-- `m` is a homomorphism on `Kˣ`. -/
  m_mul : ∀ x y, x ≠ 0 → y ≠ 0 → m (x * y) = m x + m y
  /-- `u` is a homomorphism on `Kˣ`. -/
  u_mul : ∀ x y, x ≠ 0 → y ≠ 0 → u (x * y) = u x + u y
  /-- Hypothesis (i), first half: `m` vanishes on `kˣ`. -/
  m_eq_zero_of_mem : ∀ c ∈ k, c ≠ 0 → m c = 0
  /-- Hypothesis (i), second half: `u c = 0` for `c ∈ kˣ` only if `c` is a root of unity. -/
  exists_pow_eq_one_of_u_eq_zero : ∀ c ∈ k, c ≠ 0 → u c = 0 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1
  /-- Hypothesis (ii): `m (1 - z) • u z = m z • u (1 - z)` for `z ≠ 0, 1`. -/
  m_one_sub_smul_u : ∀ z, z ≠ 0 → z ≠ 1 → m (1 - z) • u z = m z • u (1 - z)

namespace TamePair

variable {K : Type*} [Field K] {k : Subfield K} {A : Type*} [AddCommGroup A] [Module ℚ A]
variable (P : TamePair K k A) {x y c e e' e₀ e₁ e₂ e₃ s : K}

/-! #### Elementary properties -/

lemma m_one : P.m 1 = 0 :=
  P.m_eq_zero_of_mem 1 (one_mem k) one_ne_zero

lemma u_one : P.u 1 = 0 := by
  have h := P.u_mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  exact left_eq_add.1 h

lemma m_neg_one : P.m (-1) = 0 :=
  P.m_eq_zero_of_mem _ (neg_mem (one_mem k)) (neg_ne_zero.2 one_ne_zero)

lemma u_neg_one : P.u (-1) = 0 := by
  have h := P.u_mul (-1) (-1) (neg_ne_zero.2 one_ne_zero) (neg_ne_zero.2 one_ne_zero)
  rw [neg_one_mul, neg_neg, P.u_one, ← two_smul ℚ] at h
  exact (smul_eq_zero.1 h.symm).resolve_left two_ne_zero

lemma m_neg (hx : x ≠ 0) : P.m (-x) = P.m x := by
  rw [neg_eq_neg_one_mul, P.m_mul _ _ (neg_ne_zero.2 one_ne_zero) hx, P.m_neg_one, zero_add]

lemma u_neg (hx : x ≠ 0) : P.u (-x) = P.u x := by
  rw [neg_eq_neg_one_mul, P.u_mul _ _ (neg_ne_zero.2 one_ne_zero) hx, P.u_neg_one, zero_add]

lemma m_inv (hx : x ≠ 0) : P.m x⁻¹ = -P.m x := by
  have h := P.m_mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, P.m_one] at h
  linarith

lemma u_inv (hx : x ≠ 0) : P.u x⁻¹ = -P.u x := by
  have h := P.u_mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, P.u_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma m_div (hx : x ≠ 0) (hy : y ≠ 0) : P.m (x / y) = P.m x - P.m y := by
  rw [div_eq_mul_inv, P.m_mul _ _ hx (inv_ne_zero hy), P.m_inv hy, sub_eq_add_neg]

lemma u_div (hx : x ≠ 0) (hy : y ≠ 0) : P.u (x / y) = P.u x - P.u y := by
  rw [div_eq_mul_inv, P.u_mul _ _ hx (inv_ne_zero hy), P.u_inv hy, sub_eq_add_neg]

lemma u_zpow (hx : x ≠ 0) (n : ℤ) : P.u (x ^ n) = n • P.u x := by
  induction n using Int.induction_on with
  | zero => simp [P.u_one]
  | succ n ih =>
    rw [zpow_add_one₀ hx, P.u_mul _ _ (zpow_ne_zero _ hx) hx, ih, add_smul, one_smul]
  | pred n ih =>
    rw [zpow_sub_one₀ hx, P.u_mul _ _ (zpow_ne_zero _ hx) (inv_ne_zero hx), ih, P.u_inv hx,
      sub_smul, one_smul, sub_eq_add_neg]

/-- `m (c x) = m x` for `c ∈ kˣ`. -/
lemma m_const_mul (hc : c ∈ k) (hc0 : c ≠ 0) (hx : x ≠ 0) : P.m (c * x) = P.m x := by
  rw [P.m_mul _ _ hc0 hx, P.m_eq_zero_of_mem c hc hc0, zero_add]

lemma sub_ne_zero_of_notMem (hx : x ∉ k) (he : e ∈ k) : x - e ≠ 0 :=
  sub_ne_zero.2 fun h ↦ hx (h ▸ he)

/-! #### The relation (eq:R) and the equation (eq:BC) -/

/-- The relation (eq:R) in the proof of notes Lemma 4.1 (the first display in the proof of Blueprint
Lemma 9.10): for `e ≠ e'` in `k`, hypothesis (ii) for
`z = (x - e) / (e' - e)` gives `m_{e'} (u_e - c) = m_e (u_{e'} - c)`, where `m_e = m (x - e)`,
`u_e = u (x - e)` and `c = u (e' - e)`. -/
theorem rel (hx : x ∉ k) (he : e ∈ k) (he' : e' ∈ k) (hne : e ≠ e') :
    P.m (x - e') • (P.u (x - e) - P.u (e' - e)) =
      P.m (x - e) • (P.u (x - e') - P.u (e' - e)) := by
  have hxe := sub_ne_zero_of_notMem hx he
  have hxe' := sub_ne_zero_of_notMem hx he'
  have hee : e' - e ≠ 0 := sub_ne_zero.2 hne.symm
  have hex : e' - x ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.2 hxe'
  have hz0 : (x - e) / (e' - e) ≠ 0 := div_ne_zero hxe hee
  have hz1 : (x - e) / (e' - e) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hee]
    intro h
    exact hxe' (by linear_combination h)
  have h1z : 1 - (x - e) / (e' - e) = (e' - x) / (e' - e) := by
    field_simp
    ring
  have h := P.m_one_sub_smul_u _ hz0 hz1
  rw [h1z, P.m_div hex hee, P.u_div hex hee, P.m_div hxe hee, P.u_div hxe hee,
    P.m_eq_zero_of_mem _ (sub_mem he' he) hee, sub_zero, sub_zero, ← neg_sub x e',
    P.m_neg hxe', P.u_neg hxe'] at h
  exact h

/-- The equation (eq:BC) in the proof of notes Lemma 4.1 (the displayed identity in the proof of
Blueprint Lemma 9.10): for distinct `e₁, e₂ ∈ k` and
`e₃ = e₁ + s (e₂ - e₁)` with `s ∈ k ∖ {0, 1}`,
`m₂ (m₃ - m₁) • u s = m₁ (m₃ - m₂) • u (s - 1)`, where `mᵢ = m (x - eᵢ)`. -/
theorem bc (hx : x ∉ k) (he₁ : e₁ ∈ k) (he₂ : e₂ ∈ k) (hne : e₁ ≠ e₂) (hs : s ∈ k) (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) (h₃ : e₃ = e₁ + s * (e₂ - e₁)) :
    (P.m (x - e₂) * (P.m (x - e₃) - P.m (x - e₁))) • P.u s =
      (P.m (x - e₁) * (P.m (x - e₃) - P.m (x - e₂))) • P.u (s - 1) := by
  have h21 : e₂ - e₁ ≠ 0 := sub_ne_zero.2 hne.symm
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have he₃ : e₃ ∈ k := h₃ ▸ add_mem he₁ (mul_mem hs (sub_mem he₂ he₁))
  have h13 : e₁ ≠ e₃ := by
    intro h
    exact mul_ne_zero hs0 h21 (by linear_combination -h - h₃)
  have h23 : e₂ ≠ e₃ := by
    intro h
    exact mul_ne_zero hs1' h21 (by linear_combination -h - h₃)
  have c13 : P.u (e₃ - e₁) = P.u s + P.u (e₂ - e₁) := by
    rw [show e₃ - e₁ = s * (e₂ - e₁) by rw [h₃]; ring, P.u_mul _ _ hs0 h21]
  have c23 : P.u (e₃ - e₂) = P.u (s - 1) + P.u (e₂ - e₁) := by
    rw [show e₃ - e₂ = (s - 1) * (e₂ - e₁) by rw [h₃]; ring, P.u_mul _ _ hs1' h21]
  have r12 := P.rel hx he₁ he₂ hne
  have r13 := P.rel hx he₁ he₃ h13
  have r23 := P.rel hx he₂ he₃ h23
  rw [c13] at r13
  rw [c23] at r23
  exact smul_eq_smul_of_rel r12 r13 r23

/-! #### Step 2, first half -/

/-- Step 2 of the proof of notes Lemma 4.1 and of Blueprint Lemma 9.10, first half: if
`m_{e₁} = m_{e₂} ≠ 0` and `m_e = 0`, then `1 - (e₂ - e₁) / (e - e₁)` is a root of unity. -/
theorem exists_pow_eq_one_of_m_eq_zero (hx : x ∉ k) (he₁ : e₁ ∈ k) (he₂ : e₂ ∈ k) (he : e ∈ k)
    (hne : e₁ ≠ e₂) (hμ : P.m (x - e₁) = P.m (x - e₂)) (hμ0 : P.m (x - e₁) ≠ 0)
    (h0 : P.m (x - e) = 0) : ∃ N : ℕ, N ≠ 0 ∧ (1 - (e₂ - e₁) / (e - e₁)) ^ N = 1 := by
  have h1e : e ≠ e₁ := by
    rintro rfl
    exact hμ0 h0
  have h2e : e ≠ e₂ := by
    rintro rfl
    exact hμ0 (hμ.trans h0)
  have h21 : e₂ - e₁ ≠ 0 := sub_ne_zero.2 hne.symm
  have he1 : e - e₁ ≠ 0 := sub_ne_zero.2 h1e
  have hs : (e - e₁) / (e₂ - e₁) ∈ k := div_mem (sub_mem he he₁) (sub_mem he₂ he₁)
  have hs0 : (e - e₁) / (e₂ - e₁) ≠ 0 := div_ne_zero he1 h21
  have hs1 : (e - e₁) / (e₂ - e₁) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq h21]
    intro h
    exact h2e (by linear_combination h)
  have hs1' : (e - e₁) / (e₂ - e₁) - 1 ≠ 0 := sub_ne_zero.2 hs1
  have h3 : e = e₁ + (e - e₁) / (e₂ - e₁) * (e₂ - e₁) := by
    field_simp
    ring
  have hbc := P.bc hx he₁ he₂ hne hs hs0 hs1 h3
  rw [h0, ← hμ] at hbc
  have huu := smul_right_injective A (mul_ne_zero hμ0 (by simpa using hμ0)) hbc
  have hr : ((e - e₁) / (e₂ - e₁) - 1) / ((e - e₁) / (e₂ - e₁)) ∈ k :=
    div_mem (sub_mem hs (one_mem k)) hs
  have hr0 : ((e - e₁) / (e₂ - e₁) - 1) / ((e - e₁) / (e₂ - e₁)) ≠ 0 := div_ne_zero hs1' hs0
  have hru : P.u (((e - e₁) / (e₂ - e₁) - 1) / ((e - e₁) / (e₂ - e₁))) = 0 := by
    rw [P.u_div hs1' hs0, ← huu, sub_self]
  obtain ⟨N, hN, hpow⟩ := P.exists_pow_eq_one_of_u_eq_zero _ hr hr0 hru
  refine ⟨N, hN, ?_⟩
  convert hpow using 2
  field_simp

/-! #### The three cases -/

/-- Case (a) of notes Lemma 4.1 (generic): `m (x - e) = 0` for all `e ∈ k`. -/
def Generic (x : K) : Prop := ∀ e ∈ k, P.m (x - e) = 0

/-- Case (b) of notes Lemma 4.1 (rational value `e₀`): `e₀ ∈ k` is the unique element of `k` with
`m (x - e₀) ≠ 0`. -/
def HasValue (x e₀ : K) : Prop :=
  e₀ ∈ k ∧ P.m (x - e₀) ≠ 0 ∧ ∀ e ∈ k, e ≠ e₀ → P.m (x - e) = 0

/-- Case (c) of notes Lemma 4.1 (pole): `m (x - e)` is non-zero and independent of `e ∈ k`
(it is then equal to `m x`). -/
def IsPole (x : K) : Prop := P.m x ≠ 0 ∧ ∀ e ∈ k, P.m (x - e) = P.m x

variable {P}

lemma HasValue.mem (h : P.HasValue x e₀) : e₀ ∈ k := h.1

lemma HasValue.m_ne_zero (h : P.HasValue x e₀) : P.m (x - e₀) ≠ 0 := h.2.1

lemma HasValue.m_sub_eq_zero (h : P.HasValue x e₀) (he : e ∈ k) (hne : e ≠ e₀) :
    P.m (x - e) = 0 :=
  h.2.2 e he hne

/-- The rational value is unique. -/
lemma HasValue.unique (h : P.HasValue x e₀) (h' : P.HasValue x e₁) : e₀ = e₁ := by
  by_contra hne
  exact h'.m_ne_zero (h.m_sub_eq_zero h'.mem (Ne.symm hne))

lemma hasValue_iff_existsUnique :
    (∃ e₀, P.HasValue x e₀) ↔ ∃! e₀, e₀ ∈ k ∧ P.m (x - e₀) ≠ 0 := by
  constructor
  · rintro ⟨e₀, h⟩
    exact ⟨e₀, ⟨h.mem, h.m_ne_zero⟩, fun e he ↦ by_contra fun hne ↦ he.2 (h.m_sub_eq_zero he.1 hne)⟩
  · rintro ⟨e₀, ⟨he₀, h₀⟩, huniq⟩
    exact ⟨e₀, he₀, h₀, fun e he hne ↦ by_contra fun h ↦ hne (huniq e ⟨he, h⟩)⟩

lemma IsPole.m_sub (h : P.IsPole x) (he : e ∈ k) : P.m (x - e) = P.m x := h.2 e he

lemma IsPole.m_sub_ne_zero (h : P.IsPole x) (he : e ∈ k) : P.m (x - e) ≠ 0 := by
  rw [h.m_sub he]
  exact h.1

lemma Generic.not_hasValue (h : P.Generic x) : ¬ P.HasValue x e₀ := fun h' ↦
  h'.m_ne_zero (h e₀ h'.mem)

lemma Generic.not_isPole (h : P.Generic x) : ¬ P.IsPole x := fun h' ↦
  h'.m_sub_ne_zero (zero_mem k) (h 0 (zero_mem k))

lemma HasValue.not_isPole (h : P.HasValue x e₀) : ¬ P.IsPole x := fun h' ↦
  h'.m_sub_ne_zero (add_mem h.mem (one_mem k))
    (h.m_sub_eq_zero (add_mem h.mem (one_mem k)) (by simp))

/-- In case (b), `u (x - e) = u (e - e₀)` for `e ∈ k`, `e ≠ e₀` (from (eq:R) for the pair
`(e₀, e)`). -/
theorem HasValue.u_sub (hx : x ∉ k) (h : P.HasValue x e₀) (he : e ∈ k) (hne : e ≠ e₀) :
    P.u (x - e) = P.u (e - e₀) := by
  have r := P.rel hx h.mem he (Ne.symm hne)
  rw [h.m_sub_eq_zero he hne, zero_smul, eq_comm, smul_eq_zero] at r
  exact sub_eq_zero.1 (r.resolve_left h.m_ne_zero)

/-- In case (c), `u (x - e) = u x` for every `e ∈ k` (from (eq:R) for the pair `(0, e)`). -/
theorem IsPole.u_sub (hx : x ∉ k) (h : P.IsPole x) (he : e ∈ k) : P.u (x - e) = P.u x := by
  rcases eq_or_ne e 0 with rfl | he0
  · rw [sub_zero]
  have r := P.rel hx (zero_mem k) he (Ne.symm he0)
  simp only [sub_zero] at r
  rw [h.m_sub he, ← sub_eq_zero, ← smul_sub, smul_eq_zero] at r
  have := sub_eq_zero.1 (r.resolve_left h.1)
  rw [sub_left_inj] at this
  exact this.symm

/-! #### Steps 1 and 2 and the trichotomy (characteristic `0`) -/

section CharZero

variable [CharZero K]

variable (P)

/-- Step 1 of the proof of notes Lemma 4.1 and of Blueprint Lemma 9.10, the independence statement:
for an integer `s ≥ 3`, `u s` and `u (s - 1)` are linearly independent over `ℚ`. (In the notes:
`[s]` and `[s - 1]` are linearly independent in `kˣ ⊗ ℚ` and `u` is injective on it; here this is
derived from hypothesis (i).) -/
theorem linearIndependent_u_natCast {n : ℕ} (hn : 3 ≤ n) :
    LinearIndependent ℚ ![P.u n, P.u (n - 1)] := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, LinearIndependent.pair_iff]
  intro i j hij
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : K) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (by omega : n ≠ 1)
  have hc0 : (n : K) ^ i * ((n : K) - 1) ^ j ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hn0) (zpow_ne_zero _ hn1)
  have hck : (n : K) ^ i * ((n : K) - 1) ^ j ∈ k :=
    mul_mem (k.zpow_mem (natCast_mem k n) i) (k.zpow_mem (sub_mem (natCast_mem k n) (one_mem k)) j)
  have hu : P.u ((n : K) ^ i * ((n : K) - 1) ^ j) = 0 := by
    rw [P.u_mul _ _ (zpow_ne_zero _ hn0) (zpow_ne_zero _ hn1), P.u_zpow hn0, P.u_zpow hn1]
    exact hij
  obtain ⟨N, hN, hcN⟩ := P.exists_pow_eq_one_of_u_eq_zero _ hck hc0 hu
  have hq : ((n : ℚ) ^ i * ((n : ℚ) - 1) ^ j) ^ N = 1 := by
    apply Rat.cast_injective (α := K)
    push_cast
    exact hcN
  exact eq_zero_of_zpow_mul_zpow_pow_eq_one hn hN hq

/-- Step 1 of the proof of notes Lemma 4.1 and of Blueprint Lemma 9.10, the independence statement
in explicit form: for an integer `s ≥ 3` and `a b : ℚ`, `a • u s + b • u (s - 1) = 0` implies
`a = b = 0`. -/
theorem eq_zero_of_smul_u_add_smul_u_eq_zero {n : ℕ} (hn : 3 ≤ n) {a b : ℚ}
    (h : a • P.u n + b • P.u ((n : K) - 1) = 0) : a = 0 ∧ b = 0 :=
  LinearIndependent.pair_iff.1 (P.linearIndependent_u_natCast hn) a b h

/-- Step 1 of the proof of notes Lemma 4.1 and of Blueprint Lemma 9.10: if `m_{e₁} ≠ 0` and
`m_{e₂} ≠ 0`, then `m_{e₁} = m_{e₂} = m_{e₁ + n (e₂ - e₁)}` for every integer `n ≥ 3`. -/
theorem step1 (hx : x ∉ k) (he₁ : e₁ ∈ k) (he₂ : e₂ ∈ k) (hne : e₁ ≠ e₂)
    (h₁ : P.m (x - e₁) ≠ 0) (h₂ : P.m (x - e₂) ≠ 0) {n : ℕ} (hn : 3 ≤ n) :
    P.m (x - (e₁ + n * (e₂ - e₁))) = P.m (x - e₁) ∧
      P.m (x - (e₁ + n * (e₂ - e₁))) = P.m (x - e₂) := by
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : K) ≠ 1 := by exact_mod_cast (by omega : n ≠ 1)
  have hbc := P.bc hx he₁ he₂ hne (natCast_mem k n) hn0 hn1 rfl
  obtain ⟨ha, hb⟩ := P.eq_zero_of_smul_u_add_smul_u_eq_zero hn
    (by rw [neg_smul, ← sub_eq_add_neg, hbc, sub_self] :
      (P.m (x - e₂) * (P.m (x - (e₁ + n * (e₂ - e₁))) - P.m (x - e₁))) • P.u n +
        (-(P.m (x - e₁) * (P.m (x - (e₁ + n * (e₂ - e₁))) - P.m (x - e₂)))) •
          P.u ((n : K) - 1) = 0)
  rw [neg_eq_zero] at hb
  exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 ha).resolve_left h₂),
    sub_eq_zero.1 ((mul_eq_zero.1 hb).resolve_left h₁)⟩

/-- Consequence of Step 1: two non-zero values `m_{e₁}`, `m_{e₂}` are equal. -/
theorem m_eq_of_ne_zero (hx : x ∉ k) (he₁ : e₁ ∈ k) (he₂ : e₂ ∈ k)
    (h₁ : P.m (x - e₁) ≠ 0) (h₂ : P.m (x - e₂) ≠ 0) : P.m (x - e₁) = P.m (x - e₂) := by
  rcases eq_or_ne e₁ e₂ with rfl | hne
  · rfl
  obtain ⟨h, h'⟩ := P.step1 hx he₁ he₂ hne h₁ h₂ (n := 3) le_rfl
  exact h.symm.trans h'

/-- Step 2 of the proof of notes Lemma 4.1 and of Blueprint Lemma 9.10: if `m_e ≠ 0` for two
distinct `e₁, e₂ ∈ k`, then `m_e ≠ 0` for every `e ∈ k`. Otherwise, with `γ = (e₂ - e₁) / (e - e₁)`,
both `1 - γ` and `1 - 3 γ` would be roots of unity (the second by applying the first half to the
pair `(e₁, e₁ + 3 (e₂ - e₁))`, using Step 1). -/
theorem m_ne_zero_of_m_ne_zero (hx : x ∉ k) (he₁ : e₁ ∈ k) (he₂ : e₂ ∈ k) (hne : e₁ ≠ e₂)
    (h₁ : P.m (x - e₁) ≠ 0) (h₂ : P.m (x - e₂) ≠ 0) (he : e ∈ k) : P.m (x - e) ≠ 0 := by
  intro h0
  have hμ := P.m_eq_of_ne_zero hx he₁ he₂ h₁ h₂
  obtain ⟨h3, -⟩ := P.step1 hx he₁ he₂ hne h₁ h₂ (n := 3) le_rfl
  have h21 : e₂ - e₁ ≠ 0 := sub_ne_zero.2 hne.symm
  have he₂' : e₁ + ((3 : ℕ) : K) * (e₂ - e₁) ∈ k :=
    add_mem he₁ (mul_mem (natCast_mem k 3) (sub_mem he₂ he₁))
  have hne' : e₁ ≠ e₁ + ((3 : ℕ) : K) * (e₂ - e₁) := by
    intro h
    have h3' : ((3 : ℕ) : K) ≠ 0 := by exact_mod_cast (by norm_num : (3 : ℕ) ≠ 0)
    exact mul_ne_zero h3' h21 (by linear_combination -h)
  have he1 : e - e₁ ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    exact h₁ h0
  obtain ⟨N₁, hN₁, hp₁⟩ := P.exists_pow_eq_one_of_m_eq_zero hx he₁ he₂ he hne hμ h₁ h0
  obtain ⟨N₃, hN₃, hp₃⟩ :=
    P.exists_pow_eq_one_of_m_eq_zero hx he₁ he₂' he hne' h3.symm h₁ h0
  have hγ : (e₂ - e₁) / (e - e₁) ≠ 0 := div_ne_zero h21 he1
  apply hγ
  refine eq_zero_of_pow_eq_one_of_pow_eq_one hN₁ hN₃ hp₁ ?_
  convert hp₃ using 3
  push_cast
  ring

/-- The trichotomy of notes Lemma 4.1 and Blueprint Lemma 9.10: for `x ∉ k`, `x` is generic, has a
rational value, or is a pole. -/
theorem generic_or_hasValue_or_isPole (hx : x ∉ k) :
    P.Generic x ∨ (∃ e₀, P.HasValue x e₀) ∨ P.IsPole x := by
  by_cases hG : P.Generic x
  · exact Or.inl hG
  simp only [Generic, not_forall] at hG
  obtain ⟨e₁, he₁, h₁⟩ := hG
  by_cases hU : ∀ e ∈ k, e ≠ e₁ → P.m (x - e) = 0
  · exact Or.inr (Or.inl ⟨e₁, he₁, h₁, hU⟩)
  simp only [not_forall] at hU
  obtain ⟨e₂, he₂, hne, h₂⟩ := hU
  have hall (e : K) (he : e ∈ k) : P.m (x - e) = P.m (x - e₁) :=
    P.m_eq_of_ne_zero hx he he₁ (P.m_ne_zero_of_m_ne_zero hx he₁ he₂ (Ne.symm hne) h₁ h₂ he) h₁
  have h0 : P.m x = P.m (x - e₁) := by
    rw [← hall 0 (zero_mem k), sub_zero]
  refine Or.inr (Or.inr ⟨h0 ▸ h₁, fun e he ↦ ?_⟩)
  rw [hall e he, h0]

/-- **Notes Lemma 4.1** (`lem:values`, Rational values); its statements about `m` are
**Blueprint Lemma 9.10** (Rational values). Let `k ⊆ K` be fields of characteristic
`0`, `A` a `ℚ`-vector space and `(m, u)` a `TamePair`: homomorphisms `m : Kˣ → ℚ`, `u : Kˣ → A`
with (i) `m = 0` on `kˣ`, and `u c = 0` for `c ∈ kˣ` only if `c` is a root of unity, and
(ii) `m (1 - z) • u z = m z • u (1 - z)` for `z ≠ 0, 1`. Let `x ∈ K ∖ k`. Then exactly one of the
following holds:

* (a) (generic) `m (x - e) = 0` for all `e ∈ k`;
* (b) (rational value `e₀`) there is a unique `e₀ ∈ k` with `m (x - e₀) ≠ 0`, and then
  `u (x - e) = u (e - e₀)` for all `e ∈ k`, `e ≠ e₀`;
* (c) (pole) `m (x - e)` is non-zero and independent of `e ∈ k`, and then `u (x - e)` is
  independent of `e`. -/
theorem rationalValues (hx : x ∉ k) :
    (P.Generic x ∧ (∀ e₀, ¬ P.HasValue x e₀) ∧ ¬ P.IsPole x) ∨
    ((∃ e₀, P.HasValue x e₀ ∧ ∀ e ∈ k, e ≠ e₀ → P.u (x - e) = P.u (e - e₀)) ∧
      ¬ P.Generic x ∧ ¬ P.IsPole x) ∨
    ((P.IsPole x ∧ ∀ e ∈ k, P.u (x - e) = P.u x) ∧
      ¬ P.Generic x ∧ ∀ e₀, ¬ P.HasValue x e₀) := by
  rcases P.generic_or_hasValue_or_isPole hx with hG | ⟨e₀, hV⟩ | hP
  · exact Or.inl ⟨hG, fun _ ↦ hG.not_hasValue, hG.not_isPole⟩
  · exact Or.inr (Or.inl ⟨⟨e₀, hV, fun _ he hne ↦ hV.u_sub hx he hne⟩,
      fun hG ↦ hG.not_hasValue hV, hV.not_isPole⟩)
  · exact Or.inr (Or.inr ⟨⟨hP, fun _ he ↦ hP.u_sub hx he⟩, fun hG ↦ hG.not_isPole hP,
      fun _ hV ↦ hV.not_isPole hP⟩)

/-! #### Corollary 4.2 (c) -/

variable {P}

/-- Notes Corollary 4.2 (c): if `m x ≠ 0`, then `m (1 - x) ∈ {0, m x}` (with `-x` for `x`, the first
statement of Blueprint Corollary 9.11). -/
theorem m_one_sub_eq_zero_or_eq (hm : P.m x ≠ 0) :
    P.m (1 - x) = 0 ∨ P.m (1 - x) = P.m x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · left
    rw [sub_zero, P.m_one]
  have hx : x ∉ k := fun h ↦ hm (P.m_eq_zero_of_mem x h hx0)
  have hx1 : x - 1 ≠ 0 := sub_ne_zero_of_notMem hx (one_mem k)
  have h1x : P.m (1 - x) = P.m (x - 1) := by rw [← neg_sub, P.m_neg hx1]
  have hm0 : P.m (x - 0) ≠ 0 := by rwa [sub_zero]
  rcases P.generic_or_hasValue_or_isPole hx with hG | ⟨e₀, hV⟩ | hP
  · exact absurd (hG 0 (zero_mem k)) hm0
  · have he₀ : e₀ = 0 := by
      by_contra hne
      exact hm0 (hV.m_sub_eq_zero (zero_mem k) (Ne.symm hne))
    subst he₀
    left
    rw [h1x]
    exact hV.m_sub_eq_zero (one_mem k) one_ne_zero
  · right
    rw [h1x]
    exact hP.m_sub (one_mem k)

/-- Notes Corollary 4.2 (c), for `c x` with `c ∈ kˣ`: if `m x ≠ 0`, then
`m (1 - c x) ∈ {0, m x}`. On every `k`-line through `1` the function `m` takes one value outside
one point. -/
theorem m_one_sub_const_mul_eq_zero_or_eq (hm : P.m x ≠ 0) (hc : c ∈ k) (hc0 : c ≠ 0) :
    P.m (1 - c * x) = 0 ∨ P.m (1 - c * x) = P.m x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · left
    rw [mul_zero, sub_zero, P.m_one]
  have hcx : P.m (c * x) = P.m x := P.m_const_mul hc hc0 hx0
  rw [← hcx]
  exact m_one_sub_eq_zero_or_eq (hcx ▸ hm)

end CharZero

/-! ### Corollary 4.2 (a) and (b) -/

/-- Notes Corollary 4.2 (a): if `x` has the rational value `e ∈ kˣ`, then `m x = 0`. -/
theorem HasValue.m_eq_zero (h : P.HasValue x e) (he0 : e ≠ 0) : P.m x = 0 := by
  rw [← sub_zero x]
  exact h.m_sub_eq_zero (zero_mem k) (Ne.symm he0)

/-- Notes Corollary 4.2 (a): if `x` has the rational value `e ∈ kˣ`, then `u x = u e`: the value
of `ψ x` at `P` is `α` of the value of `x`. -/
theorem HasValue.u_eq (hx : x ∉ k) (h : P.HasValue x e) (he0 : e ≠ 0) : P.u x = P.u e := by
  rw [← sub_zero x, h.u_sub hx (zero_mem k) (Ne.symm he0), zero_sub, P.u_neg he0]

section Affine

variable {d : K}

/-- `m (c x + d - e) = m (x - (e - d) / c)` for `c ∈ kˣ`, `d, e ∈ k`, `x ∉ k`. -/
lemma m_affine_sub (hx : x ∉ k) (hc : c ∈ k) (hc0 : c ≠ 0) (hd : d ∈ k) (he : e ∈ k) :
    P.m (c * x + d - e) = P.m (x - (e - d) / c) := by
  have hmem : (e - d) / c ∈ k := div_mem (sub_mem he hd) hc
  rw [show c * x + d - e = c * (x - (e - d) / c) by field_simp; ring,
    P.m_const_mul hc hc0 (sub_ne_zero_of_notMem hx hmem)]

lemma affine_notMem (hx : x ∉ k) (hc : c ∈ k) (hc0 : c ≠ 0) (hd : d ∈ k) : c * x + d ∉ k := by
  intro h
  apply hx
  have : x = (c * x + d - d) / c := by field_simp; ring
  rw [this]
  exact div_mem (sub_mem h hd) hc

/-- Notes Corollary 4.2 (b), affine maps, case (a): `c x + d` is generic if and only if `x` is. -/
theorem generic_affine_iff (hx : x ∉ k) (hc : c ∈ k) (hc0 : c ≠ 0) (hd : d ∈ k) :
    P.Generic (c * x + d) ↔ P.Generic x := by
  constructor
  · intro h e he
    have := h (c * e + d) (add_mem (mul_mem hc he) hd)
    rwa [P.m_affine_sub hx hc hc0 hd (add_mem (mul_mem hc he) hd),
      show (c * e + d - d) / c = e by field_simp; ring] at this
  · intro h e he
    rw [P.m_affine_sub hx hc hc0 hd he]
    exact h _ (div_mem (sub_mem he hd) hc)

/-- Notes Corollary 4.2 (b), affine maps, case (b): `(c x + d)(P) = c x(P) + d`. -/
theorem hasValue_affine_iff (hx : x ∉ k) (hc : c ∈ k) (hc0 : c ≠ 0) (hd : d ∈ k) :
    P.HasValue (c * x + d) (c * e₀ + d) ↔ P.HasValue x e₀ := by
  have hinv (e : K) : (c * e + d - d) / c = e := by field_simp; ring
  constructor
  · rintro ⟨he₀, h₀, h⟩
    have he₀' : e₀ ∈ k := by
      rw [← hinv e₀]
      exact div_mem (sub_mem he₀ hd) hc
    refine ⟨he₀', ?_, fun e he hne ↦ ?_⟩
    · rwa [P.m_affine_sub hx hc hc0 hd he₀, hinv] at h₀
    · have hce : c * e + d ∈ k := add_mem (mul_mem hc he) hd
      have := h _ hce (fun h' ↦ hne (by simpa [hc0] using h'))
      rwa [P.m_affine_sub hx hc hc0 hd hce, hinv] at this
  · rintro ⟨he₀, h₀, h⟩
    have hce₀ : c * e₀ + d ∈ k := add_mem (mul_mem hc he₀) hd
    refine ⟨hce₀, ?_, fun e he hne ↦ ?_⟩
    · rwa [P.m_affine_sub hx hc hc0 hd hce₀, hinv]
    · rw [P.m_affine_sub hx hc hc0 hd he]
      refine h _ (div_mem (sub_mem he hd) hc) fun h' ↦ hne ?_
      rw [← h']
      field_simp
      ring

/-- Notes Corollary 4.2 (b), affine maps, case (c): `c x + d` is a pole if and only if `x` is. -/
theorem isPole_affine_iff (hx : x ∉ k) (hc : c ∈ k) (hc0 : c ≠ 0) (hd : d ∈ k) :
    P.IsPole (c * x + d) ↔ P.IsPole x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ zero_mem k)
  have hm : P.m (c * x + d) = P.m (x - -d / c) := by
    rw [← sub_zero (c * x + d), P.m_affine_sub hx hc hc0 hd (zero_mem k), zero_sub]
  constructor
  · rintro ⟨h0, h⟩
    have hmx : P.m x = P.m (c * x + d) := by
      rw [← h (d) hd, show c * x + d - d = c * x by ring, P.m_const_mul hc hc0 hx0]
    refine ⟨hmx ▸ h0, fun e he ↦ ?_⟩
    have := h (c * e + d) (add_mem (mul_mem hc he) hd)
    rw [P.m_affine_sub hx hc hc0 hd (add_mem (mul_mem hc he) hd),
      show (c * e + d - d) / c = e by field_simp; ring] at this
    rw [this, hmx]
  · rintro ⟨h0, h⟩
    have hmx : P.m (c * x + d) = P.m x := by
      rw [hm, h _ (div_mem (neg_mem hd) hc)]
    refine ⟨hmx ▸ h0, fun e he ↦ ?_⟩
    rw [P.m_affine_sub hx hc hc0 hd he, h _ (div_mem (sub_mem he hd) hc), hmx]

end Affine

section Inv

/-- `m (x⁻¹ - e) = m (x - e⁻¹) - m x` for `e ∈ kˣ`, `x ∉ k`. -/
lemma m_inv_sub (hx : x ∉ k) (he : e ∈ k) (he0 : e ≠ 0) :
    P.m (x⁻¹ - e) = P.m (x - e⁻¹) - P.m x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ zero_mem k)
  have hxe := sub_ne_zero_of_notMem hx (inv_mem he)
  rw [show x⁻¹ - e = (-e) * (x - e⁻¹) / x by field_simp; ring,
    P.m_div (mul_ne_zero (neg_ne_zero.2 he0) hxe) hx0,
    P.m_const_mul (neg_mem he) (neg_ne_zero.2 he0) hxe]

lemma inv_notMem (hx : x ∉ k) : x⁻¹ ∉ k := fun h ↦ hx (by simpa using inv_mem h)

lemma Generic.inv (hx : x ∉ k) (h : P.Generic x) : P.Generic x⁻¹ := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ zero_mem k)
  have hm : P.m x = 0 := by simpa using h 0 (zero_mem k)
  intro e he
  rcases eq_or_ne e 0 with rfl | he0
  · rw [sub_zero, P.m_inv hx0, hm, neg_zero]
  · rw [P.m_inv_sub hx he he0, h _ (inv_mem he), hm, sub_zero]

/-- Notes Corollary 4.2 (b), inversion, case (a): `x⁻¹` is generic if and only if `x` is. -/
theorem generic_inv_iff (hx : x ∉ k) : P.Generic x⁻¹ ↔ P.Generic x :=
  ⟨fun h ↦ by simpa using h.inv (inv_notMem hx), fun h ↦ h.inv hx⟩

lemma HasValue.inv (hx : x ∉ k) (h : P.HasValue x e) (he0 : e ≠ 0) : P.HasValue x⁻¹ e⁻¹ := by
  have hm : P.m x = 0 := h.m_eq_zero he0
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ zero_mem k)
  refine ⟨inv_mem h.mem, ?_, fun e' he' hne ↦ ?_⟩
  · rw [P.m_inv_sub hx (inv_mem h.mem) (inv_ne_zero he0), inv_inv, hm, sub_zero]
    exact h.m_ne_zero
  · rcases eq_or_ne e' 0 with rfl | he'0
    · rw [sub_zero, P.m_inv hx0, hm, neg_zero]
    · rw [P.m_inv_sub hx he' he'0, hm, sub_zero]
      exact h.m_sub_eq_zero (inv_mem he') fun h' ↦ hne (by rw [← h', inv_inv])

/-- Notes Corollary 4.2 (b), inversion, case (b) with `e ≠ 0`: `(1 / x)(P) = 1 / x(P)`. -/
theorem hasValue_inv_iff (hx : x ∉ k) (he0 : e ≠ 0) : P.HasValue x⁻¹ e⁻¹ ↔ P.HasValue x e :=
  ⟨fun h ↦ by simpa using h.inv (inv_notMem hx) (inv_ne_zero he0), fun h ↦ h.inv hx he0⟩

/-- Notes Corollary 4.2 (b), inversion: `x⁻¹` has the rational value `0` if and only if `x` is a
pole (`1 / ∞ = 0`). -/
theorem hasValue_inv_zero_iff (hx : x ∉ k) : P.HasValue x⁻¹ 0 ↔ P.IsPole x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ zero_mem k)
  constructor
  · rintro ⟨-, h₀, h⟩
    rw [sub_zero, P.m_inv hx0, neg_ne_zero] at h₀
    refine ⟨h₀, fun e he ↦ ?_⟩
    rcases eq_or_ne e 0 with rfl | he0
    · rw [sub_zero]
    · have := h e⁻¹ (inv_mem he) (inv_ne_zero he0)
      rw [P.m_inv_sub hx (inv_mem he) (inv_ne_zero he0), inv_inv, sub_eq_zero] at this
      exact this
  · rintro ⟨h₀, h⟩
    refine ⟨zero_mem k, ?_, fun e he he0 ↦ ?_⟩
    · rw [sub_zero, P.m_inv hx0, neg_ne_zero]
      exact h₀
    · rw [P.m_inv_sub hx he he0, h _ (inv_mem he), sub_self]

/-- Notes Corollary 4.2 (b), inversion: `x⁻¹` is a pole if and only if `x` has the rational value
`0` (`1 / 0 = ∞`). -/
theorem isPole_inv_iff (hx : x ∉ k) : P.IsPole x⁻¹ ↔ P.HasValue x 0 := by
  simpa using (hasValue_inv_zero_iff (P := P) (inv_notMem hx)).symm

end Inv

/-! ### Bundled homomorphisms -/

section Units

open Classical in
/-- A `TamePair` from bundled homomorphisms `m : Additive Kˣ →+ ℚ` and `u : Additive Kˣ →+ A`
(extended by `0` at `0`). The hypotheses `h0` and `h1` are (i), `h2` is (ii). -/
noncomputable def ofAddMonoidHom (m : Additive Kˣ →+ ℚ) (u : Additive Kˣ →+ A)
    (h0 : ∀ c : Kˣ, (c : K) ∈ k → m (.ofMul c) = 0)
    (h1 : ∀ c : Kˣ, (c : K) ∈ k → u (.ofMul c) = 0 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1)
    (h2 : ∀ (z : Kˣ) (hz : (1 : K) - z ≠ 0),
      m (.ofMul (Units.mk0 (1 - z) hz)) • u (.ofMul z) =
        m (.ofMul z) • u (.ofMul (Units.mk0 (1 - z) hz))) :
    TamePair K k A where
  m x := if hx : x = 0 then 0 else m (.ofMul (Units.mk0 x hx))
  u x := if hx : x = 0 then 0 else u (.ofMul (Units.mk0 x hx))
  m_mul x y hx hy := by
    simp only [mul_ne_zero hx hy, hx, hy, dite_false, ← map_add, ← ofMul_mul, Units.mk0_mul]
  u_mul x y hx hy := by
    simp only [mul_ne_zero hx hy, hx, hy, dite_false, ← map_add, ← ofMul_mul, Units.mk0_mul]
  m_eq_zero_of_mem c hc hc0 := by
    simp only [hc0, dite_false]
    exact h0 _ hc
  exists_pow_eq_one_of_u_eq_zero c hc hc0 hu := by
    simp only [hc0, dite_false] at hu
    obtain ⟨n, hn, h⟩ := h1 _ hc hu
    exact ⟨n, hn, by simpa using congrArg Units.val h⟩
  m_one_sub_smul_u z hz0 hz1 := by
    have h1z : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
    simp only [hz0, h1z, dite_false]
    exact h2 (Units.mk0 z hz0) h1z

end Units

end TamePair

end MilnorAlgDep
