module

public import MilnorAlgDep.Milnor.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Torsion
public import TauCeti.RingTheory.MilnorK.Basic

/-!
# Tate's theorem: the rational `K₂` of `ℚ` vanishes

Work package K5 of the Kronecker programme (issue #35): `ℚ ⊗ K₂(ℚ) = 0`, that is, every symbol
`{a, b}` of two non-zero rational numbers vanishes in the rational Milnor ring
`MilnorKQ (⊥ : Subgroup ℚˣ) = ℚ ⊗ K^M_*(ℚ)`. This is the rational form of Tate's computation of
`K₂(ℚ)` (Milnor, *Introduction to algebraic K-theory*, §11): `K₂(ℚ)` is a torsion group.

## The proof (Tate)

Only bilinearity and the Steinberg relation are used, so we prove an abstract statement about a
*Steinberg symbol on `ℚ`*: a function `s` of two non-zero rational numbers with values in an
abelian group `W`, additive in each variable, with `s a b = 0` whenever `a + b = 1`
(`Tate.IsSteinbergSymbol`; we extend `s` by zero to all of `ℚ × ℚ` to avoid carrying units around).
If `W` is torsion-free then `s = 0` (`Tate.IsSteinbergSymbol.eq_zero`):

* the formal consequences of the Steinberg relation: `{a, -a} = 0`, `{a, b} = -{b, a}`, and
  `2 {-1, b} = 0`, hence `{-1, b} = 0` and `{-a, b} = {a, b}`;
* by induction on `n`, all symbols `{a, b}` of positive integers `a, b < n` vanish
  (`Tate.IsSteinbergSymbol.natCast_eq_zero_of_lt`). In the step it suffices to show `{x, n} = 0`
  for `0 < x < n`. If `n = d e` is composite this is bilinearity. If `n = p` is prime, the key
  lemma (`Tate.IsSteinbergSymbol.key`) says that `{x, p} + {y, p} = {z, p}` whenever
  `0 < x, y, z < p` and `x y = z + k p` with `0 ≤ k < p`: for `k = 0` this is bilinearity, and
  for `k ≥ 1` it is the Steinberg relation for `z / (x y) + k p / (x y) = 1`, all of whose
  terms without `p` vanish by induction. Iterating along the powers of `x` modulo `p` gives
  `{x ^ j mod p, p} = j {x, p}`, and Fermat's little theorem `x ^ (p - 1) ≡ 1` gives
  `(p - 1) {x, p} = {1, p} = 0`, so `{x, p} = 0` (`Tate.IsSteinbergSymbol.natCast_prime_eq_zero`);
* every non-zero rational number is `± m / n` with `m, n` positive integers.

For an arbitrary abelian group `W`, applying this to `W` modulo its torsion subgroup shows that
every value of a Steinberg symbol on `ℚ` is torsion (`Tate.steinberg_rat_torsion`).

## Main statements

* `MilnorKQ.symbol_rat_eq_zero`: `{a, b} = 0` in `MilnorKQ H` for all `a, b : ℚˣ` (for every
  subgroup `H ≤ ℚˣ`, in particular for `H = ⊥`, where `MilnorKQ ⊥ = ℚ ⊗ K^M_*(ℚ)`).
* `MilnorKQ.grade_rat_eq_bot`: the degree `n` part of `MilnorKQ H` is `0` for `n ≥ 2`.
* `MilnorKQ.symbol_algebraMap_rat_eq_zero`, `MilnorKQ.symbol_eq_zero_of_mem_range_ratCast`: for a
  field `K` of characteristic zero, the symbol of the images of two non-zero rational numbers
  vanishes in `MilnorKQ H` for every subgroup `H ≤ Kˣ` (functoriality along `ℚ → K`).
* `Tate.tauCeti_symbol_rat_torsion`, `Tate.tauCeti_degree_two_rat_torsion`: the integral form for
  Tau Ceti's Milnor ring `TauCeti.MilnorK ℚ`: every element of degree two is torsion.
-/

@[expose] public section

namespace MilnorAlgDep

namespace Tate

variable {W : Type*} [AddCommGroup W]

/-- A *Steinberg symbol on `ℚ`* with values in an abelian group `W`: a function `s : ℚ → ℚ → W`
which is additive in each variable on non-zero rational numbers and satisfies the Steinberg
relation `s a b = 0` for non-zero `a, b` with `a + b = 1`. A biadditive function on `ℚˣ × ℚˣ`
with the Steinberg relation, extended by zero, is one (`Tate.isSteinbergSymbol_extendByZero`).
(Work package K5 of the Kronecker programme, issue #35.) -/
structure IsSteinbergSymbol (s : ℚ → ℚ → W) : Prop where
  mul_left {a b : ℚ} (c : ℚ) : a ≠ 0 → b ≠ 0 → s (a * b) c = s a c + s b c
  mul_right (a : ℚ) {b c : ℚ} : b ≠ 0 → c ≠ 0 → s a (b * c) = s a b + s a c
  steinberg {a b : ℚ} : a ≠ 0 → b ≠ 0 → a + b = 1 → s a b = 0

namespace IsSteinbergSymbol

variable {s : ℚ → ℚ → W} (hs : IsSteinbergSymbol s)
include hs

/-! ### Formal consequences of the Steinberg relation -/

theorem one_left (b : ℚ) : s 1 b = 0 := by
  have h := hs.mul_left b one_ne_zero one_ne_zero
  rw [one_mul] at h
  simpa using h

theorem one_right (a : ℚ) : s a 1 = 0 := by
  have h := hs.mul_right a one_ne_zero one_ne_zero
  rw [one_mul] at h
  simpa using h

theorem inv_left {a : ℚ} (ha : a ≠ 0) (b : ℚ) : s a⁻¹ b = -s a b := by
  have h := hs.mul_left b ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, hs.one_left] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, ← h]

theorem inv_right (a : ℚ) {b : ℚ} (hb : b ≠ 0) : s a b⁻¹ = -s a b := by
  have h := hs.mul_right a hb (inv_ne_zero hb)
  rw [mul_inv_cancel₀ hb, hs.one_right] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, ← h]

theorem div_left {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℚ) : s (a / b) c = s a c - s b c := by
  rw [div_eq_mul_inv, hs.mul_left c ha (inv_ne_zero hb), hs.inv_left hb, sub_eq_add_neg]

theorem div_right (a : ℚ) {b c : ℚ} (hb : b ≠ 0) (hc : c ≠ 0) : s a (b / c) = s a b - s a c := by
  rw [div_eq_mul_inv, hs.mul_right a hb (inv_ne_zero hc), hs.inv_right a hc, sub_eq_add_neg]

/-- `{a, -a} = 0`: write `-a = (1 - a) / (1 - a⁻¹)`. -/
theorem neg_self {a : ℚ} (ha : a ≠ 0) : s a (-a) = 0 := by
  by_cases h1 : a = 1
  · subst h1
    exact hs.one_left _
  have h1' : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h2 : 1 - a⁻¹ ≠ 0 := sub_ne_zero.2 fun h ↦ h1 (inv_eq_one.1 h.symm)
  have e : -a = (1 - a) / (1 - a⁻¹) := by
    field_simp
    ring
  have h3 : s a (1 - a⁻¹) = 0 := by
    have h := hs.inv_left (inv_ne_zero ha) (1 - a⁻¹)
    rw [inv_inv] at h
    rw [h, hs.steinberg (inv_ne_zero ha) h2 (by ring), neg_zero]
  rw [e, hs.div_right a h1' h2, hs.steinberg ha h1' (by ring), h3, sub_zero]

/-- Antisymmetry: `{a, b} + {b, a} = 0`, from `{a b, -a b} = 0`. -/
theorem add_swap {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : s a b + s b a = 0 := by
  have h := hs.neg_self (mul_ne_zero ha hb)
  have h1 : s a (-(a * b)) = s a b := by
    rw [show -(a * b) = -a * b by ring, hs.mul_right a (neg_ne_zero.2 ha) hb, hs.neg_self ha,
      zero_add]
  have h2 : s b (-(a * b)) = s b a := by
    rw [show -(a * b) = a * -b by ring, hs.mul_right b ha (neg_ne_zero.2 hb), hs.neg_self hb,
      add_zero]
  rwa [hs.mul_left _ ha hb, h1, h2] at h

theorem swap {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : s b a = -s a b := by
  rw [eq_neg_iff_add_eq_zero]
  exact hs.add_swap hb ha

theorem two_nsmul_neg_one_left (b : ℚ) : 2 • s (-1) b = 0 := by
  have h := hs.mul_left b (neg_ne_zero.2 one_ne_zero) (neg_ne_zero.2 one_ne_zero)
  rw [neg_one_mul, neg_neg, hs.one_left] at h
  rw [two_nsmul, ← h]

theorem two_nsmul_neg_one_right (a : ℚ) : 2 • s a (-1) = 0 := by
  have h := hs.mul_right a (neg_ne_zero.2 one_ne_zero) (neg_ne_zero.2 one_ne_zero)
  rw [neg_one_mul, neg_neg, hs.one_right] at h
  rw [two_nsmul, ← h]

/-! ### The key lemma -/

/-- The key lemma of Tate's proof. Suppose that all symbols `{u, v}` of positive integers
`u, v < p` vanish. If `0 < x, y, z < p` and `x y = z + k p` with `k < p`, then
`{z, p} = {x, p} + {y, p}`. For `k = 0` this is bilinearity; for `k > 0` it is the Steinberg
relation for `z / (x y) + k p / (x y) = 1`. -/
theorem key {p x y z k : ℕ} (IH : ∀ u v : ℕ, 0 < u → u < p → 0 < v → v < p → s u v = 0)
    (hx : 0 < x) (hxp : x < p) (hy : 0 < y) (hyp : y < p) (hz : 0 < z) (hzp : z < p)
    (hkp : k < p) (h : x * y = z + k * p) : s z p = s x p + s y p := by
  have hp : 0 < p := hx.trans hxp
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have hz' : (z : ℚ) ≠ 0 := by positivity
  have hp' : (p : ℚ) ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [zero_mul, add_zero] at h
    rw [← h, Nat.cast_mul, hs.mul_left _ hx' hy']
  have hk' : (k : ℚ) ≠ 0 := by positivity
  have hxy : (x : ℚ) * y ≠ 0 := mul_ne_zero hx' hy'
  have hkp' : (k : ℚ) * p ≠ 0 := mul_ne_zero hk' hp'
  have hab : (z : ℚ) / (x * y) + k * p / (x * y) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hxy]
    exact_mod_cast h.symm
  have h0 := hs.steinberg (div_ne_zero hz' hxy) (div_ne_zero hkp' hxy) hab
  have hA (w : ℚ) : s ((z : ℚ) / (x * y)) w = s z w - (s x w + s y w) := by
    rw [hs.div_left hz' hxy, hs.mul_left w hx' hy']
  rw [hs.div_right _ hkp' hxy, hs.mul_right _ hk' hp', hs.mul_right _ hx' hy', hA, hA, hA, hA,
    IH z k hz hzp hk hkp, IH x k hx hxp hk hkp, IH y k hy hyp hk hkp,
    IH z x hz hzp hx hxp, IH x x hx hxp hx hxp, IH y x hy hyp hx hxp,
    IH z y hz hzp hy hyp, IH x y hx hxp hy hyp, IH y y hy hyp hy hyp] at h0
  rw [← sub_eq_zero, ← h0]
  abel

/-! ### Torsion-free values -/

section TorsionFree

variable (htf : ∀ n : ℕ, 0 < n → ∀ w : W, n • w = 0 → w = 0)
include htf

theorem neg_one_left (b : ℚ) : s (-1) b = 0 :=
  htf 2 two_pos _ (hs.two_nsmul_neg_one_left b)

theorem neg_one_right (a : ℚ) : s a (-1) = 0 :=
  htf 2 two_pos _ (hs.two_nsmul_neg_one_right a)

theorem neg_left {a : ℚ} (ha : a ≠ 0) (b : ℚ) : s (-a) b = s a b := by
  rw [neg_eq_neg_one_mul, hs.mul_left b (neg_ne_zero.2 one_ne_zero) ha, hs.neg_one_left htf,
    zero_add]

theorem neg_right (a : ℚ) {b : ℚ} (hb : b ≠ 0) : s a (-b) = s a b := by
  rw [neg_eq_neg_one_mul, hs.mul_right a (neg_ne_zero.2 one_ne_zero) hb, hs.neg_one_right htf,
    zero_add]

theorem self_eq_zero {a : ℚ} (ha : a ≠ 0) : s a a = 0 :=
  htf 2 two_pos _ (by rw [two_nsmul]; exact hs.add_swap ha ha)

/-- Suppose that all symbols `{u, v}` of positive integers `u, v < p` vanish, `p` prime. Then
`{x, p} = 0` for `0 < x < p`: by the key lemma `{x ^ j mod p, p} = j {x, p}`, and
`x ^ (p - 1) ≡ 1 (mod p)` by Fermat's little theorem. -/
theorem natCast_prime_eq_zero {p x : ℕ} (hp : p.Prime)
    (IH : ∀ u v : ℕ, 0 < u → u < p → 0 < v → v < p → s u v = 0) (hx : 0 < x) (hxp : x < p) :
    s x p = 0 := by
  have hpx : ¬p ∣ x := Nat.not_dvd_of_pos_of_lt hx hxp
  have hpos (j : ℕ) : 0 < x ^ j % p :=
    Nat.pos_of_ne_zero fun h ↦ hpx (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
  have hlt (j : ℕ) : x ^ j % p < p := Nat.mod_lt _ hp.pos
  have hstep (j : ℕ) : s ((x ^ j % p : ℕ) : ℚ) p = j • s x p := by
    induction j with
    | zero => rw [pow_zero, Nat.mod_eq_of_lt hp.one_lt, Nat.cast_one, hs.one_left, zero_nsmul]
    | succ j ih =>
      have hmod : x ^ j % p * x % p = x ^ (j + 1) % p := by rw [Nat.mod_mul_mod, pow_succ]
      have hdiv : x ^ j % p * x / p < p := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' (hlt j) hxp)
      have h := hs.key IH (hpos j) (hlt j) hx hxp (hpos (j + 1)) (hlt (j + 1)) hdiv
        (by rw [← hmod]; exact (Nat.mod_add_div' _ p).symm)
      rw [h, ih, succ_nsmul]
  have hferm : x ^ (p - 1) % p = 1 := by
    have h := Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.2 hpx).symm)
    rwa [Nat.totient_prime hp, Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at h
  have h := hstep (p - 1)
  rw [hferm, Nat.cast_one, hs.one_left] at h
  exact htf (p - 1) (Nat.sub_pos_of_lt hp.one_lt) _ h.symm

/-- All symbols `{a, b}` of positive integers `a, b < n` vanish, by induction on `n`. -/
theorem natCast_eq_zero_of_lt (n : ℕ) :
    ∀ a b : ℕ, 0 < a → a < n → 0 < b → b < n → s a b = 0 := by
  induction n with
  | zero => exact fun a _ _ ha ↦ absurd ha (Nat.not_lt_zero a)
  | succ n IH =>
    -- the symbols `{b, n}` with `0 < b < n` vanish
    have hC (b : ℕ) (hb : 0 < b) (hbn : b < n) : s b n = 0 := by
      have hn2 : 2 ≤ n := by omega
      by_cases hp : n.Prime
      · exact hs.natCast_prime_eq_zero htf hp IH hb hbn
      obtain ⟨d, e, hd, he, rfl⟩ := (Nat.not_prime_iff_exists_mul_eq hn2).1 hp
      have hd0 : 0 < d := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn2
      have he0 : 0 < e := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn2
      rw [Nat.cast_mul, hs.mul_right _ (by positivity) (by positivity), IH b d hb hbn hd0 hd,
        IH b e hb hbn he0 he, add_zero]
    intro a b ha han hb hbn
    rcases Nat.lt_succ_iff_lt_or_eq.1 han with han | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hbn with hbn | rfl
    · exact IH a b ha han hb hbn
    · exact hC a ha han
    · rw [hs.swap (by positivity) (by positivity), hC b hb hbn, neg_zero]
    · exact hs.self_eq_zero htf (by positivity)

theorem natCast_eq_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : s a b = 0 :=
  hs.natCast_eq_zero_of_lt htf (max a b + 1) a b ha (by omega) hb (by omega)

/-- If `{n, b} = 0` for all positive integers `n`, then `{a, b} = 0` for all `a ≠ 0`: write
`a = ± m / n`. -/
theorem eq_zero_of_natCast_left {b : ℚ} (h : ∀ n : ℕ, 0 < n → s n b = 0) {a : ℚ} (ha : a ≠ 0) :
    s a b = 0 := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  have hnum' : (a.num : ℚ) ≠ 0 := Int.cast_ne_zero.2 hnum
  have hden : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 a.den_ne_zero
  have habs : ((a.num.natAbs : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hnum)
  rw [← Rat.num_div_den a, hs.div_left hnum' hden, h a.den a.den_pos, sub_zero]
  rcases Int.natAbs_eq a.num with e | e
  · rw [e, Int.cast_natCast]
    exact h _ (Int.natAbs_pos.2 hnum)
  · rw [e, Int.cast_neg, Int.cast_natCast, hs.neg_left htf habs]
    exact h _ (Int.natAbs_pos.2 hnum)

/-- If `{a, n} = 0` for all positive integers `n`, then `{a, b} = 0` for all `b ≠ 0`. -/
theorem eq_zero_of_natCast_right {a : ℚ} (h : ∀ n : ℕ, 0 < n → s a n = 0) {b : ℚ} (hb : b ≠ 0) :
    s a b = 0 := by
  have hnum : b.num ≠ 0 := Rat.num_ne_zero.2 hb
  have hnum' : (b.num : ℚ) ≠ 0 := Int.cast_ne_zero.2 hnum
  have hden : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 b.den_ne_zero
  have habs : ((b.num.natAbs : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hnum)
  rw [← Rat.num_div_den b, hs.div_right a hnum' hden, h b.den b.den_pos, sub_zero]
  rcases Int.natAbs_eq b.num with e | e
  · rw [e, Int.cast_natCast]
    exact h _ (Int.natAbs_pos.2 hnum)
  · rw [e, Int.cast_neg, Int.cast_natCast, hs.neg_right htf a habs]
    exact h _ (Int.natAbs_pos.2 hnum)

/-- **Tate's theorem**, abstract torsion-free form: a Steinberg symbol on `ℚ` with values in a
torsion-free abelian group vanishes. (Work package K5 of the Kronecker programme, issue #35;
Milnor, *Introduction to algebraic K-theory*, §11.) -/
theorem eq_zero {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : s a b = 0 :=
  hs.eq_zero_of_natCast_left htf
    (fun _ hn ↦ hs.eq_zero_of_natCast_right htf (fun _ hm ↦ hs.natCast_eq_zero htf hn hm) hb) ha

end TorsionFree

end IsSteinbergSymbol

/-! ### Symbols on units -/

/-- The extension by zero `ℚ → ℚ → W` of a function `s : ℚˣ → ℚˣ → W`. -/
noncomputable def extendByZero (s : ℚˣ → ℚˣ → W) (a b : ℚ) : W :=
  if h : a ≠ 0 ∧ b ≠ 0 then s (Units.mk0 a h.1) (Units.mk0 b h.2) else 0

theorem extendByZero_coe (s : ℚˣ → ℚˣ → W) (a b : ℚˣ) : extendByZero s a b = s a b := by
  rw [extendByZero, dite_eq_left ⟨a.ne_zero, b.ne_zero⟩, Units.mk0_val, Units.mk0_val]

/-- A biadditive function on `ℚˣ × ℚˣ` satisfying the Steinberg relation, extended by zero, is a
Steinberg symbol on `ℚ`. -/
theorem isSteinbergSymbol_extendByZero {s : ℚˣ → ℚˣ → W}
    (hl : ∀ a b c, s (a * b) c = s a c + s b c) (hr : ∀ a b c, s a (b * c) = s a b + s a c)
    (hst : ∀ a b : ℚˣ, (a : ℚ) + b = 1 → s a b = 0) : IsSteinbergSymbol (extendByZero s) where
  mul_left {a b} c ha hb := by
    by_cases hc : c = 0
    · simp [extendByZero, hc]
    · rw [extendByZero, extendByZero, extendByZero, dite_eq_left ⟨mul_ne_zero ha hb, hc⟩,
        dite_eq_left ⟨ha, hc⟩, dite_eq_left ⟨hb, hc⟩, Units.mk0_mul, hl]
  mul_right a {b c} hb hc := by
    by_cases ha : a = 0
    · simp [extendByZero, ha]
    · rw [extendByZero, extendByZero, extendByZero, dite_eq_left ⟨ha, mul_ne_zero hb hc⟩,
        dite_eq_left ⟨ha, hb⟩, dite_eq_left ⟨ha, hc⟩, Units.mk0_mul, hr]
  steinberg {a b} ha hb hab := by
    rw [extendByZero, dite_eq_left ⟨ha, hb⟩]
    exact hst _ _ hab

/-- **Tate's theorem**, abstract torsion-free form for units: a function `s : ℚˣ → ℚˣ → W` into a
torsion-free abelian group which is additive in each variable and satisfies the Steinberg relation
vanishes identically. (Work package K5 of the Kronecker programme, issue #35; Milnor,
*Introduction to algebraic K-theory*, §11.) -/
theorem steinberg_rat_eq_zero (htf : ∀ n : ℕ, 0 < n → ∀ w : W, n • w = 0 → w = 0)
    {s : ℚˣ → ℚˣ → W} (hl : ∀ a b c, s (a * b) c = s a c + s b c)
    (hr : ∀ a b c, s a (b * c) = s a b + s a c) (hst : ∀ a b : ℚˣ, (a : ℚ) + b = 1 → s a b = 0)
    (a b : ℚˣ) : s a b = 0 := by
  rw [← extendByZero_coe s a b]
  exact (isSteinbergSymbol_extendByZero hl hr hst).eq_zero htf a.ne_zero b.ne_zero

/-- An abelian group modulo its torsion subgroup is torsion-free. -/
theorem nsmul_eq_zero_quotient_torsion {n : ℕ} (hn : 0 < n) (w : W ⧸ AddCommGroup.torsion W)
    (h : n • w = 0) : w = 0 := by
  induction w using QuotientAddGroup.induction_on with
  | H w =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddCommGroup.mem_torsion,
      isOfFinAddOrder_iff_nsmul_eq_zero] at h
    obtain ⟨m, hm, hmw⟩ := h
    rw [QuotientAddGroup.eq_zero_iff, AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨m * n, Nat.mul_pos hm hn, by rw [mul_nsmul', hmw]⟩

/-- **Tate's theorem**, abstract integral form: every value of a function `s : ℚˣ → ℚˣ → W` into
an abelian group which is additive in each variable and satisfies the Steinberg relation is
torsion. (Work package K5 of the Kronecker programme, issue #35; Milnor, *Introduction to algebraic
K-theory*, §11.) -/
theorem steinberg_rat_torsion {s : ℚˣ → ℚˣ → W} (hl : ∀ a b c, s (a * b) c = s a c + s b c)
    (hr : ∀ a b c, s a (b * c) = s a b + s a c) (hst : ∀ a b : ℚˣ, (a : ℚ) + b = 1 → s a b = 0)
    (a b : ℚˣ) : ∃ n : ℕ, 0 < n ∧ n • s a b = 0 := by
  let π := QuotientAddGroup.mk' (AddCommGroup.torsion W)
  have h := steinberg_rat_eq_zero (fun _ hn ↦ nsmul_eq_zero_quotient_torsion hn)
    (s := fun a b ↦ π (s a b)) (fun a b c ↦ by simp only [hl, map_add])
    (fun a b c ↦ by simp only [hr, map_add]) (fun a b hab ↦ by simp only [hst a b hab, map_zero])
    a b
  rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddCommGroup.mem_torsion,
    isOfFinAddOrder_iff_nsmul_eq_zero] at h

end Tate

/-! ### The rational Milnor ring of `ℚ` -/

namespace MilnorKQ

open VOf

/-- **Tate's theorem** (rational form): every symbol `{a, b}` of two non-zero rational numbers
vanishes in `MilnorKQ H`, for every subgroup `H ≤ ℚˣ`. For `H = ⊥` this says `ℚ ⊗ K₂(ℚ) = 0`.
(Work package K5 of the Kronecker programme, issue #35; Milnor, *Introduction to algebraic
K-theory*, §11.) -/
theorem symbol_rat_eq_zero (H : Subgroup ℚˣ) (a b : ℚˣ) : symbol H a b = 0 := by
  refine Tate.steinberg_rat_eq_zero (fun n hn w hw ↦ ?_) (fun a b c ↦ ?_) (fun a b c ↦ ?_)
    (fun a b hab ↦ symbol_eq_zero H hab) a b
  · rw [← Nat.cast_smul_eq_nsmul ℚ] at hw
    exact (smul_eq_zero.1 hw).resolve_left (Nat.cast_ne_zero.2 hn.ne')
  · rw [symbol, symbol, symbol, cls_mul, map_add, add_mul]
  · rw [symbol, symbol, symbol, cls_mul, map_add, mul_add]

/-- The product of two elements of degree one of `MilnorKQ H` vanishes, for every subgroup
`H ≤ ℚˣ`. -/
theorem ι_mul_ι_rat_eq_zero {H : Subgroup ℚˣ} (v w : VOf H) : ι H v * ι H w = 0 := by
  obtain ⟨m, a, -, rfl⟩ := exists_eq_inv_smul_cls v
  obtain ⟨n, b, -, rfl⟩ := exists_eq_inv_smul_cls w
  rw [map_smul, map_smul, smul_mul_smul_comm, ← symbol, symbol_rat_eq_zero, smul_zero]

/-- **Tate's theorem** (rational form, graded version): the degree `n` part of `MilnorKQ H`
vanishes for `n ≥ 2`, for every subgroup `H ≤ ℚˣ`; for `H = ⊥` this says `ℚ ⊗ K^M_n(ℚ) = 0`.
(Work package K5 of the Kronecker programme, issue #35; Milnor, *Introduction to algebraic
K-theory*, §11.) -/
theorem grade_rat_eq_bot (H : Subgroup ℚˣ) {n : ℕ} (hn : 2 ≤ n) : grade H n = ⊥ := by
  have h2 : grade H 2 = ⊥ := by
    refine eq_bot_iff.2 ?_
    rw [grade, pow_two, Submodule.mul_le]
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    exact (Submodule.mem_bot ℚ).2 (ι_mul_ι_rat_eq_zero v w)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [grade, pow_add, ← grade, h2, Submodule.bot_mul]

variable {K : Type*} [Field K] [CharZero K]

/-- Tate's theorem in a field `K` of characteristic zero: the symbol of the images in `K` of two
non-zero rational numbers vanishes in `MilnorKQ H`, for every subgroup `H ≤ Kˣ` (in particular in
`MilnorKQ ⊥ = ℚ ⊗ K^M_*(K)`). (Work package K5 of the Kronecker programme, issue #35.) -/
theorem symbol_algebraMap_rat_eq_zero (H : Subgroup Kˣ) (a b : ℚˣ) :
    symbol H (Units.map (algebraMap ℚ K : ℚ →* K) a) (Units.map (algebraMap ℚ K : ℚ →* K) b) =
      0 := by
  rw [← map_symbol (H₀ := ⊥) (algebraMap ℚ K) bot_le, symbol_rat_eq_zero, map_zero]

/-- Tate's theorem in a field `K` of characteristic zero: if `a, b ∈ Kˣ` are (images of)
rational numbers, then `{a, b} = 0` in `MilnorKQ H`, for every subgroup `H ≤ Kˣ`.
(Work package K5 of the Kronecker programme, issue #35.) -/
theorem symbol_eq_zero_of_mem_range_ratCast (H : Subgroup Kˣ) {a b : Kˣ}
    (ha : (a : K) ∈ Set.range ((↑) : ℚ → K)) (hb : (b : K) ∈ Set.range ((↑) : ℚ → K)) :
    symbol H a b = 0 := by
  obtain ⟨q, hq⟩ := ha
  obtain ⟨r, hr⟩ := hb
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact a.ne_zero (by rw [← hq, Rat.cast_zero])
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact b.ne_zero (by rw [← hr, Rat.cast_zero])
  have ha' : Units.map (algebraMap ℚ K : ℚ →* K) (Units.mk0 q hq0) = a := by
    ext
    simp [hq]
  have hb' : Units.map (algebraMap ℚ K : ℚ →* K) (Units.mk0 r hr0) = b := by
    ext
    simp [hr]
  rw [← ha', ← hb', symbol_algebraMap_rat_eq_zero]

end MilnorKQ

/-! ### Tau Ceti's integral Milnor ring of `ℚ` -/

namespace Tate

/-- Tate's theorem for Tau Ceti's Milnor ring: every symbol `{a, b}` in `TauCeti.MilnorK ℚ` is
torsion. (Work package K5 of the Kronecker programme, issue #35; Milnor, *Introduction to algebraic
K-theory*, §11.) -/
theorem tauCeti_symbol_rat_torsion (a b : ℚˣ) :
    ∃ n : ℕ, 0 < n ∧ n • TauCeti.MilnorK.symbol [a, b] = 0 := by
  simp only [TauCeti.MilnorK.symbol_cons, TauCeti.MilnorK.symbol_nil, mul_one]
  exact steinberg_rat_torsion (s := fun a b ↦ TauCeti.MilnorK.ofUnit a * TauCeti.MilnorK.ofUnit b)
    (fun a b c ↦ by simp only [TauCeti.MilnorK.ofUnit_mul, add_mul])
    (fun a b c ↦ by simp only [TauCeti.MilnorK.ofUnit_mul, mul_add])
    (fun a b hab ↦ TauCeti.MilnorK.ofUnit_mul_ofUnit_of_add_eq_one hab) a b

/-- Tate's theorem for Tau Ceti's Milnor ring: `K₂(ℚ)` is a torsion group, i.e. every element of
the degree two part `TauCeti.MilnorK.degree ℚ 2` is torsion. (Work package K5 of the Kronecker
programme, issue #35; Milnor, *Introduction to algebraic K-theory*, §11.) -/
theorem tauCeti_degree_two_rat_torsion {x : TauCeti.MilnorK ℚ}
    (hx : x ∈ TauCeti.MilnorK.degree ℚ 2) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  rw [← isOfFinAddOrder_iff_nsmul_eq_zero, ← AddCommGroup.mem_torsion]
  rw [TauCeti.MilnorK.degree_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    exact tauCeti_symbol_rat_torsion a b
  | zero => exact zero_mem _
  | add _ _ _ _ hy hz => exact add_mem hy hz
  | smul n _ _ hy => exact zsmul_mem hy n

end Tate

end MilnorAlgDep
