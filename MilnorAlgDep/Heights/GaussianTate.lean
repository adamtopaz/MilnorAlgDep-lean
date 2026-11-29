module

public import MilnorAlgDep.Heights.GaussianArithmetic
public import MilnorAlgDep.Milnor.Comparison.Rational
public import MilnorAlgDep.Milnor.Integral.Twist

/-!
# Tate's method for the Gaussian field

The degree-two vanishing used in Lemma 14 of `notes/heights.md`. Induct on the Gaussian norm.
For a prime of the current norm, bounded Euclidean representatives give a homomorphism from the
finite residue-unit group. Pairs of entries of the same norm are handled by one further division.
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open GaussianArithmetic NumberField
open scoped NumberField

namespace GaussianTate

/-- The absolute rational Milnor ring of the Gaussian field. -/
private abbrev A := MilnorKQ (⊥ : Subgroup Gaussianˣ)

/-- The degree-one map from Gaussian field units into the rational Milnor ring. -/
private noncomputable def cls : Additive Gaussianˣ →+ A :=
  (MilnorKQ.ι _).toAddMonoidHom.comp (VOf.cls _)

/-- The degree-one class of a nonzero Gaussian integer, extended by zero. -/
private noncomputable def c (a : GaussianInt) : A :=
  if h : a = 0 then 0 else cls (.ofMul (unit a h))

/-- The product of the classes of two Gaussian integers, extended by zero when either entry is
zero. -/
private noncomputable def S (a b : GaussianInt) : A := c a * c b

/-- On nonzero Gaussian integers the extended class is the usual degree-one class. -/
private theorem c_of_ne_zero {a : GaussianInt} (ha : a ≠ 0) :
    c a = cls (.ofMul (unit a ha)) := dite_eq_right ha

/-- The class of a product of two nonzero Gaussian integers is the sum of their classes. -/
private theorem c_mul {a b : GaussianInt} (ha : a ≠ 0) (hb : b ≠ 0) :
    c (a * b) = c a + c b := by
  have h : unit (a * b) (mul_ne_zero ha hb) = unit a ha * unit b hb :=
    Units.ext (embed.map_mul a b)
  rw [c_of_ne_zero (mul_ne_zero ha hb), h, c_of_ne_zero ha, c_of_ne_zero hb, ← map_add]
  rfl

/-- Multiplication of Gaussian field units adds their degree-one classes. -/
private theorem cls_mul (a b : Gaussianˣ) :
    cls (.ofMul (a * b)) = cls (.ofMul a) + cls (.ofMul b) :=
  cls.map_add (.ofMul a) (.ofMul b)

/-- Division of Gaussian field units subtracts their degree-one classes. -/
private theorem cls_div (a b : Gaussianˣ) :
    cls (.ofMul (a / b)) = cls (.ofMul a) - cls (.ofMul b) :=
  cls.map_sub (.ofMul a) (.ofMul b)

/-- A positive integer annihilating an element of the rational Milnor ring forces that element to
vanish. -/
private theorem nsmul_zero {n : ℕ} (hn : 0 < n) {a : A} (h : n • a = 0) : a = 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℚ] at h
  exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- A torsion Gaussian field unit has zero rational class. -/
private theorem cls_torsion {a : Gaussianˣ} (ha : IsOfFinOrder a) : cls (.ofMul a) = 0 := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
  apply nsmul_zero hn
  rw [← map_nsmul, show n • (Additive.ofMul a) = .ofMul (a ^ n) from rfl, h]
  exact cls.map_zero

/-- Swapping the two unit inputs negates their degree-two symbol. -/
private theorem symbol_swap (a b : Gaussianˣ) :
    cls (.ofMul a) * cls (.ofMul b) = -(cls (.ofMul b) * cls (.ofMul a)) := by
  change MilnorKQ.symbol ⊥ a b = -MilnorKQ.symbol ⊥ b a
  simpa only [MilnorKQ.symbol, map_mul, map_neg, MilnorK.toMilnorKQ_ι] using
    congrArg (MilnorK.toMilnorKQ Gaussian) (MilnorK.ι_mul_ι_comm a b)

/-- Swapping the Gaussian integer inputs negates the extended symbol. -/
private theorem swap (a b : GaussianInt) : S a b = -S b a := by
  by_cases ha : a = 0
  · simp [S, c, ha]
  by_cases hb : b = 0
  · simp [S, c, hb]
  simpa only [S, c_of_ne_zero ha, c_of_ne_zero hb] using symbol_swap (unit a ha) (unit b hb)

/-- The extended symbol of a Gaussian integer with itself vanishes. -/
private theorem self (a : GaussianInt) : S a a = 0 := by
  apply nsmul_zero two_pos
  rw [two_nsmul]
  exact eq_neg_iff_add_eq_zero.mp (swap a a)

/-- Gaussian integers of norm one have zero rational class. -/
private theorem c_of_norm_one {a : GaussianInt} (ha : a.norm = 1) : c a = 0 := by
  have ha0 := GaussianInt.norm_pos.mp (by omega : 0 < a.norm)
  rw [c_of_ne_zero ha0]
  apply cls_torsion
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, Units.ext (pow_four_of_norm_one ha)⟩

/-- Every Gaussian integer of norm two is divisible by `1 + i`. -/
private theorem norm_two_dvd {a : GaussianInt} (ha : a.norm = 2) : (⟨1, 1⟩ : GaussianInt) ∣ a := by
  have h : a.re ^ 2 + a.im ^ 2 = 2 := (norm_eq a).symm.trans ha
  obtain ⟨hr₁, hr₂, hi₁, hi₂⟩ := coords_small (show a.norm ≤ 2 by omega)
  interval_cases hr : a.re <;> interval_cases hi : a.im <;> norm_num [hr, hi] at h
  · exact ⟨-1, by ext <;> norm_num [hr, hi]⟩
  · exact ⟨Zsqrtd.sqrtd, by ext <;> norm_num [hr, hi]⟩
  · exact ⟨-Zsqrtd.sqrtd, by ext <;> norm_num [hr, hi]⟩
  · exact ⟨1, by ext <;> norm_num [hr, hi]⟩

/-- The Gaussian norm satisfies the parallelogram identity. -/
private theorem norm_parallelogram (a b : GaussianInt) :
    (a - b).norm + (a + b).norm = 2 * (a.norm + b.norm) := by
  simp only [norm_eq, sub_eq_add_neg, Zsqrtd.re_add, Zsqrtd.re_neg, Zsqrtd.im_add, Zsqrtd.im_neg]
  ring

/-- The norm of a divisor is at most the norm of its nonzero multiple. -/
private theorem norm_of_dvd_le {a b : GaussianInt} (h : a ∣ b) (hb : b ≠ 0) :
    a.norm ≤ b.norm := by
  obtain ⟨d, rfl⟩ := h
  have hd : 1 ≤ d.norm := by
    have := GaussianInt.norm_pos.mpr (right_ne_zero_of_mul hb)
    omega
  rw [Zsqrtd.norm_mul]
  exact le_mul_of_one_le_right (GaussianInt.norm_nonneg a) hd

/-- Multiplying a nonzero element by a factor without changing its norm forces that factor to
have norm one. -/
private theorem norm_unit_factor {p q : GaussianInt} (hp : p ≠ 0)
    (h : (p * q).norm = p.norm) : q.norm = 1 := by
  rw [Zsqrtd.norm_mul] at h
  exact (mul_right_inj' (GaussianInt.norm_pos.mpr hp).ne').mp (h.trans (mul_one _).symm)

/-- A Steinberg relation equates the symbols against `p` of a nonzero input and its nonzero
residue representative when the other three indicated symbols vanish. -/
private theorem reduce {z r p q : GaussianInt} (hz : z ≠ 0) (hr : r ≠ 0) (hp : p ≠ 0)
    (h : z = r + p * q) (hrq : S r q = 0) (hzq : S z q = 0) (hrz : S r z = 0) :
    S z p = S r p := by
  by_cases hq : q = 0
  · simpa [hq] using congrArg (fun a ↦ S a p) h
  have hst : (unit r hr / unit z hz : Gaussianˣ).val +
      (unit p hp * unit q hq / unit z hz : Gaussianˣ).val = 1 := by
    have hz' : embed z ≠ 0 := (unit z hz).ne_zero
    change embed r / embed z + embed p * embed q / embed z = 1
    rw [← add_div, div_eq_one_iff_eq hz', ← map_mul, ← map_add, ← h]
  have key := MilnorKQ.symbol_eq_zero (⊥ : Subgroup Gaussianˣ) hst
  change cls (.ofMul (unit r hr / unit z hz)) *
      cls (.ofMul (unit p hp * unit q hq / unit z hz)) = 0 at key
  rw [cls_div, cls_div, cls_mul, ← c_of_ne_zero hr, ← c_of_ne_zero hz,
    ← c_of_ne_zero hp, ← c_of_ne_zero hq, sub_mul, mul_sub, mul_sub, mul_add, mul_add,
    ← S, ← S, ← S, ← S, ← S, ← S, hrq, hzq, hrz, self, add_zero, add_zero, sub_zero,
    sub_zero, sub_eq_zero] at key
  exact key.symm

/-- The parallelogram identity relates the norms of an input, representative, divisor and
quotient. -/
private theorem split_norm {z r p q : GaussianInt} (h : z = r + p * q) :
    p.norm * q.norm + (z + r).norm = 2 * (z.norm + r.norm) := by
  have he : z - r = p * q := by rw [h, add_comm r, add_sub_cancel_right]
  simpa only [he, Zsqrtd.norm_mul] using norm_parallelogram z r

/-- For divisor norm greater than two, the input and remainder bounds give a quotient of smaller
norm when the input and remainder have nonzero sum. -/
private theorem split_quotient_lt {z r p q : GaussianInt} (h : z = r + p * q)
    (hp : 2 < p.norm) (hzn : z.norm ≤ p.norm) (hrn : 2 * r.norm ≤ p.norm)
    (hne : z + r ≠ 0) : q.norm < p.norm := by
  have hpos := GaussianInt.norm_pos.mpr hne
  have hmul : p.norm * q.norm < p.norm * 3 := by
    have hh := split_norm h
    linarith
  have : q.norm < 3 := lt_of_mul_lt_mul_left hmul (by omega)
  omega

/-- Dividing the product of two bounded representatives by a divisor of norm greater than two
with bounded remainder gives a quotient of smaller norm than the divisor. -/
private theorem split_product_quotient_lt {x y r p q : GaussianInt} (h : x * y = r + p * q)
    (hp : 2 < p.norm) (hx : 2 * x.norm ≤ p.norm) (hy : 2 * y.norm ≤ p.norm)
    (hr : 2 * r.norm ≤ p.norm) : q.norm < p.norm := by
  have hxy := mul_le_mul hx hy (by positivity [GaussianInt.norm_nonneg y]) (by omega)
  have hh := split_norm h
  rw [Zsqrtd.norm_mul] at hh
  have key : p.norm * (2 * q.norm) ≤ p.norm * (p.norm + 2) := by
    nlinarith [GaussianInt.norm_nonneg (x * y + r)]
  have : 2 * q.norm ≤ p.norm + 2 := le_of_mul_le_mul_left key (by omega)
  omega

/-- Gaussian division expresses any input as remainder plus divisor times quotient. -/
private theorem split_mod (z p : GaussianInt) : z = z % p + p * (z / p) := by
  rw [GaussianInt.mod_def, sub_add_cancel]

/-- A Gaussian integer indivisible by the divisor has nonzero remainder. -/
private theorem rem_nonzero {z p : GaussianInt} (h : ¬p ∣ z) : z % p ≠ 0 := by
  intro hzero
  exact h ⟨z / p, by simpa only [hzero, zero_add] using split_mod z p⟩

/-- Equal residues modulo a principal ideal give a difference divisible by its generator. -/
private theorem quotient_split {p z r : GaussianInt}
    (h : Ideal.Quotient.mk (Ideal.span {p}) z = Ideal.Quotient.mk (Ideal.span {p}) r) :
    ∃ q, z = r + p * q := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  exact ⟨q, by rw [← hq, add_comm, sub_add_cancel]⟩

/-- The remainder is congruent to the dividend modulo the divisor. -/
private theorem quotient_rem (p z : GaussianInt) :
    Ideal.Quotient.mk (Ideal.span {p}) (z % p) = Ideal.Quotient.mk (Ideal.span {p}) z := by
  apply Ideal.Quotient.eq.mpr
  rw [GaussianInt.mod_def, sub_sub_cancel_left, Ideal.neg_mem_iff, Ideal.mem_span_singleton]
  exact dvd_mul_right p (z / p)

/-- Congruent nonzero inputs give equal symbols against the divisor under the norm bounds and the
vanishing assumption for smaller pairs. -/
private theorem small_eq {p z r : GaussianInt} (hp : 2 < p.norm)
    (ih : ∀ a b : GaussianInt, a.norm < p.norm → b.norm < p.norm → S a b = 0)
    (hz : z ≠ 0) (hr : r ≠ 0) (hzn : z.norm < p.norm) (hrn : 2 * r.norm ≤ p.norm)
    (h : Ideal.Quotient.mk (Ideal.span {p}) z = Ideal.Quotient.mk (Ideal.span {p}) r) :
    S z p = S r p := by
  obtain ⟨q, hq⟩ := quotient_split h
  have hqr : q.norm < p.norm := by
    have hh := split_norm hq
    have hmul : p.norm * q.norm < p.norm * 3 := by
      linarith [GaussianInt.norm_nonneg (z + r)]
    have : q.norm < 3 := lt_of_mul_lt_mul_left hmul (by omega)
    omega
  exact reduce hz hr (GaussianInt.norm_pos.mp (by omega)) hq
    (ih r q (by omega) hqr) (ih z q hzn hqr) (ih r z (by omega) hzn)

/-- The symbol of a smaller input against a Gaussian prime vanishes if all symbols with both
norms smaller than the prime's norm vanish. -/
private theorem prime_small {p x : GaussianInt} (hp : Prime p)
    (ih : ∀ a b : GaussianInt, a.norm < p.norm → b.norm < p.norm → S a b = 0)
    (hx : x.norm < p.norm) : S x p = 0 := by
  classical
  by_cases hx0 : x = 0
  · simp [S, c, hx0]
  have hxpos := GaussianInt.norm_pos.mpr hx0
  by_cases hp2 : 2 < p.norm
  swap
  · have : x.norm = 1 := by omega
    simp [S, c_of_norm_one this]
  let P : Ideal GaussianInt := Ideal.span {p}
  let Q : Ideal (𝓞 Gaussian) := Ideal.span {integersEquiv p}
  have he : Q = P.map integersEquiv.toRingHom := by
    simp [P, Q, Ideal.map_span]
  have : Finite (𝓞 Gaussian ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q (by
    simpa [Q, Ideal.span_singleton_eq_bot] using hp.ne_zero)
  let : Finite (GaussianInt ⧸ P) :=
    Finite.of_injective (Ideal.quotientEquiv P Q integersEquiv he)
      (Ideal.quotientEquiv P Q integersEquiv he).injective
  have : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
  have : P.IsMaximal := this.isMaximal (by simpa [P, Ideal.span_singleton_eq_bot] using hp.ne_zero)
  let : Field (GaussianInt ⧸ P) := Ideal.Quotient.field P
  let mk := Ideal.Quotient.mk P
  have exists_rep (a : (GaussianInt ⧸ P)ˣ) :
      ∃ r : GaussianInt, mk r = (a : GaussianInt ⧸ P) ∧ 2 * r.norm ≤ p.norm := by
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (a : GaussianInt ⧸ P)
    exact ⟨z % p, (quotient_rem p z).trans hz, twice_norm_mod_le z hp.ne_zero⟩
  choose rep hrep using exists_rep
  have h0 (a : (GaussianInt ⧸ P)ˣ) : rep a ≠ 0 := by
    intro heq
    exact a.ne_zero (by simpa [heq] using (hrep a).1.symm)
  -- The Steinberg reduction for the product of two bounded lifts gives multiplicativity.
  let f : (GaussianInt ⧸ P)ˣ →* Multiplicative A := MonoidHom.mk'
    (fun a ↦ Multiplicative.ofAdd (S (rep a) p)) fun a b ↦ by
      let z := rep a * rep b
      let r := rep (a * b)
      have hz0 : z ≠ 0 := mul_ne_zero (h0 a) (h0 b)
      have hres : mk z = mk r := by
        simp only [z, r, map_mul, (hrep a).1, (hrep b).1, (hrep (a * b)).1, Units.val_mul]
      obtain ⟨q, hq⟩ := quotient_split hres
      have hq' : q.norm < p.norm :=
        split_product_quotient_lt hq hp2 (hrep a).2 (hrep b).2 (hrep (a * b)).2
      have har : (rep a).norm < p.norm := by have := (hrep a).2; omega
      have hbr : (rep b).norm < p.norm := by have := (hrep b).2; omega
      have hrr : r.norm < p.norm := by dsimp [r]; have := (hrep (a * b)).2; omega
      have key := reduce hz0 (h0 (a * b)) hp.ne_zero hq (ih r q hrr hq')
        (by rw [S, c_mul (h0 a) (h0 b), add_mul, ← S, ← S, ih _ _ har hq', ih _ _ hbr hq',
          add_zero])
        (by rw [S, c_mul (h0 a) (h0 b), mul_add, ← S, ← S, ih _ _ hrr har, ih _ _ hrr hbr,
          add_zero])
      change S r p = S (rep a) p + S (rep b) p
      rw [← key, S, c_mul (h0 a) (h0 b), add_mul]
      rfl
  have hxres : mk x ≠ 0 := by
    intro h
    have hdx : p ∣ x := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    exact (not_le_of_gt hx) (norm_of_dvd_le hdx hx0)
  let xbar := Units.mk0 (mk x) hxres
  have heq := small_eq hp2 ih hx0 (h0 xbar) hx (hrep xbar).2 (hrep xbar).1.symm
  have hfin := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite xbar)
  obtain ⟨n, hn, hpow⟩ := hfin
  have hkill : n • S (rep xbar) p = 0 := by
    exact congrArg Multiplicative.toAdd ((map_pow f xbar n).symm.trans
      ((congrArg f hpow).trans (map_one f)))
  exact heq.trans (nsmul_zero hn hkill)

/-- A nonunit Gaussian integer that is reducible has a factorization into two nonunits. -/
private theorem factor {b : GaussianInt} (hb : ¬Irreducible b) (hb' : ¬IsUnit b) :
    ∃ d e, b = d * e ∧ ¬IsUnit d ∧ ¬IsUnit e := by
  simpa [irreducible_iff, hb', not_forall, not_or] using hb

/-- Nonunit factors of a nonzero Gaussian integer are nonzero and have smaller norms. -/
private theorem factor_bounds {b d e : GaussianInt} (hb : b ≠ 0) (h : b = d * e)
    (hd : ¬IsUnit d) (he : ¬IsUnit e) :
    d ≠ 0 ∧ e ≠ 0 ∧ d.norm < b.norm ∧ e.norm < b.norm := by
  have hde : d * e ≠ 0 := h ▸ hb
  have hd0 := left_ne_zero_of_mul hde
  have he0 := right_ne_zero_of_mul hde
  have hd1 : 1 < d.norm := by
    have hnd := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) d).not.mpr hd
    have hp := GaussianInt.norm_pos.mpr hd0
    omega
  have he1 : 1 < e.norm := by
    have hne := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) e).not.mpr he
    have hp := GaussianInt.norm_pos.mpr he0
    omega
  refine ⟨hd0, he0, ?_, ?_⟩
  · rw [h, Zsqrtd.norm_mul]
    exact lt_mul_of_one_lt_right (by omega) he1
  · rw [h, Zsqrtd.norm_mul]
    exact lt_mul_of_one_lt_left (by omega) hd1

/-- The extended symbol vanishes when its first input has norm below two. -/
private theorem zero_of_norm_lt {a : GaussianInt} (ha : a.norm < 2) (b : GaussianInt) :
    S a b = 0 := by
  by_cases ha0 : a = 0
  · simp [S, c, ha0]
  have hpos := GaussianInt.norm_pos.mpr ha0
  simp [S, c_of_norm_one (show a.norm = 1 by omega)]

/-- The symbol of two Gaussian integers of norm two vanishes because both are associates of `1 +
i`. -/
private theorem same_norm_two {a b : GaussianInt} (ha : a.norm = 2) (hb : b.norm = 2) :
    S a b = 0 := by
  let p : GaussianInt := ⟨1, 1⟩
  have hp : p.norm = 2 := by decide
  have hp0 := GaussianInt.norm_pos.mp (show 0 < p.norm by omega)
  obtain ⟨d, hd⟩ := norm_two_dvd ha
  obtain ⟨e, he⟩ := norm_two_dvd hb
  have hd1 : d.norm = 1 := norm_unit_factor hp0 (by
    change ((⟨1, 1⟩ : GaussianInt) * d).norm = p.norm
    rw [← hd, ha, hp])
  have he1 : e.norm = 1 := norm_unit_factor hp0 (by
    change ((⟨1, 1⟩ : GaussianInt) * e).norm = p.norm
    rw [← he, hb, hp])
  rw [S, hd, he, c_mul hp0 (GaussianInt.norm_pos.mp (by omega)),
    c_mul hp0 (GaussianInt.norm_pos.mp (by omega)), c_of_norm_one hd1, c_of_norm_one he1,
    add_zero, ← S, self]

/-- At equal positive norms the bounded remainder cannot be the negative of the dividend. -/
private theorem add_rem_ne_zero_of_same_norm {a b : GaussianInt} (h : a.norm = b.norm)
    (hb : 0 < b.norm) (hr : 2 * (a % b).norm ≤ b.norm) : a + a % b ≠ 0 := by
  intro he
  have hh : a = -(a % b) := eq_neg_of_add_eq_zero_left he
  have heq := congrArg Zsqrtd.norm hh
  rw [Zsqrtd.norm_neg] at heq
  omega

/-- The Gaussian integer symbols vanish when both norms are below the given bound. -/
private theorem int_symbol (n : ℕ) : ∀ a b : GaussianInt,
    a.norm < (n : ℤ) → b.norm < (n : ℤ) → S a b = 0 := by
  induction n with
  | zero =>
    exact fun a _ ha _ ↦ (not_lt_of_ge (GaussianInt.norm_nonneg a) ha).elim
  | succ n ih =>
    have small (a b : GaussianInt) (ha : a.norm < (n : ℤ)) (hb : b.norm = n) : S a b = 0 := by
      by_cases hn : (n : ℤ) < 2
      · rw [swap, zero_of_norm_lt (by omega), neg_zero]
      have hb0 := GaussianInt.norm_pos.mp (show 0 < b.norm by omega)
      by_cases hp : Irreducible b
      · exact prime_small (irreducible_iff_prime.mp hp)
          (fun u v hu hv ↦ ih u v (by omega) (by omega)) (by omega)
      have hnu : ¬IsUnit b :=
        (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) b).not.mp (by omega)
      obtain ⟨d, e, heq, hd, he⟩ := factor hp hnu
      obtain ⟨hd0, he0, hdlt, helt⟩ := factor_bounds hb0 heq hd he
      rw [S, heq, c_mul hd0 he0, mul_add, ← S, ← S, ih _ _ ha (by omega),
        ih _ _ ha (by omega), add_zero]
    -- At equal norms, first handle associates and then divide with a smaller remainder.
    have same (a b : GaussianInt) (ha : a.norm = n) (hb : b.norm = n) : S a b = 0 := by
      by_cases hn : (n : ℤ) < 2
      · exact zero_of_norm_lt (by omega) b
      by_cases hn2 : n = 2
      · exact same_norm_two (by omega) (by omega)
      have ha0 := GaussianInt.norm_pos.mp (show 0 < a.norm by omega)
      have hb0 := GaussianInt.norm_pos.mp (show 0 < b.norm by omega)
      by_cases hdiv : b ∣ a
      · obtain ⟨q, hq⟩ := hdiv
        have hq1 : q.norm = 1 := norm_unit_factor hb0 (by rw [← hq, ha, hb])
        rw [S, hq, c_mul hb0 (GaussianInt.norm_pos.mp (by omega)), c_of_norm_one hq1,
          add_zero, ← S, self]
      let r := a % b
      let q := a / b
      have hrh : 2 * r.norm ≤ b.norm := twice_norm_mod_le a hb0
      have hr : r.norm < (n : ℤ) := by omega
      have hqr : q.norm < (n : ℤ) := by
        rw [← hb]
        exact split_quotient_lt (split_mod a b) (by omega) (by omega) hrh
          (add_rem_ne_zero_of_same_norm (ha.trans hb.symm) (by omega) hrh)
      rw [reduce ha0 (rem_nonzero hdiv) hb0 (split_mod a b) (ih r q hr hqr)
        (by rw [swap, small q a hqr ha, neg_zero]) (small r a hr ha), small r b hr hb]
    intro a b ha hb
    rcases lt_or_eq_of_le (show a.norm ≤ (n : ℤ) by omega) with hla | hea <;>
      rcases lt_or_eq_of_le (show b.norm ≤ (n : ℤ) by omega) with hlb | heb
    · exact ih _ _ hla hlb
    · exact small _ _ hla heb
    · rw [swap, small _ _ hlb hea, neg_zero]
    · exact same _ _ hea heb

end GaussianTate

open GaussianTate in
/-- Tate's method for `ℤ[i]`: degree-two symbols vanish rationally over the Gaussian field.
This is the degree-two vanishing used in Lemma 14 of `notes/heights.md`. -/
theorem gaussian_square_zero (x y : Gaussianˣ) :
    MilnorKQ.symbol (⊥ : Subgroup Gaussianˣ) x y = 0 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_int_ratio x
  obtain ⟨d, e, hd, he, rfl⟩ := exists_int_ratio y
  have h (z w : GaussianInt) : S z w = 0 :=
    int_symbol (max z.norm.natAbs w.norm.natAbs + 1) z w
      (by omega) (by omega)
  change cls (.ofMul (unit a ha / unit b hb)) * cls (.ofMul (unit d hd / unit e he)) = 0
  rw [cls_div, cls_div, ← c_of_ne_zero ha, ← c_of_ne_zero hb, ← c_of_ne_zero hd,
    ← c_of_ne_zero he, sub_mul, mul_sub, mul_sub, ← S, ← S, ← S, ← S, h, h, h, h, sub_zero,
    sub_zero]

end MilnorAlgDep.Heights
