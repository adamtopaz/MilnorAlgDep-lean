module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import MilnorAlgDep.Heights.Places
public import MilnorAlgDep.Heights.PrimePlaces

/-!
# Degrees, norms and rational primes

Degree and norm matching and the action on rational primes (Lemmas 7–8 of `notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField PrimePlaces

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable {N : Type*} [Field N] [NumberField N]

/-- A finite place's norm is a positive power of the rational prime below it. -/
private theorem RationalInputs.norm_prime_power (v : FinitePlace K) :
    ∃ p f : ℕ, p.Prime ∧ 0 < f ∧ Over v p ∧ normAt v = p ^ f := by
  let P := v.maximalIdeal.asIdeal
  have : P.IsPrime := v.maximalIdeal.isPrime
  have : NeZero P := ⟨v.maximalIdeal.ne_bot⟩
  let p := (P.under ℤ).absNorm
  have hOver : Over v p := (over_iff v p).mpr rfl
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hOver
  exact ⟨p, P.inertiaDeg ℤ, Nat.absNorm_under_prime P, P.inertiaDeg_pos ℤ,
    hOver, (Ideal.pow_inertiaDeg p P).symm⟩

/-- The absolute norm of a finite place is positive. -/
private theorem RationalInputs.norm_pos (v : FinitePlace K) : 0 < (normAt v : ℝ) := by
  exact Nat.cast_pos.mpr (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))

/-- A match with height ratio one identifies the field degrees, finite place norms and residue
characteristics when a common split prime exists. Part of Lemma 7 of `notes/heights.md` (package
W7). -/
theorem degree_norms (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N) (hs : ∃ p, Split N p)
    {u : G K ≃* G L} {a : PlaceAction K L} (ha : Matches u 1 a) :
    Module.finrank ℚ K = Module.finrank ℚ L ∧
    ∀ v : FinitePlace K, normAt (a.fin v) = normAt v ∧
      ∀ p : ℕ, Over (a.fin v) p ↔ Over v p := by
  have hK : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hL : 0 < (Module.finrank ℚ L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hlog (v : FinitePlace K) :
      (Module.finrank ℚ K : ℝ) * Real.log (normAt (a.fin v)) =
        (Module.finrank ℚ L : ℝ) * Real.log (normAt v) := by
    have h := (matched_orders zero_lt_one ha v).1
    simp only [one_mul, weight] at h
    simpa only [mul_comm] using (div_eq_div_iff hL.ne' hK.ne').mp h
  have hOver (v : FinitePlace K) (r : ℕ) : Over (a.fin v) r ↔ Over v r := by
    obtain ⟨p, f, hp, hf, hv, hnv⟩ := RationalInputs.norm_prime_power v
    obtain ⟨q, g, hq, hg, hw, hnw⟩ := RationalInputs.norm_prime_power (a.fin v)
    have h := hlog v
    rw [hnv, hnw, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at h
    have hpow : q ^ (Module.finrank ℚ K * g) = p ^ (Module.finrank ℚ L * f) := by
      apply Nat.cast_injective (R := ℝ)
      push_cast
      apply Real.log_injOn_pos (pow_pos (Nat.cast_pos.mpr hq.pos) _)
        (pow_pos (Nat.cast_pos.mpr hp.pos) _)
      simpa only [Real.log_pow, Nat.cast_mul, mul_assoc] using h
    have e := (hq.pow_inj' hp (mul_ne_zero (Nat.cast_pos.mp hK).ne' hg.ne')
      (mul_ne_zero (Nat.cast_pos.mp hL).ne' hf.ne') hpow).1
    rw [over_iff] at hv hw
    rw [over_iff, over_iff, hv, hw, e]
  obtain ⟨p, hsplit⟩ := hs
  obtain ⟨v, hv⟩ := exists_over_prime (K := K) hsplit.1
  have h := hlog v
  rw [(split_down i hsplit).2.2 v hv,
    (split_down j hsplit).2.2 _ ((hOver v p).mpr hv)] at h
  have hlg : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hsplit.1.one_lt)
  have hd : Module.finrank ℚ K = Module.finrank ℚ L :=
    Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hlg.ne' h)
  refine ⟨hd, fun v ↦ ⟨?_, hOver v⟩⟩
  have h := hlog v
  rw [hd] at h
  exact Nat.cast_injective (R := ℝ) (Real.log_injOn_pos
    (RationalInputs.norm_pos (a.fin v)) (RationalInputs.norm_pos v) (mul_left_cancel₀ hL.ne' h))

/-- A rational prime unramified in the field has order one above that prime and order zero
elsewhere. -/
private theorem RationalInputs.nat_ord {q : ℕ} (hq : q.Prime) (hg : Good K q)
    (v : FinitePlace K) [Decidable (Over v q)] :
    ordAt v (natUnit K q hq.ne_zero) = if Over v q then 1 else 0 := by
  let P := v.maximalIdeal.asIdeal
  let z : 𝓞 K := q
  have hz : z ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hval : valAt v (natUnit K q hq.ne_zero : K) = v.maximalIdeal.intValuation z := by
    change valAt v (q : K) = _
    rw [← map_natCast (algebraMap (𝓞 K) K), v.maximalIdeal.valuation_of_algebraMap]
  by_cases h : Over v q
  · have : P.IsPrime := v.maximalIdeal.isPrime
    have : P.LiesOver (Ideal.span {(q : ℤ)}) := h
    have hspan : (Ideal.span {(q : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {z} := by
      simp [Ideal.map_span, z]
    have hmul := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(q : ℤ)}) P
      (by rw [hspan]; simpa using hz)
    rw [ite_eq_left h]
    change -WithZero.log (valAt v (natUnit K q hq.ne_zero : K)) = 1
    rw [hval, v.maximalIdeal.intValuation_eq_exp_neg_multiplicity hz, WithZero.log_exp,
      ← hspan, ← hmul, hg v h]
    rfl
  · have hnot : z ∉ P := by
      intro hzP
      obtain ⟨p, -, hp, -, hv, -⟩ := RationalInputs.norm_prime_power v
      have hmem : (((q : ℤ) : 𝓞 K)) ∈ P := by simpa [z] using hzP
      have he : (P.under ℤ).absNorm = p := (over_iff v p).mp hv
      have hdvd : p ∣ q := Int.natCast_dvd_natCast.mp (by
        simpa only [he] using Int.cast_mem_ideal_iff.mp hmem)
      have hpq := ((Nat.dvd_prime hq).mp hdvd).resolve_left hp.ne_one
      exact h (hpq ▸ hv)
    have he := (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff
      (v := v.maximalIdeal) (x := z)).mpr hnot
    simp [ordAt, hval, he, h]

/-- The order of a quotient is the difference of the orders. -/
private theorem RationalInputs.div_ord (v : FinitePlace K) (x y : Kˣ) :
    ordAt v (x / y) = ordAt v x - ordAt v y := by
  simp only [Units.val_div_eq_div_val, ordAt, map_div₀]
  rw [WithZero.log_div (by simp [x.ne_zero]) (by simp [y.ne_zero])]
  ring

/-- Under a positive unit-scale correspondence preserving rational primes, dividing a lift of the
image of a prime unramified in both fields by that prime gives an integral unit. -/
private theorem RationalInputs.rational_unit_lift {u : G K ≃* G L} {a : PlaceAction K L}
    (ha : Matches u 1 a) (hs : a.sign = 1)
    (hp : ∀ v p, p.Prime → (Over (a.fin v) p ↔ Over v p))
    {q : ℕ} (hq : q.Prime) (hK : Good K q) (hL : Good L q) {y : Lˣ}
    (hy : u (natUnit K q hq.ne_zero : G K) = (y : G L)) :
    ∃ t : (𝓞 L)ˣ, Units.map (algebraMap (𝓞 L) L).toMonoidHom t = y / natUnit L q hq.ne_zero := by
  classical
  apply (unit_kernel _).mp
  intro v
  obtain ⟨w, rfl⟩ := a.fin.surjective v
  rw [RationalInputs.div_ord, (matched_orders zero_lt_one ha w).2 _ _ hy,
    hs, Units.val_one, one_mul, RationalInputs.nat_ord hq hK, RationalInputs.nat_ord hq hL,
    hp w q hq, sub_self]

/-- An infinite absolute value evaluates a natural number at its usual real value. -/
private theorem RationalInputs.arch_nat {F : Type*} [Field F] (v : InfinitePlace F) (q : ℕ) :
    v (q : F) = q := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

/-- Under a positive unit-scale correspondence of equal-degree fields, the logarithm of the
integral-unit discrepancy on a rational prime measures the difference of the matched infinite
multiplicities. -/
private theorem RationalInputs.log_unit_lift {u : G K ≃* G L} {a : PlaceAction K L}
    (ha : Matches u 1 a) (hs : a.sign = 1) (hd : Module.finrank ℚ K = Module.finrank ℚ L)
    {q : ℕ} (hq : q.Prime) {y : Lˣ} (hy : u (natUnit K q hq.ne_zero : G K) = (y : G L))
    {t : (𝓞 L)ˣ} (ht : Units.map (algebraMap (𝓞 L) L).toMonoidHom t = y / natUnit L q hq.ne_zero)
    (w : InfinitePlace K) :
    ((a.arch w).mult : ℝ) * Real.log ((a.arch w) (t : L)) =
      ((w.mult : ℝ) - (a.arch w).mult) * Real.log (q : ℝ) := by
  have he := ha (natUnit K q hq.ne_zero) y hy (.inr w)
  simp only [Equiv.sumCongr_apply, Sum.map_inr, hs, Units.val_one, Int.cast_one, one_mul,
    coord, hd, natUnit, Units.val_mk0, RationalInputs.arch_nat] at he
  have hdeg : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hmatch := (div_left_inj₀ hdeg).mp he
  have hdiv : (a.arch w) (t : L) = (a.arch w) (y : L) / q := by
    change (a.arch w) (↑(Units.map (algebraMap (𝓞 L) L).toMonoidHom t) : L) = _
    rw [ht, Units.val_div_eq_div_val, map_div₀]
    exact congrArg ((a.arch w) (y : L) / ·) (RationalInputs.arch_nat (a.arch w) q)
  rw [hdiv, Real.log_div ((a.arch w).pos_iff.mpr y.ne_zero).ne'
    (Nat.cast_ne_zero.mpr hq.ne_zero)]
  linear_combination hmatch

omit [NumberField L] in
/-- The square of the archimedean absolute value of an integral unit is an algebraic integer when
viewed in the complex numbers. -/
private theorem RationalInputs.integral_sq_abs (v : InfinitePlace L) (t : (𝓞 L)ˣ) :
    IsIntegral ℤ (↑(v (t : L) ^ 2) : ℂ) := by
  rw [← v.norm_embedding_eq, Complex.ofReal_pow, ← Complex.mul_conj']
  have h : IsIntegral ℤ (v.embedding (t : L)) := by
    have hi := RingHom.IsIntegralElem.map t.val.isIntegral_coe v.embedding
    simpa only [IsIntegral,
      RingHom.ext_int (v.embedding.comp (algebraMap ℤ L)) (algebraMap ℤ ℂ)] using hi
  exact h.mul (IsIntegral.map Complex.conjAe h)

/-- The reciprocal of a natural number greater than one is not an algebraic integer. -/
private theorem RationalInputs.not_integral_inv_nat {q : ℕ} (hq : 1 < q) :
    ¬ IsIntegral ℤ ((q : ℂ)⁻¹) := by
  intro h
  obtain ⟨d, hd⟩ := h.mem_range_ratCast_iff.mp ⟨(q : ℚ)⁻¹, by push_cast; rfl⟩
  have he : (q : ℤ) * d = 1 := by
    apply Int.cast_injective (α := ℂ)
    push_cast
    rw [hd, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne_zero)]
  have hdvd : (q : ℤ) ∣ 1 := ⟨d, he.symm⟩
  have : q ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_one] using hdvd)
  exact hq.ne' (Nat.dvd_one.mp this)

omit [NumberField L] in
/-- The squared absolute value of an integral unit cannot have the logarithm of a positive power
of the reciprocal of an integer greater than one. -/
private theorem RationalInputs.log_sq_abs_ne (v : InfinitePlace L) (t : (𝓞 L)ˣ)
    {q : ℕ} (hq : 1 < q) {n : ℕ} (hn : 0 < n) :
    Real.log (v (t : L) ^ 2) ≠ - (n : ℝ) * Real.log (q : ℝ) := by
  intro h
  have hpos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : v (t : L) ^ 2 = ((q : ℝ)⁻¹) ^ n := by
    apply Real.log_injOn_pos (pow_pos (NumberField.Units.pos_at_place t v) _)
      (pow_pos (inv_pos.mpr hpos) _)
    simpa only [Real.log_pow, Real.log_inv, mul_neg, neg_mul] using h
  have hi := RationalInputs.integral_sq_abs v t
  rw [he, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast] at hi
  exact RationalInputs.not_integral_inv_nat hq (IsIntegral.of_pow hn hi)

/-- An infinite place has multiplicity one or two. -/
private theorem RationalInputs.mult_cases {F : Type*} [Field F] (v : InfinitePlace F) :
    v.mult = 1 ∨ v.mult = 2 := by
  rw [InfinitePlace.mult]
  split_ifs <;> simp

omit [NumberField K] [NumberField L] in
/-- An integral-unit discrepancy with the prescribed logarithm at an integer greater than one
forces equality of the two infinite multiplicities. -/
private theorem RationalInputs.mult_eq_of_log (v : InfinitePlace K) (w : InfinitePlace L)
    (t : (𝓞 L)ˣ) {q : ℕ} (hq : 1 < q)
    (h : (w.mult : ℝ) * Real.log (w (t : L)) =
      ((v.mult : ℝ) - w.mult) * Real.log (q : ℝ)) : w.mult = v.mult := by
  -- Each mismatch makes the square of the absolute value of either `t` or `t⁻¹`
  -- a positive power of `1 / q`, which cannot be integral.
  rcases RationalInputs.mult_cases v with hv | hv <;>
    rcases RationalInputs.mult_cases w with hw | hw
  · rw [hv, hw]
  · exfalso
    apply RationalInputs.log_sq_abs_ne w t hq (n := 1) zero_lt_one
    norm_num [hv, hw, Real.log_pow] at h ⊢
    linarith only [h]
  · exfalso
    have hinv : w (↑(t⁻¹) : L) = (w (t : L))⁻¹ := by
      change w (↑((Units.map (algebraMap (𝓞 L) L).toMonoidHom t)⁻¹) : L) = _
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      rfl
    apply RationalInputs.log_sq_abs_ne w t⁻¹ hq (n := 2) (by decide)
    norm_num [hv, hw, hinv, Real.log_pow, Real.log_inv] at h ⊢
    linarith only [h]
  · rw [hv, hw]

/-- A rational prime larger than the absolute discriminant is unramified. -/
private theorem RationalInputs.good_of_lt {q : ℕ} (hq : q.Prime) (h : badModulus K < q) :
    Good K q := by
  have hpos : 0 < badModulus K := Int.natAbs_pos.mpr (discr_ne_zero K)
  exact prime_good hq (fun hdvd ↦ h.not_ge (Nat.le_of_dvd hpos hdvd))

/-- A positive match identifies infinite-place multiplicities and fixes the classes of rational
primes unramified in both fields. Part of Lemma 8 of `notes/heights.md` (package W7). -/
theorem rational_primes {u : G K ≃* G L} {a : PlaceAction K L}
    (ha : Matches u 1 a) (hs : a.sign = 1) (hd : Module.finrank ℚ K = Module.finrank ℚ L)
    (hp : ∀ v p, p.Prime → (Over (a.fin v) p ↔ Over v p)) :
    (∀ w, (a.arch w).mult = w.mult) ∧ ∀ (q : ℕ) (hq : q.Prime),
      Good K q → Good L q → u (natUnit K q hq.ne_zero : G K) =
        (natUnit L q hq.ne_zero : G L) := by
  have hmult : ∀ w, (a.arch w).mult = w.mult := by
    intro w
    obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (max (badModulus K) (badModulus L) + 1)
    have hqK := RationalInputs.good_of_lt hq ((le_max_left _ _).trans_lt hqge)
    have hqL := RationalInputs.good_of_lt hq ((le_max_right _ _).trans_lt hqge)
    let y := (u (natUnit K q hq.ne_zero : G K)).out
    have hy : u (natUnit K q hq.ne_zero : G K) = (y : G L) := (Quotient.out_eq _).symm
    obtain ⟨t, ht⟩ := RationalInputs.rational_unit_lift ha hs hp hq hqK hqL hy
    exact RationalInputs.mult_eq_of_log w (a.arch w) t hq.one_lt
      (RationalInputs.log_unit_lift ha hs hd hq hy ht w)
  refine ⟨hmult, fun q hq hqK hqL ↦ ?_⟩
  let y := (u (natUnit K q hq.ne_zero : G K)).out
  have hy : u (natUnit K q hq.ne_zero : G K) = (y : G L) := (Quotient.out_eq _).symm
  obtain ⟨t, ht⟩ := RationalInputs.rational_unit_lift ha hs hp hq hqK hqL hy
  have htors : t ∈ NumberField.Units.torsion L := by
    apply (NumberField.Units.mem_torsion L).mpr
    intro v
    obtain ⟨w, rfl⟩ := a.arch.surjective v
    have h := RationalInputs.log_unit_lift ha hs hd hq hy ht w
    rw [hmult w, sub_self, zero_mul] at h
    have hlog := (mul_eq_zero.mp h).resolve_left InfinitePlace.mult_coe_ne_zero
    exact Real.log_injOn_pos (NumberField.Units.pos_at_place t _) zero_lt_one
      (hlog.trans Real.log_one.symm)
  rw [hy, QuotientGroup.eq_iff_div_mem, ← ht]
  exact (Units.map (algebraMap (𝓞 L) L).toMonoidHom).isOfFinOrder
    ((CommGroup.mem_torsion t).mp htors)

end MilnorAlgDep.Heights
