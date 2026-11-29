module

public import Mathlib.LinearAlgebra.Lagrange
public import MilnorAlgDep.Kronecker.PolynomialPair.Descent
public import MilnorAlgDep.Kronecker.PolynomialPair.Ultrapower

/-!
# The polynomial-pair lemma

Blueprint Lemma 10.7. Let `β` be a homomorphism between the multiplicative groups of two
characteristic-zero fields, with finite kernel. If a nonzero polynomial over the target
vanishes on the images of all unit pairs summing to one, some positive power of `β` agrees
with a nonzero integral power of a field embedding up to a root-of-unity-valued character.
The proof applies Blueprint Theorem A to ultrapowers and descends to the original fields.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker

open Filter MvPolynomial PolynomialPair

variable {k l : Type*} [Field k] [Field l]

private theorem exists_ringHom_pow_eq_of_polynomial_relation_finite_range
    [CharZero k] [CharZero l]
    (β : kˣ →* lˣ) (hβ : (β.ker : Set kˣ).Finite)
    (F : MvPolynomial (Fin 2) l) (hF : F ≠ 0)
    (h : ∀ x y : kˣ, (x : k) + y = 1 → MvPolynomial.eval ![(β x : l), (β y : l)] F = 0) :
    ∃ (σ : k →+* l) (p q : ℤ) (χ : kˣ →* lˣ), p ≠ 0 ∧ 0 < q ∧
      (Set.range χ).Finite ∧
      ∀ x : kˣ, β x ^ q = χ x * Units.map (σ : k →* l) x ^ p := by
  obtain ⟨U, hU⟩ := exists_generic_ultrafilter β (infinite_unit_image β hβ)
  let K := (U : Filter (kˣ × kˣ)).Germ k
  let L := (U : Filter (kˣ × kˣ)).Germ l
  let c := constHom U l
  let B := ultrapowerMap U β
  obtain ⟨τ, r, hr, hτ, hτr⟩ := exists_ultrapower_ringHom β hβ F hF h U hU
  obtain ⟨p, q, C, hp, hq, hcor⟩ := exists_power_correction U B τ r hr hτr
  obtain ⟨G, hG, hpow⟩ := exists_relation_pow F hF q hq
  obtain ⟨S, hS, hscale⟩ := exists_finite_zpow_scalings c G hG p hp
  have hmem (x : Kˣ) (hx : (x : K) ∉ constants U k) : (C x : l) ∈ S := by
    have hy : 1 - (x : K) ≠ 0 := fun hz ↦ hx ((sub_eq_zero.1 hz) ▸ (constants U k).one_mem)
    let y := Units.mk0 (1 - (x : K)) hy
    have hyx : (y : K) + x = 1 := sub_add_cancel _ _
    have hy' : (y : K) ∉ constants U k := by
      intro hm
      exact hx (by
        have hn := (constants U k).sub_mem (constants U k).one_mem hm
        simpa [y] using hn)
    let t := τ (y : K)
    have ht : ¬ IsAlgebraic (constants U l) t :=
      fun ha ↦ hy' ((hτ _).1 (mem_constants_of_isAlgebraic U t ha))
    have hsum : 1 - t = τ (x : K) := by
      have he : 1 - (y : K) = x := by simp [y]
      simpa only [map_sub, map_one] using congrArg τ he
    have huv (z : Kˣ) : (B z : L) ^ q = c (C z : l) * τ (z : K) ^ p := by
      have hz := congrArg Units.val (hcor z)
      rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val] at hz
      exact hz
    have H := hpow c ![(B y : L), (B x : L)] (ultrapowerMap_relation U β F h y x hyx)
    apply hscale (C y) (C x) t ht (C y).ne_zero (C x).ne_zero
    have he : (fun i ↦ (![↑(B y), ↑(B x)] : Fin 2 → L) i ^ q) =
        ![c (C y : l) * t ^ p, c (C x : l) * (1 - t) ^ p] := by
      ext i
      fin_cases i
      · exact huv y
      · change (B x : L) ^ q = c (C x : l) * (1 - t) ^ p
        rw [hsum]
        exact huv x
    rwa [← he]
  obtain ⟨a, ha⟩ := coordinate_independent β U hU
  have ha' : (a 0 : K) ∉ constants U k := by
    intro hz
    have hb := (ultrapowerMap_mem_constants_iff U β hβ (a 0)).2 hz
    exact ha.transcendental 0 (isAlgebraic_algebraMap (⟨_, hb⟩ : constants U l))
  let ck := constHom U k
  let e := c.rangeRestrictFieldEquiv
  let σ₀ := (τ.comp ck).codRestrict (constants U l) (fun z ↦ (hτ _).2 ⟨z, rfl⟩)
  let σ := e.symm.toRingHom.comp σ₀
  let χ := C.comp (Units.map ck.toMonoidHom)
  refine ⟨σ, p, (q : ℤ), χ, hp, Int.natCast_pos.2 hq, ?_, fun x ↦ ?_⟩
  · -- Multiplication by the correction at a fixed nonconstant unit maps the range into `S`.
    refine Set.Finite.of_injOn (f := fun z : lˣ ↦ (↑(z * C (a 0)) : l)) ?_
      (Units.val_injective.comp (mul_left_injective (C (a 0)))).injOn hS
    rintro _ ⟨x, rfl⟩
    let u := Units.map ck.toMonoidHom x
    have hu : (u : K) ∈ constants U k := ⟨x, rfl⟩
    have hua : (↑(u * a 0) : K) ∉ constants U k := by
      intro hz
      have hdiv := (constants U k).div_mem hz hu
      rw [Units.val_mul, mul_div_cancel_left₀ _ u.ne_zero] at hdiv
      exact ha' hdiv
    change (↑(C u * C (a 0)) : l) ∈ S
    simpa only [map_mul] using hmem (u * a 0) hua
  · have hσ : Units.map c.toMonoidHom (Units.map σ.toMonoidHom x) =
        Units.map τ.toMonoidHom (Units.map ck.toMonoidHom x) :=
      Units.ext (c.rangeRestrictFieldEquiv_apply_symm_apply (σ₀ (x : k)))
    change β x ^ (q : ℤ) = χ x * Units.map σ.toMonoidHom x ^ p
    apply Units.map_injective (f := c.toMonoidHom) c.injective
    rw [zpow_natCast, map_pow, map_mul, map_zpow, hσ]
    have hb := ultrapowerMap_const U β x
    change B (Units.map ck.toMonoidHom x) = Units.map c.toMonoidHom (β x) at hb
    rw [← hb]
    exact hcor _

/-- The polynomial-pair lemma (Blueprint Lemma 10.7). Let `β` be a homomorphism
on units of characteristic-zero fields with finite kernel. If a nonzero polynomial `F` over
the target vanishes at the images `(β x, β y)` of all unit pairs with `x + y = 1`, then a positive
power of `β` agrees with a nonzero integral power of a field embedding up to a torsion character.
The trivial map satisfies the relation `X 0 - 1` but fails the power formula at `2`,
so finite kernel is essential. The proof applies Blueprint Theorem A to ultrapowers. -/
theorem exists_ringHom_pow_eq_of_polynomial_relation [CharZero k] [CharZero l]
    (β : kˣ →* lˣ) (hβ : (β.ker : Set kˣ).Finite)
    (F : MvPolynomial (Fin 2) l) (hF : F ≠ 0)
    (h : ∀ x y : kˣ, (x : k) + y = 1 → MvPolynomial.eval ![(β x : l), (β y : l)] F = 0) :
    ∃ (σ : k →+* l) (p q : ℤ) (χ : kˣ →* lˣ), p ≠ 0 ∧ 0 < q ∧
      (∀ x, IsOfFinOrder (χ x)) ∧
      ∀ x : kˣ, β x ^ q = χ x * Units.map (σ : k →* l) x ^ p := by
  obtain ⟨σ, p, q, χ, hp, hq, hχ, hEq⟩ :=
    exists_ringHom_pow_eq_of_polynomial_relation_finite_range β hβ F hF h
  have : Finite χ.range := hχ
  exact ⟨σ, p, q, χ, hp, hq,
    fun x ↦ χ.range.subtype.isOfFinOrder (isOfFinOrder_of_finite (χ.rangeRestrict x)), hEq⟩

private theorem mem_of_forall_pow_mem [CharZero l] (s : Subfield l)
    (N : ℕ) (hN : 0 < N) (h : ∀ y : l, y ^ N ∈ s) (y : l) : y ∈ s := by
  let I := Finset.range (N + 1)
  let v (i : ℕ) : s := i
  let r (i : ℕ) : s := ⟨((i : l) + y) ^ N, h _⟩
  let Q := Lagrange.interpolate I v r
  let P : Polynomial l := (Polynomial.X + Polynomial.C y) ^ N
  have hP : P = Q.map s.subtype := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq I
      (v := fun i : ℕ ↦ (i : l)) Nat.cast_injective.injOn ?_ ?_ ?_
    · have hN' : (N : WithBot ℕ) < ((N + 1 : ℕ) : WithBot ℕ) := by
        exact_mod_cast Nat.lt_succ_self N
      simpa [P, Polynomial.degree_pow, I] using hN'
    · rw [Polynomial.degree_map]
      exact Lagrange.degree_interpolate_lt _ (Nat.cast_injective (R := s)).injOn
    · intro i hi
      have he : (i : l) = s.subtype (v i) := by simp [v]
      rw [Polynomial.eval_map, he, Polynomial.eval₂_at_apply]
      have hQ : Q.eval (v i) = r i := Lagrange.eval_interpolate_at_node _
        (Nat.cast_injective (R := s)).injOn hi
      rw [hQ, ← he]
      simp [P, r]
  have hc : y * (N : l) ∈ s := by
    have hc := congrArg (fun p : Polynomial l ↦ p.coeff (N - 1)) hP
    change ((Polynomial.X + Polynomial.C y) ^ N).coeff (N - 1) =
      (Q.map s.subtype).coeff (N - 1) at hc
    have hsub : N - (N - 1) = 1 := by omega
    rw [Polynomial.coeff_X_add_C_pow, hsub, pow_one, Nat.choose_symm hN,
      Nat.choose_one_right, Polynomial.coeff_map] at hc
    exact hc.symm ▸ (Q.coeff (N - 1)).property
  have hdiv := s.div_mem hc (show (N : l) ∈ s from (N : s).property)
  rwa [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hN.ne')] at hdiv

/-- The surjective case of Blueprint Lemma 10.7 (the polynomial-pair lemma).
Let `β` be a homomorphism on units of characteristic-zero fields with finite kernel
and bounded-exponent cokernel. Suppose a nonzero polynomial `F` over the target vanishes at
the images `(β x, β y)` of all unit pairs with `x + y = 1`. Then the embedding in
`exists_ringHom_pow_eq_of_polynomial_relation` can be taken surjective.
Finite kernel is essential in the underlying lemma because the trivial map satisfies
the relation `X 0 - 1` and fails the power formula at `2`. -/
theorem exists_surjective_ringHom_pow_eq_of_polynomial_relation [CharZero k] [CharZero l]
    (β : kˣ →* lˣ) (hβ : (β.ker : Set kˣ).Finite)
    (F : MvPolynomial (Fin 2) l) (hF : F ≠ 0)
    (h : ∀ x y : kˣ, (x : k) + y = 1 → MvPolynomial.eval ![(β x : l), (β y : l)] F = 0)
    (hcoker : ∃ n : ℕ, 0 < n ∧ ∀ y : lˣ, ∃ x : kˣ, β x = y ^ n) :
    ∃ (σ : k →+* l) (p q : ℤ) (χ : kˣ →* lˣ), Function.Surjective σ ∧
      p ≠ 0 ∧ 0 < q ∧ (∀ x, IsOfFinOrder (χ x)) ∧
      ∀ x : kˣ, β x ^ q = χ x * Units.map (σ : k →* l) x ^ p := by
  obtain ⟨σ, p, q, χ, hp, hq, hχ, hEq⟩ :=
    exists_ringHom_pow_eq_of_polynomial_relation_finite_range β hβ F hF h
  obtain ⟨n, hn, hcov⟩ := hcoker
  have : Finite χ.range := hχ
  let m := Nat.card χ.range
  have hm : 0 < m := Nat.card_pos
  have hkill (x : kˣ) : χ x ^ m = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := χ.rangeRestrict x))
  refine ⟨σ, p, q, χ, ?_, hp, hq, fun x ↦ isOfFinOrder_iff_pow_eq_one.2
    ⟨m, hm, hkill x⟩, hEq⟩
  let N := n * q.toNat * m
  have hN : 0 < N := Nat.mul_pos (Nat.mul_pos hn (by omega)) hm
  have hpow (y : l) : y ^ N ∈ σ.fieldRange := by
    by_cases hy : y = 0
    · rw [hy, zero_pow hN.ne']
      exact σ.fieldRange.zero_mem
    let u := Units.mk0 y hy
    obtain ⟨x, hx⟩ := hcov u
    have he := hEq x
    rw [← Int.toNat_of_nonneg hq.le, zpow_natCast] at he
    have hu : u ^ N = (Units.map (σ : k →* l) x ^ p) ^ m := by
      dsimp only [N]
      rw [pow_mul, pow_mul, ← hx, he, mul_pow, hkill, one_mul]
    have huval := congrArg Units.val hu
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      Units.val_zpow_eq_zpow_val] at huval
    change y ^ N = (σ (x : k) ^ p) ^ m at huval
    rw [huval]
    exact σ.fieldRange.pow_mem (σ.fieldRange.zpow_mem (σ.mem_fieldRange_self _) _) _
  exact fun y ↦ RingHom.mem_fieldRange.1 (mem_of_forall_pow_mem σ.fieldRange N hN hpow y)

end MilnorAlgDep.Kronecker
