module

public import Mathlib.LinearAlgebra.Lagrange
public import MilnorAlgDep.Kronecker.PolynomialPair.Descent
public import MilnorAlgDep.Kronecker.PolynomialPair.Ultrapower

/-!
# The polynomial-pair lemma

This result is not in the blueprint. A finite-kernel multiplicative homomorphism
satisfying a polynomial relation on pairs summing to one is a rational power of
a field embedding up to a torsion character. The proof applies Blueprint Theorem A
to ultrapowers and descends to the original fields.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker

open Filter MvPolynomial PolynomialPair

variable {k l : Type*} [Field k] [Field l]

private theorem isOfFinOrder_of_finite_corrections {K : Type*} [Field K]
    (k₀ : Subfield K) (C : Kˣ →* lˣ) {x : Kˣ} (hx : (x : K) ∉ k₀)
    {S : Set l} (hS : S.Finite) (hC : ∀ x : Kˣ, (x : K) ∉ k₀ → (C x : l) ∈ S)
    {c : Kˣ} (hc : (c : K) ∈ k₀) : IsOfFinOrder (C c) := by
  apply finite_powers.1
  refine Set.Finite.of_injOn (f := fun z : lˣ ↦ ((z * C x : lˣ) : l)) ?_
    (Units.val_injective.comp (mul_left_injective (C x))).injOn hS
  rintro _ ⟨j, rfl⟩
  have hj : (↑(c ^ j * x) : K) ∉ k₀ := by
    intro hz
    apply hx
    have hdiv := k₀.div_mem hz (k₀.pow_mem hc j)
    rw [Units.val_mul, Units.val_pow_eq_pow_val,
      mul_div_cancel_left₀ _ (pow_ne_zero _ c.ne_zero)] at hdiv
    exact hdiv
  simpa only [map_mul, map_pow] using hC (c ^ j * x) hj

/-- The polynomial-pair lemma, which is not in the blueprint. A finite-kernel homomorphism
on units of characteristic-zero fields satisfying a nonzero polynomial relation on pairs
summing to one is a rational power of a field embedding up to a torsion character.
The proof applies Blueprint Theorem A to ultrapowers and descends the resulting embedding. -/
theorem exists_ringHom_pow_eq_of_polynomial_relation [CharZero k] [CharZero l]
    (β : kˣ →* lˣ) (hβ : (β.ker : Set kˣ).Finite)
    (F : MvPolynomial (Fin 2) l) (hF : F ≠ 0)
    (h : ∀ x y : kˣ, (x : k) + y = 1 → MvPolynomial.eval ![(β x : l), (β y : l)] F = 0) :
    ∃ (σ : k →+* l) (p q : ℤ) (χ : kˣ →* lˣ), p ≠ 0 ∧ 0 < q ∧
      (∀ x, IsOfFinOrder (χ x)) ∧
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
  refine ⟨σ, p, (q : ℤ), χ, hp, Int.natCast_pos.2 hq, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact isOfFinOrder_of_finite_corrections (constants U k) C ha' hS hmem ⟨x, rfl⟩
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

/-- The polynomial-pair lemma with surjective embedding when the cokernel has bounded
exponent and the target field has finitely many roots of unity. -/
theorem exists_surjective_ringHom_pow_eq_of_polynomial_relation [CharZero k] [CharZero l]
    (β : kˣ →* lˣ) (hβ : (β.ker : Set kˣ).Finite)
    (F : MvPolynomial (Fin 2) l) (hF : F ≠ 0)
    (h : ∀ x y : kˣ, (x : k) + y = 1 → MvPolynomial.eval ![(β x : l), (β y : l)] F = 0)
    (hcoker : ∃ n : ℕ, 0 < n ∧ ∀ y : lˣ, ∃ x : kˣ, β x = y ^ n)
    (hμ : {y : lˣ | IsOfFinOrder y}.Finite) :
    ∃ (σ : k →+* l) (p q : ℤ) (χ : kˣ →* lˣ), Function.Surjective σ ∧
      p ≠ 0 ∧ 0 < q ∧ (∀ x, IsOfFinOrder (χ x)) ∧
      ∀ x : kˣ, β x ^ q = χ x * Units.map (σ : k →* l) x ^ p := by
  obtain ⟨σ, p, q, χ, hp, hq, hχ, hEq⟩ :=
    exists_ringHom_pow_eq_of_polynomial_relation β hβ F hF h
  refine ⟨σ, p, q, χ, ?_, hp, hq, hχ, hEq⟩
  obtain ⟨n, hn, hcov⟩ := hcoker
  let μ := CommGroup.torsion lˣ
  have : Finite μ := hμ
  let m := Nat.card μ
  have hm : 0 < m := Nat.card_pos
  have hkill (x : kˣ) : χ x ^ m = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨χ x, hχ x⟩ : μ)))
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
