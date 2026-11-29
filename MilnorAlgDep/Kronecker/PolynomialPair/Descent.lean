module

public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Polynomial relations and their specializations

This file is not in the blueprint. It supplies the polynomial algebra for descent in the
polynomial-pair lemma: a single relation for powered pairs, and a finite set of possible
scaling factors obtained by evaluating a polynomial identity at zero.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.PolynomialPair

open MvPolynomial

universe v

variable {l : Type*} [Field l]

/-- A uniform relation for the coordinatewise positive powers of all zeros of a polynomial. -/
theorem exists_relation_pow (F : MvPolynomial (Fin 2) l) (hF : F ≠ 0) (q : ℕ) (hq : 0 < q) :
    ∃ G : MvPolynomial (Fin 2) l, G ≠ 0 ∧
      ∀ {L : Type v} [Field L] (c : l →+* L) (v : Fin 2 → L),
        eval₂ c v F = 0 → eval₂ c (fun i ↦ v i ^ q) G = 0 := by
  let e : MvPolynomial (Fin 2) l →+* MvPolynomial (Fin 2) l :=
    eval₂Hom C (fun i ↦ X i ^ q)
  have hC (a : l) : C a ∈ e.range := ⟨C a, eval₂Hom_C _ _ _⟩
  have hX (i : Fin 2) : X i ^ q ∈ e.range := ⟨X i, by simp [e]⟩
  have hIX (i : Fin 2) : IsIntegral e.range (X i : MvPolynomial (Fin 2) l) := by
    apply IsIntegral.of_pow hq
    exact isIntegral_algebraMap (x := (⟨X i ^ q, hX i⟩ : e.range))
  have hIF : IsIntegral e.range F := by
    clear hF
    induction F using MvPolynomial.induction_on with
    | C a => exact isIntegral_algebraMap (x := (⟨C a, hC a⟩ : e.range))
    | add _ _ hp hq => exact hp.add hq
    | mul_X _ i hp => exact hp.mul (hIX i)
  obtain ⟨b, hb, hdiv⟩ := hIF.isAlgebraic.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hF)
  obtain ⟨G, hG⟩ := b.property
  refine ⟨G, fun hz ↦ hb (Subtype.ext (hG.symm.trans (hz ▸ map_zero e))), ?_⟩
  intro L _ c v hv
  have he : (eval₂Hom c v).comp e = eval₂Hom c (fun i ↦ v i ^ q) := by
    apply MvPolynomial.ringHom_ext <;> simp [e]
  have H : eval₂Hom c v (b : MvPolynomial (Fin 2) l) = 0 := by
    obtain ⟨D, hD⟩ := hdiv
    rw [show b.val = F * D from hD, map_mul]
    exact mul_eq_zero_of_left hv _
  rw [← coe_eval₂Hom, ← he]
  exact (RingHom.congr_arg (eval₂Hom c v) hG).trans H

/-- Evaluating after splitting off the first variable agrees with multivariate evaluation. -/
private theorem eval₂_finSucc {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} (c : R →+* S)
    (x : S) (v : Fin n → S) (F : MvPolynomial (Fin (n + 1)) R) :
    Polynomial.eval₂ (eval₂Hom c v) x (finSuccEquiv R n F) =
      eval₂ c (Fin.cases x v) F := by
  have h : (Polynomial.eval₂RingHom (eval₂Hom c v) x).comp
      (finSuccEquiv R n).toRingEquiv.toRingHom = eval₂Hom c (Fin.cases x v) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  exact RingHom.congr_fun h F

/-- Express a two-entry vector as a head and a singleton tail. -/
private theorem pair_eq_cases {M : Type*} (x y : M) :
    (![x, y] : Fin 2 → M) = Fin.cases x (fun _ : Fin 1 ↦ y) := by
  ext i
  fin_cases i <;> rfl

/-- The first-variable evaluation formula specialized to a pair. -/
theorem eval₂_pair_finSucc {R S : Type*} [CommRing R] [CommRing S] (c : R →+* S)
    (x y : S) (F : MvPolynomial (Fin 2) R) :
    Polynomial.eval₂ (eval₂Hom c (fun _ : Fin 1 ↦ y)) x (finSuccEquiv R 1 F) =
      eval₂ c ![x, y] F := by
  rw [pair_eq_cases, eval₂_finSucc]

/-- Reverse the polynomial in one variable to transfer a relation to the inverse coordinate. -/
private theorem exists_relation_inv_first (F : MvPolynomial (Fin 2) l) (hF : F ≠ 0) :
    ∃ G : MvPolynomial (Fin 2) l, G ≠ 0 ∧
      ∀ {L : Type v} [Field L] (c : l →+* L) (x y : L), x ≠ 0 →
        eval₂ c ![x, y] F = 0 → eval₂ c ![x⁻¹, y] G = 0 := by
  let E := finSuccEquiv l 1
  let G := E.symm (E F).reverse
  have hG : G ≠ 0 := by
    intro hz
    apply hF (E.injective ?_)
    simpa [G, Polynomial.reverse_eq_zero] using congrArg E hz
  refine ⟨G, hG, ?_⟩
  intro L _ c x y hx hFxy
  rw [← eval₂_pair_finSucc] at hFxy ⊢
  change Polynomial.eval₂ (eval₂Hom c (fun _ : Fin 1 ↦ y)) x⁻¹
    (E (E.symm (E F).reverse)) = 0
  rw [AlgEquiv.apply_symm_apply]
  let : Invertible x := invertibleOfNonzero hx
  rw [← invOf_eq_inv x, Polynomial.eval₂_reverse_eq_zero_iff]
  exact hFxy

/-- A uniform relation for the coordinatewise inverses of all nonzero zeros of a polynomial. -/
theorem exists_relation_inv (F : MvPolynomial (Fin 2) l) (hF : F ≠ 0) :
    ∃ G : MvPolynomial (Fin 2) l, G ≠ 0 ∧
      ∀ {L : Type v} [Field L] (c : l →+* L) (x y : L), x ≠ 0 → y ≠ 0 →
        eval₂ c ![x, y] F = 0 → eval₂ c ![x⁻¹, y⁻¹] G = 0 := by
  let s : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hrename {L : Type v} [Field L] (c : l →+* L) (x y : L)
      (P : MvPolynomial (Fin 2) l) : eval₂ c ![x, y] (rename s P) = eval₂ c ![y, x] P := by
    rw [eval₂_rename]
    congr 1
    ext i
    fin_cases i <;> simp [s]
  obtain ⟨P, hP, HP⟩ := exists_relation_inv_first F hF
  have hPr : rename s P ≠ 0 := by
    intro hz
    apply hP (rename_injective _ s.injective ?_)
    simpa only [map_zero] using hz
  obtain ⟨Q, hQ, HQ⟩ := exists_relation_inv_first (rename s P) hPr
  have hQr : rename s Q ≠ 0 := by
    intro hz
    apply hQ (rename_injective _ s.injective ?_)
    simpa only [map_zero] using hz
  refine ⟨rename s Q, hQr, fun c x y hx hy hxy ↦ ?_⟩
  rw [hrename]
  apply HQ c y x⁻¹ hy
  rw [hrename]
  exact HP c x y hx hxy

/-- Evaluating the substituted polynomial gives evaluation on the scaled pair. -/
private theorem eval₂_scaled_polynomial {L : Type v} [Field L] (c : l →+* L)
    (F : MvPolynomial (Fin 2) l) (a b : l) (n : ℕ) (t : L) :
    Polynomial.eval₂ c t (eval₂ Polynomial.C
      ![Polynomial.C a * Polynomial.X ^ n,
        Polynomial.C b * (1 - Polynomial.X) ^ n] F) =
      eval₂ c ![c a * t ^ n, c b * (1 - t) ^ n] F := by
  let e := Polynomial.eval₂RingHom c t
  have hC : e.comp Polynomial.C = c := RingHom.ext fun _ ↦ Polynomial.eval₂_C c t
  rw [show Polynomial.eval₂ c t = e from rfl, eval₂_comp_left, hC]
  congr 1
  ext i
  fin_cases i
  · change e (Polynomial.C a * Polynomial.X ^ n) = c a * t ^ n
    rw [map_mul, map_pow]
    simp [e]
  · change e (Polynomial.C b * (1 - Polynomial.X) ^ n) = c b * (1 - t) ^ n
    rw [map_mul, map_pow, map_sub, map_one]
    simp [e]

/-- At a transcendental element, a vanishing evaluation forces the polynomial to be zero. -/
private theorem eq_zero_of_eval₂_eq_zero {L : Type v} [Field L] (c : l →+* L) (t : L)
    (ht : ¬ IsAlgebraic c.fieldRange t) (P : Polynomial l)
    (h : Polynomial.eval₂ c t P = 0) : P = 0 := by
  by_contra hP
  let e := c.rangeRestrictFieldEquiv
  refine ht ⟨P.map e.toRingHom, ?_, ?_⟩
  · intro hz
    exact hP (Polynomial.map_injective e.toRingHom e.injective
      (by simpa only [Polynomial.map_zero] using hz))
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact h

/-- A fixed nonzero relation bounds the possible second scaling factors of a pair
parametrized by positive powers of a transcendental element and its complement. -/
theorem exists_finite_scalings {L : Type v} [Field L] (c : l →+* L)
    (F : MvPolynomial (Fin 2) l) (hF : F ≠ 0) (n : ℕ) (hn : 0 < n) :
    ∃ S : Set l, S.Finite ∧
      ∀ (a b : l) (t : L), ¬ IsAlgebraic c.fieldRange t → a ≠ 0 →
        eval₂ c ![c a * t ^ n, c b * (1 - t) ^ n] F = 0 → b ∈ S := by
  let E := finSuccEquiv l 1
  let Q := E F
  let P := Q /ₘ Polynomial.X ^ Q.rootMultiplicity 0
  have hQ : Q ≠ 0 := by
    intro hz
    exact hF (E.injective (hz.trans (map_zero E).symm))
  have hP0 : P.eval 0 ≠ 0 := by
    have hP0' : P.eval 0 = Q.trailingCoeff := by
      simpa [P] using Polynomial.eval_divByMonic_eq_trailingCoeff_comp (p := Q) (t := 0)
    rw [hP0']
    exact Polynomial.trailingCoeff_ne_zero.2 hQ
  let R := uniqueAlgEquiv l (Fin 1) (P.eval 0)
  have hR : R ≠ 0 := by
    intro hz
    exact hP0 ((uniqueAlgEquiv l (Fin 1)).injective
      (hz.trans (map_zero (uniqueAlgEquiv l (Fin 1))).symm))
  refine ⟨{b | R.IsRoot b}, Polynomial.finite_setOfPred_isRoot hR, ?_⟩
  intro a b t ht ha hrel
  have hP : eval₂ c ![c a * t ^ n, c b * (1 - t) ^ n] (E.symm P) = 0 := by
    let x := c a * t ^ n
    let v : Fin 1 → L := fun _ ↦ c b * (1 - t) ^ n
    have hx : x ≠ 0 := mul_ne_zero (map_ne_zero c |>.2 ha) (pow_ne_zero _ fun hz ↦ by
      subst t
      exact ht isAlgebraic_zero)
    rw [← eval₂_pair_finSucc] at hrel ⊢
    change Polynomial.eval₂ (eval₂Hom c v) x Q = 0 at hrel
    rw [show Q = Polynomial.X ^ Q.rootMultiplicity 0 * P from by
      simpa [P] using (Q.pow_mul_divByMonic_rootMultiplicity_eq 0).symm,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hrel
    rw [AlgEquiv.apply_symm_apply]
    exact (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero _ hx)
  let T : Polynomial l := eval₂ Polynomial.C
    ![Polynomial.C a * Polynomial.X ^ n, Polynomial.C b * (1 - Polynomial.X) ^ n] (E.symm P)
  have hT : T = 0 := eq_zero_of_eval₂_eq_zero c t ht T
    ((eval₂_scaled_polynomial c (E.symm P) a b n t).trans hP)
  have hzero := congrArg (Polynomial.eval₂ (RingHom.id l) 0) hT
  rw [show T = _ from rfl, eval₂_scaled_polynomial] at hzero
  simp only [RingHom.id_apply, zero_pow hn.ne', mul_zero, sub_zero, one_pow, mul_one,
    Polynomial.eval₂_zero] at hzero
  rw [← eval₂_pair_finSucc, AlgEquiv.apply_symm_apply, Polynomial.eval₂_at_zero]
    at hzero
  have hz : eval₂ (RingHom.id l) (fun _ : Fin 1 ↦ b) (P.eval 0) = 0 := by
    rw [← Polynomial.eval₂_id, Polynomial.eval₂_at_zero, RingHom.id_apply]
    exact hzero
  change R.eval b = 0
  simpa only [Polynomial.eval₂_id] using
    (eval₂_const_uniqueAlgEquiv.trans hz : Polynomial.eval₂ (RingHom.id l) b R = 0)

/-- The finite scaling bound also holds for negative powers, by reversing both variables. -/
theorem exists_finite_zpow_scalings {L : Type v} [Field L] (c : l →+* L)
    (F : MvPolynomial (Fin 2) l) (hF : F ≠ 0) (p : ℤ) (hp : p ≠ 0) :
    ∃ S : Set l, S.Finite ∧
      ∀ (a b : l) (t : L), ¬ IsAlgebraic c.fieldRange t → a ≠ 0 → b ≠ 0 →
        eval₂ c ![c a * t ^ p, c b * (1 - t) ^ p] F = 0 → b ∈ S := by
  cases p with
  | ofNat n =>
    obtain ⟨S, hS, H⟩ := exists_finite_scalings c F hF n
      (Nat.pos_of_ne_zero fun hz ↦ hp (by simp [hz]))
    exact ⟨S, hS, fun a b t ht ha _ h ↦ H a b t ht ha (by simpa using h)⟩
  | negSucc n =>
    obtain ⟨G, hG, hrev⟩ := exists_relation_inv F hF
    obtain ⟨S, hS, H⟩ := exists_finite_scalings c G hG (n + 1) (Nat.succ_pos n)
    refine ⟨Inv.inv '' S, hS.image _, fun a b t ht ha hb h ↦ ?_⟩
    have ht₀ : t ≠ 0 := fun hz ↦ ht (hz ▸ isAlgebraic_zero)
    have ht₁ : 1 - t ≠ 0 := by
      intro hz
      have hz' : t = 1 := (sub_eq_zero.1 hz).symm
      exact ht (hz' ▸ isAlgebraic_one)
    have hrev' := hrev c _ _
      (mul_ne_zero (map_ne_zero c |>.2 ha) (zpow_ne_zero _ ht₀))
      (mul_ne_zero (map_ne_zero c |>.2 hb) (zpow_ne_zero _ ht₁)) h
    have hpos : eval₂ c
        ![c a⁻¹ * t ^ (n + 1), c b⁻¹ * (1 - t) ^ (n + 1)] G = 0 := by
      simpa only [Int.negSucc_eq, ← Int.natCast_succ, zpow_neg, zpow_natCast,
        mul_inv, inv_inv, map_inv₀] using hrev'
    exact ⟨b⁻¹, H a⁻¹ b⁻¹ t ht (inv_ne_zero ha) hpos, inv_inv b⟩

end MilnorAlgDep.Kronecker.PolynomialPair
