module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import MilnorAlgDep.Heights.FunctionField.Defs
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Projective section counts

Stage I, Lemma 5 of `notes/heights-function-fields.md`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti AlgebraicGeometry

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- The multiplicative classes of nonzero sections of a divisor.
Stage I, Lemma 5 of `notes/heights-function-fields.md`. -/
def sections (D : Divisor k K) := {x : PG k K | ∀ P, -D P ≤ ordClass P x}

/-- Two units represent the same projective point exactly when their classes modulo the image
of the base-field units are equal (Stage I, Lemma 5 of `notes/heights-function-fields.md`). -/
theorem projective_mk_eq_iff (x y : Kˣ) :
    Projectivization.mk k (x : K) x.ne_zero = Projectivization.mk k (y : K) y.ne_zero ↔
      (x : PG k K) = (y : PG k K) := by
  rw [Projectivization.mk_eq_mk_iff, QuotientGroup.eq_iff_div_mem, mem_constUnits,
    Units.val_div_eq_div_val]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (eq_div_iff y.ne_zero).mpr (by
      simpa only [Units.smul_def, Algebra.smul_def] using ha)⟩
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, map_zero] at ha
      exact div_ne_zero x.ne_zero y.ne_zero ha.symm
    exact ⟨Units.mk0 a ha0, by
      simpa only [Units.smul_def, Units.val_mk0, Algebra.smul_def] using
        (eq_div_iff y.ne_zero).mp ha⟩

/-- A unit class modulo the image of the base-field units viewed as a projective point over
the base field.
Stage I, Lemma 5 of `notes/heights-function-fields.md`. -/
def projectivePoints : PG k K ≃ Projectivization k K := by
  refine Equiv.ofBijective (fun x : PG k K ↦ Projectivization.mk k (x.out : K) x.out.ne_zero)
    ⟨?_, ?_⟩
  · intro x y h
    exact (Quotient.out_eq x).symm.trans
      (((projective_mk_eq_iff x.out y.out).mp h).trans (Quotient.out_eq y))
  · refine Projectivization.ind fun z hz ↦ ?_
    let x := Units.mk0 z hz
    exact ⟨(x : PG k K), (projective_mk_eq_iff _ x).mpr (Quotient.out_eq _)⟩

/-- The class of a given unit gives the projective point of that unit's underlying nonzero vector.
Stage I, Lemma 5 of `notes/heights-function-fields.md`. -/
theorem projectivePoints_mk (x : Kˣ) :
    projectivePoints (x : PG k K) = Projectivization.mk k (x : K) x.ne_zero :=
  (projective_mk_eq_iff _ x).mpr (Quotient.out_eq _)

/-- The classes of nonzero sections identified with projective points of the Riemann–Roch space.
Stage I, Lemma 5 of `notes/heights-function-fields.md`. -/
def sectionPoints (D : Divisor k K) : sections D ≃ Projectivization k (riemannRochSpace D) :=
  by
    let S := riemannRochSpace D
    let f (x : sections D) : S :=
      ⟨(x.val.out : K), (mem_riemannRochSpace_iff_neg_le_ord x.val.out.ne_zero).mpr fun P ↦ by
        rw [← ordClass_mk, show (x.val.out : PG k K) = x.val from Quotient.out_eq _]
        exact x.property P⟩
    let hf (x : sections D) : f x ≠ 0 := fun h ↦
      x.val.out.ne_zero (congrArg Subtype.val h)
    let incl := Projectivization.map S.subtype Subtype.val_injective
    refine Equiv.ofBijective (fun x ↦ Projectivization.mk k (f x) (hf x)) ⟨?_, ?_⟩
    · intro x y h
      have hp := congrArg incl h
      exact Subtype.ext ((Quotient.out_eq x.val).symm.trans
        (((projective_mk_eq_iff x.val.out y.val.out).mp hp).trans (Quotient.out_eq y.val)))
    · refine Projectivization.ind fun v hv ↦ ?_
      have hv0 : (v : K) ≠ 0 := fun h ↦ hv (Subtype.ext h)
      let x := Units.mk0 (v : K) hv0
      let z : sections D := ⟨(x : PG k K), fun P ↦ by
        rw [ordClass_mk]
        exact (mem_riemannRochSpace_iff_neg_le_ord hv0).mp v.property P⟩
      refine ⟨z, Projectivization.map_injective S.subtype Subtype.val_injective ?_⟩
      exact (projective_mk_eq_iff _ x).mpr (Quotient.out_eq _)

/-- Over a finite base, `Nat.card (sections D)` is the geometric sum of length `Divisor.dim D`.
For a function field the Riemann–Roch space is finite-dimensional, so this gives the ordinary
point count. In infinite dimension both natural-number expressions are zero.
Stage I, Lemma 5 of `notes/heights-function-fields.md`. -/
theorem sections_card [Finite k] (D : Divisor k K) :
    Nat.card (sections D) = ∑ i ∈ Finset.range (Divisor.dim D), Nat.card k ^ i := by
  rw [Nat.card_congr (sectionPoints D)]
  exact Projectivization.card_of_finrank k (riemannRochSpace D) (Divisor.dim_def D).symm

/-- Taking an integer power of a unit class multiplies its normalized place order by the
exponent. -/
private theorem Counts.ordClass_zpow (P : Place k K) (x : PG k K) (n : ℤ) :
    ordClass P (x ^ n) = n * ordClass P x := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_zpow, ordClass_mk, Units.val_zpow_eq_zpow_val,
    P.ord_zpow, ordClass_mk]

/-- A signed order match induces a bijection on projective sections after reindexing the divisor.
Stage I, Lemma 5 of `notes/heights-function-fields.md`. -/
theorem sections_equiv (u : PG k K ≃* PG l L) (a : Action k K l L) (h : Orders u a)
    (D : Divisor k K) : Nonempty (sections D ≃ sections (Finsupp.domCongr a.1 D)) := by
  have hs : (a.2 : ℤ) * (a.2 : ℤ) = 1 := by
    rcases Int.units_eq_one_or a.2 with hs | hs <;> simp [hs]
  have horient : Function.Involutive (fun x : PG l L ↦ x ^ (a.2 : ℤ)) := by
    intro x
    change (x ^ (a.2 : ℤ)) ^ (a.2 : ℤ) = x
    rw [← zpow_mul, hs, zpow_one]
  refine ⟨(u.toEquiv.trans (horient.toPerm _)).subtypeEquiv fun x ↦ ?_⟩
  change (∀ P, -D P ≤ ordClass P x) ↔
    ∀ W, -(Finsupp.domCongr a.1 D) W ≤ ordClass W (u x ^ (a.2 : ℤ))
  refine a.1.forall_congr fun P ↦ ?_
  simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply,
    Counts.ordClass_zpow, h P x, ← mul_assoc, hs, one_mul]

/-- The Riemann–Roch dimension equals degree plus one minus genus beyond a uniform bound.
Stage I, Lemma 5 of `notes/heights-function-fields.md`. -/
def LargeRR (k K : Type*) [Field k] [Field K] [Algebra k K] : Prop :=
  ∃ N : ℤ, ∀ D : Divisor k K, N ≤ Divisor.degree D →
    (Divisor.dim D : ℤ) = Divisor.degree D + 1 - genus k K

/-- Increasing the length of a geometric sum gives an affine recurrence. -/
private theorem Counts.geom_sum_step (q : ℤ) (r d : ℕ) :
    (∑ i ∈ Finset.range (r + d), q ^ i) =
      q ^ d * (∑ i ∈ Finset.range r, q ^ i) + ∑ i ∈ Finset.range d, q ^ i := by
  rw [Nat.add_comm r d, Finset.sum_range_add]
  simp only [pow_add, Finset.mul_sum, add_comm]

/-- For `d > 0` and `j ≥ g`, the expected dimension `jd + 1 − g` is nonnegative. -/
private theorem Counts.dimension_nonneg {j d g : ℕ} (hd : 0 < d) (hj : g ≤ j) :
    0 ≤ (j : ℤ) * d + 1 - g := by
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have hj' : (g : ℤ) ≤ j := by exact_mod_cast hj
  have := le_mul_of_one_le_right (Int.natCast_nonneg j) hd'
  omega

/-- When the starting integer expression for the dimension is nonnegative, increasing the place
multiple by one adds the place degree to the expression after conversion to natural numbers. -/
private theorem Counts.dimension_step {j d g : ℕ} (h : 0 ≤ (j : ℤ) * d + 1 - g) :
    (((j + 1 : ℕ) : ℤ) * d + 1 - g).toNat = ((j : ℤ) * d + 1 - g).toNat + d := by
  have he : (((j + 1 : ℕ) : ℤ) * d + 1 - g) = ((j : ℤ) * d + 1 - g) + d := by
    push_cast
    ring
  rw [he, Int.toNat_add h (Int.natCast_nonneg d), Int.toNat_natCast]

/-- For bases greater than one and positive place degrees, equality of eventual geometric sums
along place multiples determines the bases, degrees and genus parameters.
Stage I, Lemma 5 of `notes/heights-function-fields.md`. -/
theorem count_tail {q Q d e g G : ℕ} (hq : 1 < q) (hQ : 1 < Q) (hd : 0 < d) (he : 0 < e)
    (h : ∃ N : ℕ, ∀ j ≥ N,
      (∑ i ∈ Finset.range ((j : ℤ) * d + 1 - g).toNat, q ^ i) =
        ∑ i ∈ Finset.range ((j : ℤ) * e + 1 - G).toNat, Q ^ i) :
    q = Q ∧ d = e ∧ g = G := by
  obtain ⟨N, hN⟩ := h
  let j := N + g + G
  let C (n : ℕ) := ∑ i ∈ Finset.range ((n : ℤ) * d + 1 - g).toNat, (q : ℤ) ^ i
  let C' (n : ℕ) := ∑ i ∈ Finset.range ((n : ℤ) * e + 1 - G).toNat, (Q : ℤ) ^ i
  let A := ∑ i ∈ Finset.range d, (q : ℤ) ^ i
  let A' := ∑ i ∈ Finset.range e, (Q : ℤ) ^ i
  -- On the common tail, both affine recurrences act on the same counts.
  have heq (n : ℕ) (hn : j ≤ n) : C n = C' n := by
    dsimp [C, C']
    exact_mod_cast hN n (by dsimp [j] at hn; omega)
  have hleft (n : ℕ) (hn : j ≤ n) : C (n + 1) = (q : ℤ) ^ d * C n + A := by
    have hr := Counts.dimension_nonneg hd (show g ≤ n by dsimp [j] at hn; omega)
    simp only [C, A, Counts.dimension_step hr, Counts.geom_sum_step]
  have hright (n : ℕ) (hn : j ≤ n) : C (n + 1) = (Q : ℤ) ^ e * C n + A' := by
    have hr := Counts.dimension_nonneg he (show G ≤ n by dsimp [j] at hn; omega)
    rw [heq (n + 1) (by omega), heq n hn]
    simp only [C', A', Counts.dimension_step hr, Counts.geom_sum_step]
  have hA : 0 < A := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [show A = ∑ i ∈ Finset.range (m + 1), (q : ℤ) ^ i by simp only [A, hm],
      Finset.sum_range_succ', pow_zero]
    positivity
  have hdiff : C (j + 1) - C j ≠ 0 := by
    have hC : 0 ≤ C j := by dsimp [C]; positivity
    have hbase : (1 : ℤ) ≤ (q : ℤ) ^ d := one_le_pow₀ (by exact_mod_cast hq.le)
    have hprod := mul_nonneg (sub_nonneg.mpr hbase) hC
    have hstep := hleft j le_rfl
    exact ne_of_gt (by nlinarith only [hprod, hA, hstep])
  -- Three consecutive counts determine the common multiplier.
  have hB : (q : ℤ) ^ d = (Q : ℤ) ^ e := by
    apply mul_right_cancel₀ hdiff
    linear_combination (hright (j + 1) (by omega) - hright j le_rfl) -
      (hleft (j + 1) (by omega) - hleft j le_rfl)
  have hAeq : A = A' := by
    have hstep := hleft j le_rfl
    rw [hB] at hstep
    exact add_left_cancel (hstep.symm.trans (hright j le_rfl))
  -- The constant terms recover the bases by the fraction-free geometric-sum formula.
  have hqQ : q = Q := by
    have hk := geom_sum_mul (q : ℤ) d
    have hl := geom_sum_mul (Q : ℤ) e
    change A * ((q : ℤ) - 1) = (q : ℤ) ^ d - 1 at hk
    change A' * ((Q : ℤ) - 1) = (Q : ℤ) ^ e - 1 at hl
    rw [hB] at hk
    rw [← hAeq] at hl
    have hsub := mul_left_cancel₀ hA.ne' (hk.trans hl.symm)
    omega
  subst Q
  have hde : d = e := Nat.pow_right_injective (by omega : 2 ≤ q) (by exact_mod_cast hB)
  subst e
  refine ⟨rfl, rfl, ?_⟩
  have hpow : (q : ℤ) ^ ((j : ℤ) * d + 1 - g).toNat =
      (q : ℤ) ^ ((j : ℤ) * d + 1 - G).toNat := by
    have hk := geom_sum_mul (q : ℤ) ((j : ℤ) * d + 1 - g).toNat
    have hl := geom_sum_mul (q : ℤ) ((j : ℤ) * d + 1 - G).toNat
    change C j * ((q : ℤ) - 1) = _ at hk
    change C' j * ((q : ℤ) - 1) = _ at hl
    rw [heq j le_rfl] at hk
    omega
  have hr : ((j : ℤ) * d + 1 - g).toNat = ((j : ℤ) * d + 1 - G).toNat :=
    Nat.pow_right_injective (by omega : 2 ≤ q) (by exact_mod_cast hpow)
  have hr' := congrArg (fun n : ℕ ↦ (n : ℤ)) hr
  rw [Int.toNat_of_nonneg (Counts.dimension_nonneg hd (by dsimp [j]; omega)),
    Int.toNat_of_nonneg (Counts.dimension_nonneg hd (by dsimp [j]; omega))] at hr'
  omega

/-- With eventual Riemann–Roch at threshold `N`, the formula computes the section dimension of a
multiple `j` of a positive-degree place when `j ≥ N`. -/
private theorem Counts.dim_of_place_multiple (P : Place k K) (hP : 1 ≤ P.degree)
    {N : ℤ} (hRR : ∀ D : Divisor k K, N ≤ Divisor.degree D →
      (Divisor.dim D : ℤ) = Divisor.degree D + 1 - genus k K)
    (j : ℕ) (hj : N ≤ j) :
    Divisor.dim ((j : ℤ) • WeilDivisor.ofPoint P) =
      ((j : ℤ) * P.degree + 1 - genus k K).toNat := by
  have hdeg := Divisor.degree_zsmul (j : ℤ) (WeilDivisor.ofPoint P)
  rw [Divisor.degree_ofPoint] at hdeg
  have hP' : (1 : ℤ) ≤ P.degree := by exact_mod_cast hP
  have hbound : N ≤ Divisor.degree ((j : ℤ) • WeilDivisor.ofPoint P) := by
    rw [hdeg]
    exact hj.trans (le_mul_of_one_le_right (Int.natCast_nonneg j) hP')
  have hdim := hRR _ hbound
  rw [hdeg] at hdim
  simpa only [Int.toNat_natCast] using congrArg Int.toNat hdim

/-- For one-variable function fields over finite bases with eventual Riemann–Roch on each side,
a signed order match determines equal base-field sizes, genera and matched place degrees.
Stage I, Lemma 5 of `notes/heights-function-fields.md`. -/
theorem count_invariants [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (rK : LargeRR k K) (rL : LargeRR l L)
    (u : PG k K ≃* PG l L) (a : Action k K l L) (ha : Orders u a) :
    Nat.card k = Nat.card l ∧ genus k K = genus l L ∧ ∀ P, (a.1 P).degree = P.degree := by
  obtain ⟨NK, hNK⟩ := rK
  obtain ⟨NL, hNL⟩ := rL
  have recover (P : Place k K) :
      Nat.card k = Nat.card l ∧ P.degree = (a.1 P).degree ∧ genus k K = genus l L := by
    have hP := P.one_le_degree_of_isFunctionField hK
    have hW := (a.1 P).one_le_degree_of_isFunctionField hL
    refine count_tail Finite.one_lt_card Finite.one_lt_card hP hW
      ⟨NK.toNat + NL.toNat, fun j hj ↦ ?_⟩
    obtain ⟨s⟩ := sections_equiv u a ha ((j : ℤ) • WeilDivisor.ofPoint P)
    have hmap : Finsupp.domCongr a.1 ((j : ℤ) • WeilDivisor.ofPoint P) =
        (j : ℤ) • WeilDivisor.ofPoint (a.1 P) := by
      rw [← WeilDivisor.single_eq_zsmul_ofPoint, ← WeilDivisor.single_eq_zsmul_ofPoint,
        Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
    have hc := Nat.card_congr s
    rw [hmap, sections_card, sections_card,
      Counts.dim_of_place_multiple P hP hNK j (by omega),
      Counts.dim_of_place_multiple (a.1 P) hW hNL j (by omega)] at hc
    exact hc
  obtain ⟨P⟩ := Place.nonempty hK
  exact ⟨(recover P).1, (recover P).2.2, fun W ↦ (recover W).2.1.symm⟩

end MilnorAlgDep.Heights.FunctionField
