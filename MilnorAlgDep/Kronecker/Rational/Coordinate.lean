module

public import MilnorAlgDep.Kronecker.Rational.Points

/-!
# Functions with a single simple pole at a point of degree one

Generic lemma over curve data, used in step 5 of the proof of the theorem for rational function
fields in the working notes ("coordinates"): if `y` has a simple pole at a point `P₁` of degree
one and no other pole, then for every constant `e` the function `y - e` has exactly one zero, which
is simple and of degree one (`Kronecker.CurveData.exists_zero_sub_of_simple_pole`). This is the
product formula `∑ deg P · ord_P (y - e) = 0`: the pole contributes `-1`, and the zeros have to
contribute `+1`. Such a `y` is a coordinate on the curve (which then has genus `0`); the map
`e ↦ (y = e)` is a bijection from the constants to the points of degree one other than `P₁`.
-/

@[expose] public section

namespace MilnorAlgDep

namespace Kronecker

open WithZero Function

namespace CurveData

variable {L : Type*} [Field L] {l : Subfield L} {Y : Type*} {D : CurveData L l Y}

/-- **A function with a single simple pole at a point of degree one** takes every constant value
exactly once: if `ord_{P₁} y = -1`, `deg P₁ = 1` and `ord_P y ≥ 0` for `P ≠ P₁`, then for every
constant `e` there is a point `P ≠ P₁` of degree one with `ord_P (y - e) = 1`, and
`ord_{P'} (y - e) = 0` at every other point `P' ≠ P₁`; also `ord_{P₁} (y - e) = -1`. -/
theorem exists_zero_sub_of_simple_pole {P₁ : Y} (hdeg : D.deg P₁ = 1) {y : L}
    (hy1 : D.ord P₁ y = -1) (hy : ∀ P, P ≠ P₁ → 0 ≤ D.ord P y) {e : L} (he : e ∈ l) :
    ∃ P, P ≠ P₁ ∧ D.deg P = 1 ∧ D.ord P (y - e) = 1 ∧ D.ord P₁ (y - e) = -1 ∧
      ∀ P', P' ≠ P → P' ≠ P₁ → D.ord P' (y - e) = 0 := by
  classical
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [ord_zero] at hy1
    exact absurd hy1 (by norm_num)
  have hvy1 : 1 < D.v P₁ y := by
    rw [← ord_neg_iff hy0, hy1]
    norm_num
  have hve (P : Y) : D.v P e ≤ 1 := by
    rcases eq_or_ne e 0 with rfl | he0
    · rw [map_zero]; exact zero_le
    · exact (D.v_eq_one_of_mem P he he0).le
  -- the pole of `y - e`
  have hv1 : D.v P₁ (y - e) = D.v P₁ y :=
    Valuation.map_sub_eq_of_lt_left _ ((hve P₁).trans_lt hvy1)
  have hye0 : y - e ≠ 0 := by
    intro h
    rw [h, map_zero] at hv1
    exact absurd (hv1 ▸ hvy1) (not_lt.2 zero_le)
  have hord1 : D.ord P₁ (y - e) = -1 := by
    rw [← hy1, ord, ord, hv1]
  -- no other poles
  have hnonneg (P : Y) (hP : P ≠ P₁) : 0 ≤ D.ord P (y - e) := by
    have hvy : D.v P y ≤ 1 := by
      by_contra h
      push Not at h
      exact absurd (hy P hP) (not_le.2 ((ord_neg_iff hy0).2 h))
    have : D.v P (y - e) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hvy (hve P))
    by_contra h
    push Not at h
    exact absurd this (not_le.2 ((ord_neg_iff hye0).1 h))
  -- a zero
  have hnot : y - e ∉ l := notMem_of_v_ne_one hye0 (by rw [hv1]; exact hvy1.ne')
  obtain ⟨P, hP⟩ := exists_v_lt_one (D := D) hnot
  have hPpos : 0 < D.ord P (y - e) := (ord_pos_iff hye0).2 hP
  have hPP₁ : P ≠ P₁ := by
    rintro rfl
    rw [hord1] at hPpos
    exact absurd hPpos (by norm_num)
  -- the product formula on a finite set containing the support, `P` and `P₁`
  set f : Y → ℤ := fun Q ↦ (D.deg Q : ℤ) * D.ord Q (y - e)
  have hfin : (support f).Finite := (finite_support_ord (D := D) hye0).subset fun Q hQ h0 ↦
    hQ (by change (D.deg Q : ℤ) * D.ord Q (y - e) = 0; rw [show D.ord Q (y - e) = 0 from h0,
      mul_zero])
  set T : Finset Y := insert P (insert P₁ hfin.toFinset)
  have hsum : ∑ Q ∈ T, f Q = 0 := by
    rw [← finsum_eq_sum_of_support_subset f (s := T) fun Q hQ ↦ by
      simp only [T, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
        Set.Finite.mem_toFinset]
      exact Or.inr (Or.inr hQ)]
    exact finsum_deg_mul_ord hye0
  rw [← Finset.add_sum_erase T f (Finset.mem_insert_self P _),
    ← Finset.add_sum_erase (T.erase P) f (Finset.mem_erase.2 ⟨Ne.symm hPP₁,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)] at hsum
  have hfP₁ : f P₁ = -1 := by
    change (D.deg P₁ : ℤ) * D.ord P₁ (y - e) = -1
    rw [hdeg, hord1, Nat.cast_one, one_mul]
  have hrest : 0 ≤ ∑ Q ∈ (T.erase P).erase P₁, f Q := by
    refine Finset.sum_nonneg fun Q hQ ↦ ?_
    have hQ₁ : Q ≠ P₁ := Finset.ne_of_mem_erase hQ
    exact mul_nonneg (Nat.cast_nonneg _) (hnonneg Q hQ₁)
  have hfP : 1 ≤ f P := by
    change 1 ≤ (D.deg P : ℤ) * D.ord P (y - e)
    have := D.deg_pos P
    nlinarith
  have hfP1 : f P = 1 := by linarith
  have hrest0 : ∑ Q ∈ (T.erase P).erase P₁, f Q = 0 := by linarith
  have hdegP : (D.deg P : ℤ) = 1 ∧ D.ord P (y - e) = 1 := by
    have h := hfP1
    change (D.deg P : ℤ) * D.ord P (y - e) = 1 at h
    exact Int.eq_one_or_neg_one_of_mul_eq_one' h |>.resolve_right fun h' ↦ by
      have := D.deg_pos P
      omega
  refine ⟨P, hPP₁, by exact_mod_cast hdegP.1, hdegP.2, hord1, fun P' hP' hP'₁ ↦ ?_⟩
  have hfP' : f P' = 0 := by
    by_cases hT : P' ∈ (T.erase P).erase P₁
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ ↦
        mul_nonneg (Nat.cast_nonneg _) (hnonneg Q (Finset.ne_of_mem_erase hQ))).1 hrest0 P' hT
    · by_contra h
      apply hT
      simp only [Finset.mem_erase, T, Finset.mem_insert, Set.Finite.mem_toFinset]
      exact ⟨hP'₁, hP', Or.inr (Or.inr h)⟩
  change (D.deg P' : ℤ) * D.ord P' (y - e) = 0 at hfP'
  exact (mul_eq_zero.1 hfP').resolve_left (by have := D.deg_pos P'; omega)

end CurveData

end Kronecker

end MilnorAlgDep
