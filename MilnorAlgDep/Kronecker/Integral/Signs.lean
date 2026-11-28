module

public import MilnorAlgDep.Kronecker.Integral.Local
import Mathlib.Tactic.Linarith

/-!
# The signs

Kronecker programme, integral theorem for function fields of curves (issue #35), R5
Proposition 4.2 (items E12, E13 of R5 §9): all ramification signs `r_P` of the local
correspondence are equal.

## Main statements

* `Kronecker.LocalCorrespondence.finsum_zero_le_finsum_pole`: R5 Proposition 4.2 (ii), in the
  form used here. If `ψ x ≠ 1`, then `∑_{P : x ≡ 1 at π P} deg P ≤ ∑_P deg P · max (-ord_P ψ x, 0)`:
  `1 - ψ x` vanishes at every `P` with `x ≡ 1` at `π P` (exactness), and its poles are those of
  `ψ x`, with the same orders (product formula on `L`).
* `Kronecker.LocalCorrespondence.r_eq_r`: **R5 Proposition 4.2**, from (C5) and (C3) on `K`.

## Remarks on the proof

The proof follows R5 §4.2 (iii) but is arranged slightly differently: with
`a P = deg P · [F ≡ 1 at π P]`, `b P = deg P · [F ≡ 0 at π P]` and `s P = [r_P = -1]`, the
inequality (ii) applied to `F` and to `1 - F` reads `∑ a ≤ ∑ s b` and `∑ b ≤ ∑ s a` (here the
simplicity of the zeros of `F` and of `1 - F` and the fact that the only pole is over `Pm` are
used); adding, `∑ (1 - s) (a + b) ≤ 0`, which fails at `Pp`. The identity (i) of R5 is not
needed.
-/

@[expose] public section

namespace MilnorAlgDep

namespace Kronecker

open WithZero Function CurveData

variable {K L : Type*} [Field K] [Field L] {k : Subfield K} {l : Subfield L} {X Y : Type*}
  {DK : CurveData K k X} {DL : CurveData L l Y} {ψ : Kˣ →* Lˣ}

namespace LocalCorrespondence

variable (C : LocalCorrespondence DK DL ψ)

/-- **R5 Proposition 4.2 (ii)**, item E12 (Kronecker programme, integral theorem; issue #35), in
the form used here: if `ψ x ≠ 1`, the degree of the set of points `P` with `x ≡ 1` at `π P` is at
most the degree of the pole divisor of `ψ x`. -/
theorem finsum_zero_le_finsum_pole {x : Kˣ} (hx1 : (ψ x : L) ≠ 1) :
    ∑ᶠ P, (if DK.v (C.π P) (1 - x) < 1 then (DL.deg P : ℤ) else 0) ≤
      ∑ᶠ P, (DL.deg P : ℤ) * max (-DL.ord P (ψ x : L)) 0 := by
  set g : L := (ψ x : L)
  have hy : (1 : L) - g ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  have hfin := finite_support_ord (D := DL) hy
  set S := hfin.toFinset
  have hS (P : Y) (hP : P ∉ S) : DL.ord P (1 - g) = 0 := by
    rw [Set.Finite.mem_toFinset] at hP
    exact notMem_support.1 hP
  -- termwise bounds
  have h1 (P : Y) : (if DK.v (C.π P) (1 - x) < 1 then (DL.deg P : ℤ) else 0) ≤
      DL.deg P * max (DL.ord P (1 - g)) 0 := by
    split_ifs with h
    · have hx : x ∈ DK.oneUnits (C.π P) := by
        rw [mem_oneUnits, Valuation.map_sub_swap]
        exact h
      have hg := (C.map_mem_oneUnits_iff P x).2 hx
      rw [mem_oneUnits, Valuation.map_sub_swap, ← ord_pos_iff hy] at hg
      have := DL.deg_pos P
      nlinarith [le_max_left (DL.ord P (1 - g)) 0]
    · exact mul_nonneg (by positivity) (le_max_right _ _)
  have h2 (P : Y) : max (-DL.ord P (1 - g)) 0 = max (-DL.ord P g) 0 := by
    rcases lt_or_ge 1 (DL.v P g) with h | h
    · rw [ord, ord, Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one])]
    · have h' : 0 ≤ DL.ord P (1 - g) := by
        have : DL.v P (1 - g) ≤ 1 :=
          (Valuation.map_sub _ _ _).trans (max_le (by rw [map_one]) h)
        rcases this.lt_or_eq with h'' | h''
        · exact ((ord_pos_iff hy).2 h'').le
        · exact ((ord_eq_zero_iff hy).2 h'').ge
      have h'' : 0 ≤ DL.ord P g := by
        rcases h.lt_or_eq with h₃ | h₃
        · exact ((ord_pos_iff (ψ x).ne_zero).2 h₃).le
        · exact ((ord_eq_zero_iff (ψ x).ne_zero).2 h₃).ge
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  have hprod := finsum_deg_mul_ord (D := DL) hy
  have hsub (f : ℤ → ℤ) (hf : f 0 = 0) :
      support (fun P ↦ (DL.deg P : ℤ) * f (DL.ord P (1 - g))) ⊆ S := by
    intro P hP
    by_contra hPS
    exact hP (by simp only [hS P hPS, hf, mul_zero])
  have hsubA : support (fun P ↦ if DK.v (C.π P) (1 - x) < 1 then (DL.deg P : ℤ) else 0) ⊆ S := by
    intro P hP
    by_contra hPS
    have := h1 P
    rw [hS P hPS, max_self, mul_zero] at this
    exact hP (le_antisymm this (by beta_reduce; split_ifs <;> positivity))
  rw [finsum_eq_sum_of_support_subset (fun P ↦ (DL.deg P : ℤ) * DL.ord P (1 - g))
    (hsub id rfl)] at hprod
  rw [finsum_eq_sum_of_support_subset _ hsubA,
    show (fun P ↦ (DL.deg P : ℤ) * max (-DL.ord P g) 0) =
      fun P ↦ (DL.deg P : ℤ) * max (-DL.ord P (1 - g)) 0 from
      funext fun P ↦ by rw [← h2],
    finsum_eq_sum_of_support_subset (fun P ↦ (DL.deg P : ℤ) * max (-DL.ord P (1 - g)) 0)
      (hsub (fun n ↦ max (-n) 0) (by simp))]
  calc ∑ P ∈ S, (if DK.v (C.π P) (1 - x) < 1 then (DL.deg P : ℤ) else 0)
      ≤ ∑ P ∈ S, (DL.deg P : ℤ) * max (DL.ord P (1 - g)) 0 := Finset.sum_le_sum fun P _ ↦ h1 P
    _ = ∑ P ∈ S, (DL.deg P : ℤ) * max (-DL.ord P (1 - g)) 0 := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hprod]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [← mul_sub]
      congr 1
      omega

/-- The number of points of a field of characteristic `0` is infinite: so is a subfield. -/
lemma subfield_infinite [CharZero K] : (k : Set K).Infinite :=
  Set.infinite_of_injective_forall_mem Nat.cast_injective fun n ↦ natCast_mem k n

/-- In `ℤᵐ⁰`, `exp (-1) ≤ a < 1` forces `a = exp (-1)`. -/
lemma eq_exp_neg_one_of_le_of_lt {a : ℤᵐ⁰} (h₁ : exp (-1) ≤ a) (h₂ : a < 1) : a = exp (-1) := by
  have ha : a ≠ 0 := fun h ↦ by rw [h] at h₁; exact (exp_ne_zero (nonpos_iff_eq_zero.1 h₁))
  rw [← exp_log ha] at h₁ h₂ ⊢
  rw [exp_le_exp] at h₁
  rw [← exp_zero, exp_lt_exp] at h₂
  rw [exp_injective.eq_iff]
  omega

/-- **R5 Proposition 4.2**, items E12, E13 (Kronecker programme, integral theorem; issue #35):
if `K` satisfies (C5) (Lemma R) and has characteristic `0` (so that (C3)
applies to infinitely many constants), all ramification signs `r_P` are equal.

Proof: let `r_{Pp} = 1`, `r_{Pm} = -1`. Lemma R gives `f` with only pole `π Pm`, simple zeros and
a zero at `π Pp`; by (C3) there is `e ∈ kˣ` with `f - e` having only simple zeros; put
`F = f / e`. Then `finsum_zero_le_finsum_pole` for `F` and for `1 - F` gives a contradiction (see
the module docstring). -/
theorem r_eq_r [CharZero K] (hC5 : DK.C5) (P P' : Y) : C.r P = C.r P' := by
  suffices key : ∀ Pp Pm : Y, C.r Pp = 1 → C.r Pm = -1 → False by
    rcases C.r_eq P with h | h <;> rcases C.r_eq P' with h' | h'
    · rw [h, h']
    · exact (key P P' h h').elim
    · exact (key P' P h' h).elim
    · rw [h, h']
  intro Pp Pm hPp hPm
  have hne : C.π Pm ≠ C.π Pp := by
    intro h
    have := C.bijective.1 h
    rw [this, hPp] at hPm
    norm_num at hPm
  obtain ⟨f, hf0, hfle, hfpole, hfzero⟩ := hC5 _ _ hne
  have hfk : f ∉ k := notMem_of_v_ne_one hf0 (by rw [hfzero]; simp)
  -- choose `e`
  have hbad := DK.finite_ramification hfk
  obtain ⟨e, ⟨hek, he0⟩, hebad⟩ : ∃ e ∈ (k : Set K) \ {0},
      e ∉ {e : K | e ∈ k ∧ ∃ Q, DK.v Q (f - e) < exp (-1)} :=
    ((subfield_infinite.sdiff (Set.finite_singleton 0)).sdiff hbad).nonempty
  simp only [Set.mem_singleton_iff] at he0
  simp only [Set.mem_ofPred_eq, not_and, not_exists, not_lt] at hebad
  have hebad' := hebad hek
  set F := f / e with hF
  have hev (Q : X) : DK.v Q e = 1 := DK.v_eq_one_of_mem Q hek he0
  have hF0 : F ≠ 0 := div_ne_zero hf0 he0
  have hF1 : 1 - F ≠ 0 := by
    intro h
    apply hfk
    have : f = e := by
      rw [hF, sub_eq_zero, eq_div_iff he0, one_mul] at h
      exact h.symm
    rw [this]
    exact hek
  have hvF (Q : X) : DK.v Q F = DK.v Q f := by rw [hF, map_div₀, hev, div_one]
  have hv1F (Q : X) : DK.v Q (1 - F) = DK.v Q (f - e) := by
    rw [show 1 - F = -((f - e) / e) by rw [hF]; field_simp; ring, Valuation.map_neg, map_div₀,
      hev, div_one]
  -- properties of `F` and `1 - F` at the points `π P`
  have hFle (P : Y) (hP : P ≠ Pm) : DK.v (C.π P) F ≤ 1 := by
    rw [hvF]
    rcases hfle (C.π P) (fun h ↦ hP (C.bijective.1 h)) with h | h
    · exact h.le
    · rw [h]; exact le_of_lt (by simp)
  have hFsimple (P : Y) (hP : P ≠ Pm) (h : DK.v (C.π P) F < 1) :
      DK.v (C.π P) F = exp (-1) := by
    rw [hvF] at h ⊢
    rcases hfle (C.π P) (fun h ↦ hP (C.bijective.1 h)) with h' | h'
    · rw [h'] at h; exact absurd h (lt_irrefl 1)
    · exact h'
  have h1Fle (P : Y) (hP : P ≠ Pm) : DK.v (C.π P) (1 - F) ≤ 1 :=
    (Valuation.map_sub _ _ _).trans (max_le (by rw [map_one]) (hFle P hP))
  have h1Fsimple (P : Y) (h : DK.v (C.π P) (1 - F) < 1) :
      DK.v (C.π P) (1 - F) = exp (-1) := by
    rw [hv1F] at h ⊢
    exact eq_exp_neg_one_of_le_of_lt (hebad' _) h
  have hFpole : 1 < DK.v (C.π Pm) F := by rw [hvF]; exact hfpole
  have h1Fpole : 1 < DK.v (C.π Pm) (1 - F) := by
    rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one])]
    exact hFpole
  -- the units
  set u : Kˣ := Units.mk0 F hF0
  set u' : Kˣ := Units.mk0 (1 - F) hF1
  have hu1 : (ψ u : L) ≠ 1 := by
    intro h
    have := C.ord_map Pp u
    rw [h, ord_one, hPp, one_mul, Units.val_mk0,
      (ord_eq_one_iff hF0).2 (by rw [hvF]; exact hfzero)] at this
    exact zero_ne_one this
  have hu'1 : (ψ u' : L) ≠ 1 := by
    intro h
    have := C.ord_map Pm u'
    rw [h, ord_one, Units.val_mk0] at this
    have hneg := (ord_neg_iff hF1).2 h1Fpole
    rw [hPm] at this
    linarith
  -- the indicator functions
  set s : Y → ℤ := fun P ↦ if C.r P = 1 then 0 else 1
  set a : Y → ℤ := fun P ↦ if DK.v (C.π P) (1 - F) < 1 then (DL.deg P : ℤ) else 0
  set b : Y → ℤ := fun P ↦ if DK.v (C.π P) F < 1 then (DL.deg P : ℤ) else 0
  -- the pole terms
  have hpole (y : K) (hy0 : y ≠ 0) (hyle : ∀ P, P ≠ Pm → DK.v (C.π P) y ≤ 1)
      (hysimple : ∀ P, P ≠ Pm → DK.v (C.π P) y < 1 → DK.v (C.π P) y = exp (-1))
      (hypole : 1 < DK.v (C.π Pm) y) (P : Y) :
      (DL.deg P : ℤ) * max (-DL.ord P (ψ (Units.mk0 y hy0) : L)) 0 =
        s P * (if DK.v (C.π P) y < 1 then (DL.deg P : ℤ) else 0) := by
    rw [C.ord_map, Units.val_mk0]
    simp only [s]
    by_cases hPeq : P = Pm
    · subst hPeq
      rw [hPm, ite_eq_right (by norm_num), ite_eq_right (not_lt.2 hypole.le)]
      have := (ord_neg_iff hy0).2 hypole
      rw [max_eq_right (by linarith)]
      ring
    · have hord0 : 0 ≤ DK.ord (C.π P) y := by
        rcases (hyle P hPeq).lt_or_eq with h | h
        · exact ((ord_pos_iff hy0).2 h).le
        · exact ((ord_eq_zero_iff hy0).2 h).ge
      rcases C.r_eq P with hr | hr
      · rw [hr, ite_eq_left rfl, zero_mul, max_eq_right (by linarith)]
        ring
      · rw [hr, ite_eq_right (by norm_num), one_mul, neg_one_mul, neg_neg]
        split_ifs with h
        · rw [(ord_eq_one_iff hy0).2 (hysimple P hPeq h)]
          simp
        · rw [(ord_eq_zero_iff hy0).2 (le_antisymm (hyle P hPeq) (not_lt.1 h))]
          simp
  have hineq₁ : ∑ᶠ P, a P ≤ ∑ᶠ P, s P * b P := by
    have h := C.finsum_zero_le_finsum_pole hu1
    simp only [u, Units.val_mk0] at h
    rwa [finsum_congr (hpole F hF0 hFle hFsimple hFpole)] at h
  have hineq₂ : ∑ᶠ P, b P ≤ ∑ᶠ P, s P * a P := by
    have h := C.finsum_zero_le_finsum_pole hu'1
    simp only [u', Units.val_mk0, sub_sub_cancel] at h
    rwa [finsum_congr (hpole (1 - F) hF1 h1Fle (fun P _ ↦ h1Fsimple P) h1Fpole)] at h
  -- reduce to finite sums
  have hfinF := DK.finite_mulSupport hF0
  have hfin1F := DK.finite_mulSupport hF1
  have hfinS : ((C.π ⁻¹' (mulSupport fun Q ↦ DK.v Q F)) ∪
      (C.π ⁻¹' (mulSupport fun Q ↦ DK.v Q (1 - F)))).Finite :=
    (hfinF.preimage C.bijective.1.injOn).union (hfin1F.preimage C.bijective.1.injOn)
  set S := hfinS.toFinset
  have hmemS (P : Y) (hP : P ∉ S) : DK.v (C.π P) F = 1 ∧ DK.v (C.π P) (1 - F) = 1 := by
    rw [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_preimage, Set.mem_preimage,
      mem_mulSupport, mem_mulSupport, not_or, not_not, not_not] at hP
    exact hP
  have ha0 (P : Y) (hP : P ∉ S) : a P = 0 := by simp [a, (hmemS P hP).2]
  have hb0 (P : Y) (hP : P ∉ S) : b P = 0 := by simp [b, (hmemS P hP).1]
  have hsub (f : Y → ℤ) (hf : ∀ P, P ∉ S → f P = 0) : support f ⊆ S := fun P hP ↦ by
    by_contra h
    exact hP (hf P h)
  rw [finsum_eq_sum_of_support_subset _ (hsub a ha0),
    finsum_eq_sum_of_support_subset _ (hsub _ fun P hP ↦ by simp [hb0 P hP])] at hineq₁
  rw [finsum_eq_sum_of_support_subset _ (hsub b hb0),
    finsum_eq_sum_of_support_subset _ (hsub _ fun P hP ↦ by simp [ha0 P hP])] at hineq₂
  have hsum : ∑ P ∈ S, (1 - s P) * (a P + b P) ≤ 0 := by
    have : ∑ P ∈ S, (1 - s P) * (a P + b P) =
        (∑ P ∈ S, a P - ∑ P ∈ S, s P * b P) + (∑ P ∈ S, b P - ∑ P ∈ S, s P * a P) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun P _ ↦ by ring
    rw [this]
    linarith
  have hnonneg (P : Y) : 0 ≤ (1 - s P) * (a P + b P) := by
    have hs : 1 - s P = 0 ∨ 1 - s P = 1 := by simp only [s]; split_ifs <;> simp
    have ha : 0 ≤ a P := by simp only [a]; split_ifs <;> positivity
    have hb : 0 ≤ b P := by simp only [b]; split_ifs <;> positivity
    rcases hs with h | h <;> rw [h] <;> linarith
  have hPpS : Pp ∈ S := by
    by_contra h
    have := (hmemS Pp h).1
    rw [hvF, hfzero] at this
    exact absurd this (by simp)
  have hpos : 0 < (1 - s Pp) * (a Pp + b Pp) := by
    have hb : b Pp = DL.deg Pp := by
      simp only [b]
      rw [ite_eq_left (by rw [hvF, hfzero]; simp)]
    have ha : 0 ≤ a Pp := by simp only [a]; split_ifs <;> positivity
    simp only [s, hPp, ↓reduceIte, sub_zero, one_mul]
    have := DL.deg_pos Pp
    rw [hb]
    omega
  have := Finset.single_le_sum (fun P _ ↦ hnonneg P) hPpS
  linarith

end LocalCorrespondence

end Kronecker

end MilnorAlgDep
