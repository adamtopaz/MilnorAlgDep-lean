module

public import Mathlib.Algebra.Polynomial.Basis
public import MilnorAlgDep.Kronecker.Rational.PhaseDefs
public import MilnorAlgDep.Kronecker.Kaplansky

/-!
# Gluing the lifts into a field isomorphism

Lemma 10 of `notes/rational-curves.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- With full constants, elements in the same rational class differ by a constant
factor. -/
theorem exists_const_smul_of_ratCls_eq (el : IsIntegrallyClosedIn l L)
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (h : ratCls x = ratCls y) :
    ∃ c : l, c ≠ 0 ∧ x = c • y := by
  obtain ⟨ζ, ⟨n, hn, hζ⟩, hxy⟩ := (ratCls_eq_ratCls_iff hx hy).1 h
  let := el
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow
    (R := l) (Nat.pos_of_ne_zero hn) (hζ ▸ isIntegral_one)
  refine ⟨c, fun hc0 ↦ hx ?_, by rw [Algebra.smul_def, hc, hxy]⟩
  rw [hxy, ← hc, hc0, map_zero, zero_mul]

/-- Transcendence makes the coefficients at a function and at one independent. -/
theorem linearIndependent_transcendental_pair {x : L} (hx : Transcendental l x) :
    LinearIndependent l ![x, (1 : L)] := by
  refine linearIndependent_fin2.mpr ⟨one_ne_zero, fun a ha ↦ hx ?_⟩
  have he : algebraMap l L a = x := by simpa [Algebra.smul_def] using ha
  exact he ▸ isAlgebraic_algebraMap a

/-- An independent triple determines the three coefficients of an affine combination. -/
private theorem affine_coefficients {A B : L} (hA : Transcendental l A)
    (hB : B ∉ Submodule.span l ({A, 1} : Set L))
    {u v w u' v' w' : l}
    (h : u • A + v • B + algebraMap l L w = u' • A + v' • B + algebraMap l L w') :
    u = u' ∧ v = v' ∧ w = w' := by
  have hpair := linearIndependent_transcendental_pair hA
  have hind : LinearIndependent l ![B, A, (1 : L)] := by
    refine hpair.finCons ?_
    rwa [Matrix.range_cons_cons_empty]
  have hcoeff := Fintype.linearIndependent_iffₛ.mp hind (![v, u, w]) (![v', u', w']) (by
    simpa [Fin.sum_univ_three, Algebra.smul_def, add_comm, add_left_comm] using h)
  exact ⟨hcoeff 1, hcoeff 0, hcoeff 2⟩

/-- Powers of a transcendental lift force an image outside any finitely generated span. -/
private theorem exists_lift_outside_span {T : K → L} (hOne : T 1 = 1)
    (hMul : ∀ a b, ∃ c : l, c ≠ 0 ∧ T (a * b) = c • (T a * T b))
    {x : K} (hx : Transcendental l (T x)) (S : Set L) (hS : S.Finite) :
    ∃ z, T z ∉ Submodule.span l S := by
  by_contra! h
  have hp (j : ℕ) : T x ^ j ∈ Submodule.span l S := by
    have hlift (n : ℕ) : ∃ c : l, c ≠ 0 ∧ T (x ^ n) = c • T x ^ n := by
      induction n with
      | zero => exact ⟨1, one_ne_zero, by simp [hOne]⟩
      | succ n ih =>
        obtain ⟨c, hc, he⟩ := ih
        obtain ⟨d, hd, hmul⟩ := hMul (x ^ n) x
        refine ⟨d * c, mul_ne_zero hd hc, ?_⟩
        rw [pow_succ x, hmul, he, smul_mul_assoc, smul_smul, pow_succ]
    obtain ⟨c, hc, he⟩ := hlift j
    have hm := (Submodule.span l S).smul_mem c⁻¹ (h (x ^ j))
    rwa [he, smul_smul, inv_mul_cancel₀ hc, one_smul] at hm
  have hpow : LinearIndependent l (fun j : ℕ ↦ T x ^ j) := by
    have hinj := transcendental_iff_injective.mp hx
    simpa [Function.comp_def, Polynomial.coe_basisMonomials, Polynomial.aeval_monomial] using
      (Polynomial.basisMonomials l).linearIndependent.map'
        (Polynomial.aeval (T x)).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  have := hS.to_subtype
  have := hpow.finite_of_le_span_finite _ S (Set.range_subset_iff.mpr hp)
  exact not_finite ℕ

/-- Surjectivity on rational classes puts a positive power of each unit in the field range.
Kaplansky’s theorem then gives surjectivity of the field map. -/
private theorem surjective_of_lift [CharZero L] {s : ℚ} (hs : s ≠ 0)
    (ψ : VQ K ≃ₗ[ℚ] VQ L) (T : K →+* L)
    (hr : ∀ x, ψ (ratCls x) = s • ratCls (T x)) : Function.Surjective T := by
  apply RingHom.fieldRange_eq_top_iff.mp
  apply subfield_eq_top_of_forall_pow_mem
  intro y hy
  obtain ⟨n, a, hn, ha⟩ := VOf.exists_nsmul_eq_cls (ψ.symm (s • ratCls y))
  have hclass : ratCls (T (a : K)) = n • ratCls y := by
    have he := congrArg ψ ha
    rw [map_nsmul, LinearEquiv.apply_symm_apply, ← ratCls_units, hr, smul_comm n s] at he
    exact smul_right_injective _ hs he.symm
  obtain ⟨ζ, ⟨m, hm, hζ⟩, he⟩ :=
    (ratCls_eq_ratCls_iff (map_ne_zero T |>.mpr a.ne_zero) (pow_ne_zero n hy)).mp
      (hclass.trans (ratCls_pow y n).symm)
  refine ⟨n * m, mul_ne_zero hn.ne' hm, RingHom.mem_fieldRange.mpr ⟨(a : K) ^ m, ?_⟩⟩
  rw [map_pow, he, mul_pow, hζ, one_mul, pow_mul]

/-- Lemma 10 of `notes/rational-curves.md` (WP5). A lift respecting constant
translation and the rational class identities is a field isomorphism. -/
theorem glue [CharZero l]
    (el : IsIntegrallyClosedIn l L) (σ : k ≃+* l) (s : ℚ) (hs : s ≠ 0)
    (ψ : VQ K ≃ₗ[ℚ] VQ L) (T : K → L)
    (hc : ∀ c, T (algebraMap k K c) = algebraMap l L (σ c))
    (ht : ∀ x c, T (x + algebraMap k K c) = T x + algebraMap l L (σ c))
    (hn : ∀ x, x ≠ 0 → T x ≠ 0)
    (hr : ∀ x, ψ (ratCls x) = s • ratCls (T x))
    (htr : ∀ x, x ∉ (algebraMap k K).fieldRange → Transcendental l (T x)) :
    ∃ τ : K ≃+* L, ∀ x, τ x = T x := by
  have hZero : T 0 = 0 := by simpa using hc 0
  have hOne : T 1 = 1 := by simpa using hc 1
  have hShift (a : K) : T (a + 1) = T a + 1 := by simpa using ht a 1
  have hMul (a b : K) : ∃ c : l, c ≠ 0 ∧ T (a * b) = c • (T a * T b) := by
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨1, one_ne_zero, by simp [hZero]⟩
    rcases eq_or_ne b 0 with rfl | hb
    · exact ⟨1, one_ne_zero, by simp [hZero]⟩
    apply exists_const_smul_of_ratCls_eq el (hn _ (mul_ne_zero ha hb))
      (mul_ne_zero (hn _ ha) (hn _ hb))
    apply smul_right_injective _ hs
    change s • ratCls (T (a * b)) = s • ratCls (T a * T b)
    rw [← hr, ratCls_mul (hn _ ha) (hn _ hb), smul_add, ← hr, ← hr, ← map_add,
      ← ratCls_mul ha hb]
  have hAddCoeff (a b : K) : ∃ u v : l, T (a + b) = u • T a + v • T b := by
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨1, 1, by simp [hZero]⟩
    obtain ⟨u, _, hu⟩ := hMul a (b / a + 1)
    obtain ⟨v, hv0, hv⟩ := hMul a (b / a)
    rw [mul_add, mul_one, mul_div_cancel₀ _ ha, add_comm b a, hShift, mul_add,
      mul_one, smul_add, add_comm (u • (T a * T (b / a))) (u • T a)] at hu
    rw [mul_div_cancel₀ _ ha] at hv
    refine ⟨u, u / v, ?_⟩
    rw [hu, hv, smul_smul, div_mul_cancel₀ _ hv0]
  have hAddIndependent (a b : K) (ha : Transcendental l (T a))
      (hb : T b ∉ Submodule.span l ({T a, 1} : Set L)) : T (a + b) = T a + T b := by
    obtain ⟨u, v, huv⟩ := hAddCoeff a b
    obtain ⟨u', v', huv'⟩ := hAddCoeff (a + 1) b
    obtain ⟨u'', v'', huv''⟩ := hAddCoeff a (b + 1)
    have hleft : u • T a + v • T b + algebraMap l L 1 =
        u' • T a + v' • T b + algebraMap l L u' := by
      rw [map_one, ← huv, ← hShift, add_right_comm, huv', hShift, smul_add,
        Algebra.smul_def u' (1 : L), mul_one, add_right_comm]
    have hright : u • T a + v • T b + algebraMap l L 1 =
        u'' • T a + v'' • T b + algebraMap l L v'' := by
      rw [map_one, ← huv, ← hShift, add_assoc, huv'', hShift, smul_add,
        Algebra.smul_def v'' (1 : L), mul_one, ← add_assoc]
    obtain ⟨hu, _, hu'⟩ := affine_coefficients ha hb hleft
    obtain ⟨_, hv, hv''⟩ := affine_coefficients ha hb hright
    rw [huv, hu, hv, ← hu', ← hv'', one_smul, one_smul]
  have hAdd (a b : K) : T (a + b) = T a + T b := by
    by_cases ha : a ∈ (algebraMap k K).fieldRange
    · obtain ⟨c, rfl⟩ := ha
      rw [add_comm, ht, hc, add_comm]
    by_cases hb : b ∈ (algebraMap k K).fieldRange
    · obtain ⟨c, rfl⟩ := hb
      rw [ht, hc]
    let S : Set L := {T a, T b, T (a + b), 1}
    let W := Submodule.span l S
    have hmem {y : L} (hy : y ∈ S) : y ∈ W := Submodule.subset_span hy
    have haW : T a ∈ W := hmem (by simp [S])
    have hbW : T b ∈ W := hmem (by simp [S])
    have habW : T (a + b) ∈ W := hmem (by simp [S])
    have h1W : 1 ∈ W := hmem (by simp [S])
    obtain ⟨z, hz⟩ := exists_lift_outside_span hOne hMul (htr a ha) S (by simp [S])
    have hspan {y : L} (hy : y ∈ W) : Submodule.span l ({y, 1} : Set L) ≤ W := by
      apply Submodule.span_le.mpr
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hy
      · exact h1W
    have hbz := hAddIndependent b z (htr b hb) (fun h ↦ hz (hspan hbW h))
    have habz := hAddIndependent a (b + z) (htr a ha) (fun h ↦ by
      have hm := hspan haW h
      rw [hbz] at hm
      exact hz (by simpa using W.sub_mem hm hbW))
    have haddz : T (a + b + z) = T (a + b) + T z := by
      by_cases hab : a + b ∈ (algebraMap k K).fieldRange
      · obtain ⟨c, hc'⟩ := hab
        rw [← hc', add_comm, ht, hc, add_comm]
      · exact hAddIndependent (a + b) z (htr _ hab) (fun h ↦ hz (hspan habW h))
    apply add_right_cancel (b := T z)
    rw [← haddz, add_assoc a b z, habz, hbz, add_assoc]
  have hMulTrans (a b : K) (hb : Transcendental l (T b)) : T (a * b) = T a * T b := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp [hZero]
    obtain ⟨u, _, hu⟩ := hMul a b
    obtain ⟨v, _, hv⟩ := hMul a (b + 1)
    rw [mul_add, mul_one, hAdd, hShift, Algebra.smul_def, hu, Algebra.smul_def] at hv
    have he : algebraMap l L u * T b + 1 = algebraMap l L v * T b + algebraMap l L v := by
      apply mul_left_cancel₀ (hn _ ha)
      linear_combination hv
    have hcoeff := Fintype.linearIndependent_iffₛ.mp (linearIndependent_transcendental_pair hb)
      (![u, 1]) (![v, v]) (by simpa [Fin.sum_univ_two, Algebra.smul_def] using he)
    have huv : u = v := hcoeff 0
    have h1v : 1 = v := hcoeff 1
    rw [hu, huv, ← h1v, one_smul]
  have hMulExact (a b : K) : T (a * b) = T a * T b := by
    by_cases hb : b ∈ (algebraMap k K).fieldRange
    · by_cases ha : a ∈ (algebraMap k K).fieldRange
      · obtain ⟨c, rfl⟩ := ha
        obtain ⟨d, rfl⟩ := hb
        rw [← map_mul, hc, hc, hc, map_mul, map_mul]
      · rw [mul_comm a b, hMulTrans b a (htr a ha), mul_comm]
    · exact hMulTrans a b (htr b hb)
  let f : K →+* L := ⟨⟨⟨T, hOne⟩, hMulExact⟩, hZero, hAdd⟩
  have := charZero_of_injective_algebraMap (algebraMap l L).injective
  exact ⟨RingEquiv.ofBijective f ⟨f.injective, surjective_of_lift hs ψ f hr⟩, fun _ ↦ rfl⟩

end MilnorAlgDep.Kronecker.RationalCurve
