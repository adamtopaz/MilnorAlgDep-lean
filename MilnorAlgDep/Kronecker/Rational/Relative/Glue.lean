module

public import MilnorAlgDep.Kronecker.Rational.Relative.Residue
public import MilnorAlgDep.Kronecker.Rational.CurveGlue

/-!
# Gluing the pencil lifts

Additivity and multiplicativity in Parts B10–B11 of `notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalRelative

variable {k l : Type*} [Field k] [Field l]
variable {K L : Type*} [Field K] [Field L]

namespace Glue

-- TODO(move): the relative analogue of `ratCls_units` belongs next to `cl`.
/-- The relative class of an actual unit agrees with the class of its field value. -/
theorem cl_unit (H : Subgroup Lˣ) (x : Lˣ) : cl H (x : L) = VOf.cls H (.ofMul x) := by
  rw [cl, dite_eq_right x.ne_zero, Units.mk0_val]

-- TODO(move): the relative analogue of `ratCls_mul` belongs next to `cl`.
private theorem cl_mul (H : Subgroup Lˣ) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    cl H (x * y) = cl H x + cl H y := by
  let a := Units.mk0 x hx
  let b := Units.mk0 y hy
  change cl H ((a * b : Lˣ) : L) = cl H (a : L) + cl H (b : L)
  rw [cl_unit, cl_unit, cl_unit, VOf.cls_mul]

-- TODO(move): generalizes the constant-factor lemma in Rational/CurveGlue.lean.
/-- Two nonzero elements with the same rational class modulo a subgroup of constants
differ by a nonzero constant factor. -/
theorem exists_const_smul_of_cl_eq [Algebra l L] (el : IsIntegrallyClosedIn l L)
    (J : Subgroup lˣ) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : cl (inField L J) x = cl (inField L J) y) :
    ∃ c : l, c ≠ 0 ∧ x = c • y := by
  let a := Units.mk0 x hx
  let b := Units.mk0 y hy
  have hcl : VOf.cls (inField L J) (.ofMul (a / b)) = 0 := by
    rw [VOf.cls_div, sub_eq_zero, ← cl_unit, ← cl_unit]
    exact h
  obtain ⟨n, hn, hab⟩ := (VOf.cls_eq_zero_iff_mem_sat _).mp hcl
  have hconst : (a / b) ^ n ∈ constUnits l L := by
    obtain ⟨d, _, hd⟩ := hab
    exact ⟨d, hd⟩
  let := el
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
    (V.isAlgebraic_of_pow_mem hn hconst).isIntegral
  rw [Units.val_div_eq_div_val] at hc
  change algebraMap l L c = x / y at hc
  refine ⟨c, fun h0 ↦ hx ?_, ?_⟩
  · exact (div_eq_zero_iff.mp (by simpa [h0] using hc.symm)).resolve_right hy
  · rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hy]

open RationalCurve (linearIndependent_transcendental_pair)

section

variable [Algebra l L]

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

private theorem add_of_outside_span {T : K → L}
    (shift : ∀ a, T (a + 1) = T a + 1)
    (addCoeff : ∀ a b, ∃ u v : l, T (a + b) = u • T a + v • T b)
    {a b : K} (ha : Transcendental l (T a))
    (hb : T b ∉ Submodule.span l ({T a, 1} : Set L)) : T (a + b) = T a + T b := by
  obtain ⟨u, v, huv⟩ := addCoeff a b
  obtain ⟨u', v', huv'⟩ := addCoeff (a + 1) b
  obtain ⟨u'', v'', huv''⟩ := addCoeff a (b + 1)
  have hleft : u • T a + v • T b + algebraMap l L 1 =
      u' • T a + v' • T b + algebraMap l L u' := by
    rw [map_one, ← huv, ← shift, add_right_comm, huv', shift, smul_add,
      Algebra.smul_def u' (1 : L), mul_one, add_right_comm]
  have hright : u • T a + v • T b + algebraMap l L 1 =
      u'' • T a + v'' • T b + algebraMap l L v'' := by
    rw [map_one, ← huv, ← shift, add_assoc, huv'', shift, smul_add,
      Algebra.smul_def v'' (1 : L), mul_one, ← add_assoc]
  obtain ⟨hu, _, hu'⟩ := affine_coefficients ha hb hleft
  obtain ⟨_, hv, hv''⟩ := affine_coefficients ha hb hright
  rw [huv, hu, hv, ← hu', ← hv'', one_smul, one_smul]

end

end Glue

open Glue
open RationalCurve (linearIndependent_transcendental_pair)

/-- The class formulas and compatibility with translation by constants imply that
the pencil lifts assemble to a field embedding.
See Parts B10–B11 of `notes/relative-general.md`. Proof package G. -/
theorem glueEmbedding [Algebra k K] [Algebra l L] (I : Subgroup kˣ) (J : Subgroup lˣ)
    (el : IsIntegrallyClosedIn l L) (w : K) (hw : Transcendental k w)
    (ψ : VOf (inField K I) ≃ₗ[ℚ] VOf (inField L J)) (s : ℚˣ) (σ : k →+* l) (T : K → L)
    (hc : ∀ c : k, T (algebraMap k K c) = algebraMap l L (σ c))
    (hu : ∀ x : Kˣ, T (x : K) ≠ 0 ∧ ψ (cl (inField K I) (x : K)) =
      (s : ℚ) • cl (inField L J) (T x))
    (htr : ∀ x : K, Transcendental k x → Transcendental l (T x))
    (hk : IsIntegrallyClosedIn k K)
    (ht : ∀ (x : K) (c : k), T (x + algebraMap k K c) = T x + algebraMap l L (σ c)) :
    ∃ τ : K →+* L, ∀ x, τ x = T x := by
  have hn (x : K) (hx : x ≠ 0) : T x ≠ 0 := (hu (Units.mk0 x hx)).1
  have hr (x : K) (hx : x ≠ 0) :
      ψ (cl (inField K I) x) = (s : ℚ) • cl (inField L J) (T x) :=
    (hu (Units.mk0 x hx)).2
  have hTrans (x : K) (hx : x ∉ (algebraMap k K).fieldRange) :
      Transcendental l (T x) := htr x fun ha ↦ by
    let := hk
    exact hx (IsIntegrallyClosedIn.algebraMap_eq_of_integral ha.isIntegral)
  have hZero : T 0 = 0 := by simpa using hc 0
  have hOne : T 1 = 1 := by simpa using hc 1
  have hShift (a : K) : T (a + 1) = T a + 1 := by simpa using ht a 1
  have hMul (a b : K) : ∃ c : l, c ≠ 0 ∧ T (a * b) = c • (T a * T b) := by
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨1, one_ne_zero, by simp [hZero]⟩
    rcases eq_or_ne b 0 with rfl | hb
    · exact ⟨1, one_ne_zero, by simp [hZero]⟩
    apply exists_const_smul_of_cl_eq el J (hn _ (mul_ne_zero ha hb))
      (mul_ne_zero (hn _ ha) (hn _ hb))
    apply smul_right_injective _ (Units.ne_zero s)
    change (s : ℚ) • cl (inField L J) (T (a * b)) = (s : ℚ) • cl (inField L J) (T a * T b)
    rw [← hr _ (mul_ne_zero ha hb), cl_mul _ (hn _ ha) (hn _ hb), smul_add,
      ← hr _ ha, ← hr _ hb, ← map_add, ← cl_mul _ ha hb]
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
  have hAddIndependent := fun a b ↦ add_of_outside_span hShift hAddCoeff (a := a) (b := b)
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
    obtain ⟨z, hz⟩ := exists_lift_outside_span hOne hMul (htr w hw) S (by simp [S])
    have hspan {y : L} (hy : y ∈ W) : Submodule.span l ({y, 1} : Set L) ≤ W := by
      apply Submodule.span_le.mpr
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hy
      · exact h1W
    have hbz := hAddIndependent b z (hTrans b hb) (fun h ↦ hz (hspan hbW h))
    have habz := hAddIndependent a (b + z) (hTrans a ha) (fun h ↦ by
      have hm := hspan haW h
      rw [hbz] at hm
      exact hz (by simpa using W.sub_mem hm hbW))
    have haddz : T (a + b + z) = T (a + b) + T z := by
      by_cases hab : a + b ∈ (algebraMap k K).fieldRange
      · obtain ⟨c, hc'⟩ := hab
        rw [← hc', add_comm, ht, hc, add_comm]
      · exact hAddIndependent (a + b) z (hTrans _ hab) (fun h ↦ hz (hspan habW h))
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
      · rw [mul_comm a b, hMulTrans b a (hTrans a ha), mul_comm]
    · exact hMulTrans a b (hTrans b hb)
  let f : K →+* L := ⟨⟨⟨T, hOne⟩, hMulExact⟩, hZero, hAdd⟩
  exact ⟨f, fun _ ↦ rfl⟩

end MilnorAlgDep.Kronecker.RationalRelative
