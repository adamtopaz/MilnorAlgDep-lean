module

public import MilnorAlgDep.Kronecker.Rational.General.Geometry
public import MilnorAlgDep.Kronecker.Rational.General.Residue
public import MilnorAlgDep.Kronecker.Rational.Theorem
public import MilnorAlgDep.Kronecker.Rational.Constants
public import Mathlib.FieldTheory.PrimeField
public import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Correspondence of horizontal points

The prime-field bootstrap and pullback of points in Blueprint Proposition 12.3.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

variable {ψ : VQ K ≃ₗ[ℚ] VQ L}

/-- Blueprint Proposition 12.3. The rational value kernel determines the valuation
ring. -/
theorem eq_of_vq_kernel {P Q : Point k K}
    (h : LinearMap.ker (vq P) = LinearMap.ker (vq Q)) : P = Q := by
  apply Subtype.ext
  apply ValuationSubring.unitGroup_injective
  ext x
  rw [ValuationSubring.mem_unitGroup_iff, ValuationSubring.mem_unitGroup_iff,
    ← vq_eq_zero P, ← vq_eq_zero Q, ← LinearMap.mem_ker, h, LinearMap.mem_ker]

/-- A nonzero element of infinite order has nonzero rational class. -/
private theorem correspondence_cls_ne_zero {x : K} (hx : x ≠ 0) (hnt : NotTorsion x) :
    ratCls x ≠ 0 := by
  intro h
  obtain ⟨n, hn, hn1⟩ := (ratCls_eq_zero_iff hx).mp h
  exact hnt n hn hn1

/-- A rational constant class is zero if its image modulo principal units is zero. -/
private theorem correspondence_const_eq_zero (P : Point l L) {w : VQ L}
    (hw : w ∈ LinearMap.range (push (algebraMap l L))) (h : uq P w = 0) : w = 0 := by
  obtain ⟨c, rfl⟩ := hw
  have hc : ((uq P).comp (push (algebraMap l L))) c =
      ((uq P).comp (push (algebraMap l L))) 0 := by
    simpa only [LinearMap.comp_apply, map_zero] using h
  rw [constants_in_quotient P hc, map_zero]

/-- Part of Blueprint Proposition 12.3. In characteristic zero, suppose the target has
transcendence degree one over its relatively algebraically closed base and the linear
equivalence satisfies the tame relation at every target point in every positive coordinate.
Then the equivalence takes rational-number classes into the target constant subspace. -/
theorem prime_constants [CharZero l] [CharZero K]
    (hL : Algebra.trdeg l L = 1) (el : IsIntegrallyClosedIn l L)
    (ht : ∀ (P : Point l L) (d : Coordinate P), Tame ψ.toLinearMap P d) (a : ℚ) :
    ψ (ratCls (a : K)) ∈ LinearMap.range (push (algebraMap l L)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap l L).injective
  let C := (LinearMap.range (push (algebraMap l L))).comap ψ.toLinearMap
  change ratCls (a : K) ∈ C
  have mul_mem_C {x y : K} (hx : ratCls x ∈ C) (hy : ratCls y ∈ C) : ratCls (x * y) ∈ C := by
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [zero_mul, ratCls_zero]
      exact C.zero_mem
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [mul_zero, ratCls_zero]
      exact C.zero_mem
    rw [ratCls_mul hx0 hy0]
    exact C.add_mem hx hy
  have div_mem_C {x y : K} (hx : ratCls x ∈ C) (hy : ratCls y ∈ C) : ratCls (x / y) ∈ C := by
    rw [div_eq_mul_inv]
    apply mul_mem_C hx
    rw [ratCls_inv]
    exact C.neg_mem hy
  have complement {x : K} (hx : ratCls x ∈ C) (hnt : NotTorsion x) : ratCls (1 - x) ∈ C := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa only [sub_zero, ratCls_one] using C.zero_mem
    have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hnt 1 one_ne_zero (by simp [← h]))
    refine (constants_iff el _).mpr fun P ↦ ?_
    obtain ⟨d⟩ := coordinate_nonempty hL P
    have hval : vq P (ψ (ratCls x)) = 0 := vq_eq_zero_of_mem_constants P hx
    have hunit : uq P (ψ (ratCls x)) ≠ 0 := by
      intro hu
      have hx' := correspondence_const_eq_zero P hx hu
      exact correspondence_cls_ne_zero hx0 hnt (ψ.map_eq_zero_iff.mp hx')
    have h := ht P d (Units.mk0 x hx0) (Units.mk0 (1 - x) hx1) (by simp)
    simp only [Units.val_mk0, LinearEquiv.coe_coe, hval, map_zero, zero_smul] at h
    exact d.line.map_eq_zero_iff.mp ((smul_eq_zero.mp h).resolve_right hunit)
  obtain ⟨n, z, hn, hz⟩ := VOf.exists_nsmul_eq_cls (ψ.symm (ratCls (2 : L)))
  have hzψ : ψ (ratCls (z : K)) = n • ratCls (2 : L) := by
    rw [ratCls_units, ← hz, map_nsmul, LinearEquiv.apply_symm_apply]
  have hzC : ratCls (z : K) ∈ C := by
    change ψ (ratCls (z : K)) ∈ LinearMap.range (push (algebraMap l L))
    refine ⟨n • ratCls (2 : l), ?_⟩
    rw [hzψ, map_nsmul, push_ratCls, map_ofNat]
  have hznt : NotTorsion (z : K) := by
    intro m hm hzm
    have hz0 := (ratCls_eq_zero_iff z.ne_zero).mpr ⟨m, hm, hzm⟩
    rw [hz0, map_zero, eq_comm, ← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero] at hzψ
    exact hzψ.elim (by exact_mod_cast hn.ne')
      (correspondence_cls_ne_zero two_ne_zero (notTorsion_two (F := L)))
  have two_mem_C : ratCls (2 : K) ∈ C := by
    have step (y : K) (hy0 : y ≠ 0) (hy : ratCls y ∈ C) (hyt : NotTorsion y)
        (hw : NotTorsion ((1 - y) / (1 + y))) : ratCls (2 : K) ∈ C := by
      have hy1 : 1 + y ≠ 0 := by
        intro h
        apply hyt.neg 1 one_ne_zero
        rw [pow_one]
        linear_combination -h
      have hplus : ratCls (1 + y) ∈ C := by
        simpa only [sub_neg_eq_add] using complement (by simpa only [ratCls_neg] using hy) hyt.neg
      have hquot := div_mem_C (complement hy hyt) hplus
      have heq : (2 : K) = (1 - (1 - y) / (1 + y)) * (1 + y) / y := by
        field_simp
        ring
      rw [heq]
      exact div_mem_C (mul_mem_C (complement hquot hw) hplus) hy
    by_contra h2
    have hz2 : ratCls ((z : K) ^ 2) ∈ C := by rw [sq]; exact mul_mem_C hzC hzC
    have h₁ : ¬ NotTorsion ((1 - (z : K)) / (1 + z)) := fun h ↦
      h2 (step z z.ne_zero hzC hznt h)
    have h₂ : ¬ NotTorsion ((1 - (z : K) ^ 2) / (1 + (z : K) ^ 2)) := fun h ↦
      h2 (step _ (pow_ne_zero 2 z.ne_zero) hz2 hznt.sq h)
    simp only [NotTorsion, not_forall, not_not] at h₁ h₂
    obtain ⟨m, hm, h₁⟩ := h₁
    obtain ⟨j, hj, h₂⟩ := h₂
    exact z.ne_zero (eq_zero_of_div_pow_eq_one hm hj h₁ h₂)
  have nat_mem_C (m : ℕ) : ratCls (m : K) ∈ C := by
    induction m with
    | zero => simpa only [Nat.cast_zero, ratCls_zero] using C.zero_mem
    | succ m ih =>
      rcases Nat.lt_or_ge m 2 with h | h
      · interval_cases m
        · simpa only [zero_add, Nat.cast_one, ratCls_one] using C.zero_mem
        · exact two_mem_C
      · have := complement (by simpa only [ratCls_neg] using ih) (notTorsion_neg_natCast h)
        simpa only [sub_neg_eq_add, Nat.cast_succ, add_comm] using this
  have int_mem_C (m : ℤ) : ratCls (m : K) ∈ C := by
    rcases Int.eq_nat_or_neg m with ⟨j, rfl | rfl⟩
    · simpa only [Int.cast_natCast] using nat_mem_C j
    · simpa only [Int.cast_neg, Int.cast_natCast, ratCls_neg] using nat_mem_C j
  rw [Rat.cast_def]
  exact div_mem_C (int_mem_C a.num) (nat_mem_C a.den)

/-- Part of Blueprint Proposition 12.3. Assume the source has transcendence degree one
over `ℚ` and its base is algebraic over `ℚ`. Given a target point with a positive coordinate
satisfying the tame relation and transport of rational-number classes to target constants,
there is a unique source point with matching value kernel and with principal-unit kernel
mapped into the target principal-unit kernel. -/
theorem point_under [CharZero K] (hK : Algebra.trdeg ℚ K = 1)
    (hk : ∀ a : k, IsAlgebraic ℚ (algebraMap k K a))
    (P : Point l L) (d : Coordinate P) (ht : Tame ψ.toLinearMap P d)
    (hc : ∀ a : ℚ, ψ (ratCls (a : K)) ∈ LinearMap.range (push (algebraMap l L))) :
    ∃! Q : Point k K,
      (∀ w, vq Q w = 0 ↔ vq P (ψ w) = 0) ∧
      (∀ w, uq Q w = 0 → uq P (ψ w) = 0) := by
  let m := d.line.toLinearMap ∘ₗ vq P ∘ₗ ψ.toLinearMap
  let u := uq P ∘ₗ ψ.toLinearMap
  have hm_zero (w : VQ K) : m w = 0 ↔ vq P (ψ w) = 0 :=
    d.line.map_eq_zero_iff
  let T : TamePair K (⊥ : Subfield K) (W P) := TamePair.ofAddMonoidHom
    (m.toAddMonoidHom.comp (VOf.cls ⊥)) (u.toAddMonoidHom.comp (VOf.cls ⊥))
    (by
      intro c hc'
      rw [Subfield.bot_eq_of_charZero] at hc'
      obtain ⟨a, ha⟩ := hc'
      change m (VOf.cls ⊥ (.ofMul c)) = 0
      rw [← ratCls_units, ← ha]
      exact (hm_zero _).mpr (vq_eq_zero_of_mem_constants P (hc a)))
    (by
      intro c hc' hu
      rw [Subfield.bot_eq_of_charZero] at hc'
      obtain ⟨a, ha⟩ := hc'
      change uq P (ψ (VOf.cls ⊥ (.ofMul c))) = 0 at hu
      rw [← ratCls_units, ← ha] at hu
      apply (cls_bot_eq_zero_iff c).mp
      rw [← ratCls_units, ← ha, ← ψ.map_eq_zero_iff]
      exact correspondence_const_eq_zero P (hc a) hu)
    (by
      intro c hc'
      change m (VOf.cls ⊥ (.ofMul (Units.mk0 (1 - c) hc'))) • u (VOf.cls ⊥ (.ofMul c)) =
        m (VOf.cls ⊥ (.ofMul c)) • u (VOf.cls ⊥ (.ofMul (Units.mk0 (1 - c) hc')))
      simpa only [m, u, LinearMap.comp_apply, LinearEquiv.coe_coe, ← ratCls_units, Units.val_mk0]
        using ht c (Units.mk0 (1 - c) hc') (by simp))
  have hm (x : Kˣ) : T.m x = m (ratCls (x : K)) := by
    simp [T, TamePair.ofAddMonoidHom, x.ne_zero, ratCls_units]
  have hu (x : Kˣ) : T.u x = u (ratCls (x : K)) := by
    simp [T, TamePair.ofAddMonoidHom, x.ne_zero, ratCls_units]
  have halg (x y : K) : ¬ AlgebraicIndependent (⊥ : Subfield K) ![x, y] := by
    intro hxy
    have hxyQ := hxy.restrictScalars (algebraMap ℚ (⊥ : Subfield K)).injective
    have h := hxyQ.lift_cardinalMk_le_trdeg
    simp [hK] at h
  have hrat (a : ℚ) : algebraMap ℚ K a ∈ T.valuationSubring :=
    T.mem_valuationSubring_of_mem (SubfieldClass.ratCast_mem _ a)
  have hproper : T.valuationSubring ≠ ⊤ := by
    obtain ⟨w, hw⟩ := (VOf.proj_surjective bot_le : Function.Surjective (vq P)) (d.line.symm 1)
    change vq P w = d.line.symm 1 at hw
    obtain ⟨n, x, hn, hx⟩ := VOf.exists_nsmul_eq_cls (ψ.symm w)
    have hx' : m (ratCls (x : K)) = n • (1 : ℚ) := by
      rw [ratCls_units, ← hx, map_nsmul]
      change n • d.line (vq P (ψ (ψ.symm w))) = _
      rw [ψ.apply_symm_apply, hw, d.line.apply_symm_apply]
    intro htop
    have hz := (T.valuationSubring_eq_top_iff.mp htop) _ x.ne_zero
    rw [hm x, hx', nsmul_eq_mul, mul_one] at hz
    exact hn.ne' (by exact_mod_cast hz)
  let Q : Point k K := ⟨T.valuationSubring, hproper, ⟨fun a ha ↦
    ValuationExt.valuation_eq_one_of_isAlgebraic hrat (hk a) ((map_ne_zero _).mpr ha)⟩⟩
  have hvalue (w : VQ K) : vq Q w = 0 ↔ vq P (ψ w) = 0 := by
    obtain ⟨n, x, hn, rfl⟩ := VOf.exists_eq_inv_smul_cls w
    have hnq : (n : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
    rw [map_smul, map_smul, map_smul, smul_eq_zero, smul_eq_zero,
      or_iff_right hnq, or_iff_right hnq, ← ratCls_units, vq_eq_zero Q x, ← hm_zero, ← hm x]
    exact T.valuation_eq_one_iff halg x.ne_zero
  have hprincipal (w : VQ K) (hw : uq Q w = 0) : uq P (ψ w) = 0 := by
    obtain ⟨n, x, hn, rfl⟩ := VOf.exists_eq_inv_smul_cls w
    have hnq : (n : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
    rw [map_smul, VOf.proj_cls, smul_eq_zero, or_iff_right hnq, VOf.cls_eq_zero_iff] at hw
    obtain ⟨j, hj, hx⟩ := hw
    have hv := T.u_one_add_of_valuation_lt_one halg (Q.val.mem_principalUnitGroup_iff _ |>.mp hx)
    rw [add_sub_cancel, hu (x ^ j), Units.val_pow_eq_pow_val, ratCls_pow,
      map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero] at hv
    rw [map_smul, map_smul, ← ratCls_units]
    exact smul_eq_zero.mpr (Or.inr (hv.resolve_left (by exact_mod_cast hj.ne')))
  refine ⟨Q, ⟨hvalue, hprincipal⟩, fun Q' hQ' ↦ eq_of_vq_kernel ?_⟩
  ext w
  simpa only [LinearMap.mem_ker] using (hQ'.1 w).trans (hvalue w).symm

/-- Two surjective linear maps with the same kernel identify their targets. -/
private theorem correspondence_quotient_equiv {E F G : Type*}
    [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F] [AddCommGroup G] [Module ℚ G]
    (f : E →ₗ[ℚ] F) (g : E →ₗ[ℚ] G) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ w, f w = 0 ↔ g w = 0) :
    ∃ e : F ≃ₗ[ℚ] G, ∀ w, e (f w) = g w := by
  have hk : LinearMap.ker f = LinearMap.ker g := by
    ext w
    exact h w
  refine ⟨(f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (g.quotKerEquivOfSurjective hg)), fun w ↦ ?_⟩
  simp

/-- Blueprint Proposition 12.3. For two extensions of transcendence degree one with
relatively algebraically closed bases algebraic over `ℚ` in characteristic zero, a graded
isomorphism of absolute rational Milnor rings gives the horizontal correspondence on
points, constants and local quotients. -/
theorem horizontal_of_graded [CharZero k] [CharZero l]
    [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ l]
    (hK : Algebra.trdeg k K = 1) (hL : Algebra.trdeg l L = 1)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : MilnorKQ.IsGraded φ.toAlgHom) :
    Nonempty (Horizontal k l (MilnorKQ.degOneEquiv φ hφ)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap l L).injective
  let ψ := MilnorKQ.degOneEquiv φ hφ
  have hψ (P : Point l L) (d : Coordinate P) : Tame ψ.toLinearMap P d := tame_degOne _ hφ P d
  have hψ' (Q : Point k K) (d : Coordinate Q) : Tame ψ.symm.toLinearMap Q d :=
    tame_degOne _ hφ.symm Q d
  have hKQ : Algebra.trdeg ℚ K = 1 := (TauCeti.trdeg_eq_of_isAlgebraic_base (S := k)).symm.trans hK
  have hLQ : Algebra.trdeg ℚ L = 1 := (TauCeti.trdeg_eq_of_isAlgebraic_base (S := l)).symm.trans hL
  have hk (a : k) : IsAlgebraic ℚ (algebraMap k K a) :=
    (Algebra.IsAlgebraic.isAlgebraic a).algebraMap
  have hl (a : l) : IsAlgebraic ℚ (algebraMap l L a) :=
    (Algebra.IsAlgebraic.isAlgebraic a).algebraMap
  have under (P : Point l L) : ∃ Q : Point k K,
      (∀ w, vq Q w = 0 ↔ vq P (ψ w) = 0) ∧
      (∀ w, uq Q w = 0 → uq P (ψ w) = 0) := by
    obtain ⟨d⟩ := coordinate_nonempty hL P
    exact (point_under hKQ hk P d (hψ P d) (prime_constants hL el hψ)).exists
  have under' (Q : Point k K) : ∃ P : Point l L,
      (∀ w, vq P w = 0 ↔ vq Q (ψ.symm w) = 0) ∧
      (∀ w, uq P w = 0 → uq Q (ψ.symm w) = 0) := by
    obtain ⟨d⟩ := coordinate_nonempty hK Q
    exact (point_under hLQ hl Q d (hψ' Q d) (prime_constants hK ek hψ')).exists
  choose π hπ using under
  choose π' hπ' using under'
  have left (P : Point l L) : π' (π P) = P := by
    apply eq_of_vq_kernel
    ext w
    rw [LinearMap.mem_ker, LinearMap.mem_ker, (hπ' (π P)).1, (hπ P).1, ψ.apply_symm_apply]
  have right (Q : Point k K) : π (π' Q) = Q := by
    apply eq_of_vq_kernel
    ext w
    rw [LinearMap.mem_ker, LinearMap.mem_ker, (hπ (π' Q)).1, (hπ' Q).1, ψ.symm_apply_apply]
  have hprincipal (P : Point l L) (w : VQ K) : uq (π P) w = 0 ↔ uq P (ψ w) = 0 := by
    refine ⟨(hπ P).2 w, fun hw ↦ ?_⟩
    have h := (hπ' (π P)).2 (ψ w) (by rwa [left P])
    simpa only [ψ.symm_apply_apply] using h
  have localPair (P : Point l L) : Nonempty (AtPair ψ (π P) P) := by
    have hvQ : Function.Surjective (vq (π P)) := VOf.proj_surjective bot_le
    have hvP : Function.Surjective (vq P) := VOf.proj_surjective bot_le
    have huQ : Function.Surjective (uq (π P)) := VOf.proj_surjective bot_le
    have huP : Function.Surjective (uq P) := VOf.proj_surjective bot_le
    obtain ⟨eV, heV⟩ := correspondence_quotient_equiv (vq (π P)) (vq P ∘ₗ ψ.toLinearMap)
      hvQ (hvP.comp ψ.surjective) (hπ P).1
    obtain ⟨eU, heU⟩ := correspondence_quotient_equiv (uq (π P)) (uq P ∘ₗ ψ.toLinearMap)
      huQ (huP.comp ψ.surjective) (hprincipal P)
    exact ⟨⟨eV, eU, heV, heU⟩⟩
  let A := LinearMap.range (push (algebraMap k K))
  let B := LinearMap.range (push (algebraMap l L))
  have hconst (w : VQ K) : w ∈ A ↔ ψ w ∈ B := by
    change w ∈ LinearMap.range (push (algebraMap k K)) ↔
      ψ w ∈ LinearMap.range (push (algebraMap l L))
    rw [constants_iff ek, constants_iff el]
    refine ⟨fun hw P ↦ (hπ P).1 w |>.mp (hw (π P)), fun hw Q ↦ ?_⟩
    rw [← right Q]
    exact (hπ (π' Q)).1 w |>.mpr (hw (π' Q))
  have hab : A.map ψ.toLinearMap = B := by
    ext v
    rw [Submodule.mem_map]
    refine ⟨?_, fun hv ↦ ⟨ψ.symm v, (hconst _).mpr ?_, ψ.apply_symm_apply v⟩⟩
    · rintro ⟨w, hw, rfl⟩
      exact (hconst w).mp hw
    · rwa [ψ.apply_symm_apply]
  let eA : VQ k ≃ₗ[ℚ] A := LinearEquiv.ofInjective _ (push_injective (algebraMap k K))
  let eB : VQ l ≃ₗ[ℚ] B := LinearEquiv.ofInjective _ (push_injective (algebraMap l L))
  let eAB := (ψ.submoduleMap A).trans (LinearEquiv.ofEq _ _ hab)
  let α := eA.trans (eAB.trans eB.symm)
  have hα (w : VQ k) : ψ (push (algebraMap k K) w) = push (algebraMap l L) (α w) :=
    congrArg Subtype.val (eB.apply_symm_apply (eAB (eA w))).symm
  exact ⟨{ π := ⟨π, π', left, right⟩
           α := α
           commutes := hα
           atPair := fun P ↦ (localPair P).some }⟩

end MilnorAlgDep.Kronecker.RationalGeneral
