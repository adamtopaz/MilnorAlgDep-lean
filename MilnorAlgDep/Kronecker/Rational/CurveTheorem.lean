module

public import Mathlib.NumberTheory.NumberField.Basic
public import MilnorAlgDep.Kronecker.Integral.FunctionField.Main
public import MilnorAlgDep.Kronecker.Rational.CurveGlue
public import MilnorAlgDep.Kronecker.Rational.PencilLift
public import MilnorAlgDep.Kronecker.Rational.PhaseConstants
public import MilnorAlgDep.Kronecker.Rational.PhaseRelation
public import MilnorAlgDep.Kronecker.Rational.Theorem

/-!
# Rational Milnor reconstruction for function fields of curves

Lemma 11 and the main theorem of `notes/rational-curves.md`.
-/

@[expose] public section

namespace MilnorAlgDep.MilnorKQ

open TauCeti MilnorAlgDep.Kronecker MilnorAlgDep.Kronecker.RationalCurve

/-- Lemma 11 of `notes/rational-curves.md` (WP5). The scaled graded map determines
both the scale and the field isomorphism. -/
theorem eq_of_degScale_comp_map_eq_functionField
    {l K L : Type*} [Field l] [Field K] [Field L] [Algebra l L] [CharZero L]
    (hL : IsFunctionField l L) (el : IsIntegrallyClosedIn l L)
    {τ τ' : K ≃+* L} {r r' : ℚ} (hr : r ≠ 0)
    (h : (degScale (⊥ : Subgroup Lˣ) r).comp (map (τ : K →+* L) bot_le) =
      (degScale (⊥ : Subgroup Lˣ) r').comp (map (τ' : K →+* L) bot_le)) :
    τ = τ' ∧ r = r' := by
  have hclass (x : K) : r • ratCls (τ x) = r' • ratCls (τ' x) := by
    have he := LinearMap.congr_fun (congrArg degOne h) (ratCls x)
    rwa [degOne_degScale_comp_map, degOne_degScale_comp_map, LinearMap.smul_apply,
      LinearMap.smul_apply, mapRingHom_ratCls, mapRingHom_ratCls] at he
  have hscale : r = r' := by
    have htwo := hclass 2
    rw [map_ofNat, map_ofNat, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at htwo
    refine htwo.resolve_right fun hzero ↦ ?_
    obtain ⟨n, hn, he⟩ := (ratCls_eq_zero_iff two_ne_zero).1 hzero
    exact notTorsion_two n hn he
  subst r'
  let ρ : L ≃+* L := τ.symm.trans τ'
  have hρ (x : L) (hx : x ≠ 0) : ∃ c : l, c ≠ 0 ∧ ρ x = c • x := by
    apply exists_const_smul_of_ratCls_eq el ((map_ne_zero ρ).2 hx) hx
    have he := hclass (τ.symm x)
    rw [RingEquiv.apply_symm_apply] at he
    exact (smul_right_injective _ hr he).symm
  have hfix (x : L) (hx : x ∉ (algebraMap l L).fieldRange) : ρ x = x := by
    have htr : Transcendental l x := fun halg ↦ by
      let := el
      exact hx (IsIntegrallyClosedIn.algebraMap_eq_of_integral halg.isIntegral)
    have hx1 : x + 1 ≠ 0 := fun he ↦ hx ⟨-1, by
      rw [map_neg, map_one]
      linear_combination -he⟩
    obtain ⟨u, _, hu⟩ := hρ x htr.ne_zero
    obtain ⟨v, _, hv⟩ := hρ (x + 1) hx1
    have he : u • x + 1 = v • x + v • (1 : L) := by
      simpa [map_add, map_one, hu, smul_add] using hv
    have hcoeff := Fintype.linearIndependent_iffₛ.mp (linearIndependent_transcendental_pair htr)
      (![u, 1]) (![v, v]) (by simpa [Fin.sum_univ_two] using he)
    have huv : u = v := hcoeff 0
    have h1v : 1 = v := hcoeff 1
    rw [hu, huv, ← h1v, one_smul]
  obtain ⟨t, ht⟩ := hL.exists_transcendental
  have ht' : t ∉ (algebraMap l L).fieldRange := fun ⟨c, hc⟩ ↦
    ht (hc ▸ isAlgebraic_algebraMap c)
  have hρid (x : L) : ρ x = x := by
    by_cases hxc : x ∈ (algebraMap l L).fieldRange
    · rcases eq_or_ne x 0 with rfl | hx
      · exact map_zero ρ
      have hxt : x * t ∉ (algebraMap l L).fieldRange := fun hm ↦ ht' (by
        have hd := (algebraMap l L).fieldRange.div_mem hm hxc
        rwa [mul_comm x t, mul_div_cancel_right₀ _ hx] at hd)
      have he := hfix (x * t) hxt
      rw [map_mul, hfix t ht'] at he
      exact mul_right_cancel₀ ht.ne_zero he
    · exact hfix x hxc
  refine ⟨RingEquiv.ext fun x ↦ ?_, rfl⟩
  have he := hρid (τ x)
  change τ' (τ.symm (τ x)) = τ x at he
  rw [RingEquiv.symm_apply_apply] at he
  exact he.symm

/-- With a positive scale, the lifts of nonconstant functions and the map on constants
combine into a field isomorphism. -/
private theorem exists_lift_of_pos
    {k l K L : Type*} [Field k] [Field l] [Field K] [Field L] [Algebra k K] [Algebra l L]
    [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    {ψ : VQ K ≃ₗ[ℚ] VQ L} (C : Horizontal (k := k) (l := l) ψ) (σ : k ≃+* l)
    {s : ℚ} (hs : 0 < s) (hc : ∀ c : k, C.α (ratCls c) = s • ratCls (σ c)) :
    ∃ τ : K ≃+* L, ∀ x, ψ (ratCls x) = s • ratCls (τ x) := by
  classical
  choose lift hlift using fun x hx ↦ exists_pairLift hK hL ek el C σ hs hc (f := x) hx
  let T (x : K) : L :=
    if hx : x ∈ (algebraMap k K).fieldRange then
      algebraMap l L (σ (RingHom.mem_fieldRange.mp hx).choose)
    else lift x hx
  have hConst (c : k) : T (algebraMap k K c) = algebraMap l L (σ c) := by
    have hm := RingHom.mem_fieldRange_self (algebraMap k K) c
    have he := (algebraMap k K).injective (RingHom.mem_fieldRange.mp hm).choose_spec
    dsimp only [T]
    rw [dite_eq_left hm, he]
  have hPair (x : K) (hx : x ∉ (algebraMap k K).fieldRange) : PairLift ψ s x (T x) := by
    dsimp only [T]
    rw [dite_eq_right hx]
    exact hlift x hx
  have hTranslate (x : K) (c : k) : T (x + algebraMap k K c) = T x + algebraMap l L (σ c) := by
    by_cases hx : x ∈ (algebraMap k K).fieldRange
    · obtain ⟨d, rfl⟩ := hx
      rw [← map_add, hConst, hConst, map_add, map_add]
    have hxc : x + algebraMap k K c ∉ (algebraMap k K).fieldRange := fun hm ↦ hx (by
      have hd := (algebraMap k K).fieldRange.sub_mem hm
        (RingHom.mem_fieldRange_self (algebraMap k K) c)
      simpa using hd)
    exact translate_pairLift hK hL ek C σ hs hc hx c (hPair x hx) (hPair _ hxc)
  have hNonzero (x : K) (hx0 : x ≠ 0) : T x ≠ 0 := by
    by_cases hx : x ∈ (algebraMap k K).fieldRange
    · obtain ⟨c, rfl⟩ := hx
      rw [hConst]
      exact (map_ne_zero (algebraMap l L)).2 ((map_ne_zero σ).2 (fun he ↦ hx0 (by simp [he])))
    · exact (hPair x hx).1
  have hClass (x : K) : ψ (ratCls x) = s • ratCls (T x) := by
    by_cases hx : x ∈ (algebraMap k K).fieldRange
    · obtain ⟨c, rfl⟩ := hx
      rw [← push_ratCls, C.commutes, hc, map_smul, push_ratCls, hConst]
    · exact (hPair x hx).2.2.1
  have hTranscendental (x : K) (hx : x ∉ (algebraMap k K).fieldRange) :
      Transcendental l (T x) := by
    have hx0 : x ≠ 0 := fun he ↦ hx (by
      rw [he]
      exact (algebraMap k K).fieldRange.zero_mem)
    intro halg
    let := el
    obtain ⟨c, hTc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral halg.isIntegral
    let d := σ.symm c
    have he : T (algebraMap k K d) = T x := by
      rw [hConst, RingEquiv.apply_symm_apply, hTc]
    have hd0 : algebraMap k K d ≠ 0 := fun hd ↦ hNonzero x hx0 (by
      rw [← he, hd]
      simpa using hConst 0)
    have hxe : ratCls x = ratCls (algebraMap k K d) := ψ.injective
      (by rw [hClass x, hClass (algebraMap k K d), he])
    obtain ⟨a, _, ha⟩ := exists_const_smul_of_ratCls_eq ek hx0 hd0 hxe
    exact hx ⟨a * d, by rw [map_mul, ha, Algebra.smul_def]⟩
  obtain ⟨τ, hτ⟩ := glue el σ s hs.ne' ψ T hConst hTranslate hNonzero hClass hTranscendental
  exact ⟨τ, fun x ↦ (hτ x).symm ▸ hClass x⟩

/-- Reconstruct the field map and signed degree scale when both bases are the full constants. -/
private theorem exists_eq_degScale_comp_map_of_exact_constants
    {k l K L : Type*} [Field k] [Field l] [Field K] [Field L] [Algebra k K] [Algebra l L]
    [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃ (τ : K ≃+* L) (r : ℚ), r ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) r).comp (map (τ : K →+* L) bot_le) := by
  obtain ⟨C⟩ := horizontal_of_graded hK hL ek el φ hφ
  let i : l →+* D := (IsAlgClosed.lift : l →ₐ[ℚ] D).toRingHom
  obtain ⟨σ, r, hr, hc⟩ :=
    phaseConstants C.α i (phaseRelation_of_horizontal hK hL ek el C i)
  -- Orient the map so that the scale in the pencil lifting lemma is positive.
  let ε : ℚ := if 0 < r then 1 else -1
  have hε : ε ≠ 0 := by
    dsimp [ε]
    split <;> norm_num
  have hpos : 0 < ε * r := by
    dsimp [ε]
    split
    · simpa
    · rw [neg_one_mul]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt ‹¬ 0 < r›) hr)
  let Φ := φ.trans (degScaleEquiv ε hε)
  have hΦhom : Φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) ε).comp φ.toAlgHom := rfl
  have hΦ : IsGraded Φ.toAlgHom := hΦhom ▸ (isGraded_degScale ε).comp hφ
  have hΦone (v : VQ K) : degOneEquiv Φ hΦ v = ε • degOneEquiv φ hφ v := by
    change degOne Φ.toAlgHom v = ε • degOne φ.toAlgHom v
    rw [hΦhom, degOne_comp _ hφ, degOne_degScale]
    rfl
  obtain ⟨C'⟩ := horizontal_of_graded hK hL ek el Φ hΦ
  have hc' (c : k) : C'.α (ratCls c) = (ε * r) • ratCls (σ c) := by
    apply push_injective (algebraMap l L)
    rw [← C'.commutes, hΦone, C.commutes, hc, map_smul, map_smul, smul_smul]
  obtain ⟨τ, hτ⟩ := exists_lift_of_pos hK hL ek el C' σ hpos hc'
  have hφclass (x : K) : degOneEquiv φ hφ (ratCls x) = r • ratCls (τ x) := by
    apply smul_right_injective _ hε
    change ε • degOneEquiv φ hφ (ratCls x) = ε • (r • ratCls (τ x))
    rw [← hΦone, hτ, smul_smul]
  refine ⟨τ, r, hr, eq_degScale_comp_map hφ (τ : K →+* L) bot_le r fun a ↦ ?_⟩
  rw [← ratCls_units, ← ratCls_units]
  exact hφclass (a : K)

/-- Rational Milnor reconstruction for function fields of one variable of every genus over
characteristic-zero fields algebraic over `ℚ`. Every graded `ℚ`-algebra isomorphism of the
absolute rational Milnor rings is induced by a unique pair `(τ, r)`, where `τ` is a field
isomorphism and `r` is a nonzero rational number scaling degree `d` by `r^d`. The bases
may be smaller than the full constant fields.

This theorem is outside the blueprint. It is Lemma 11 of `notes/rational-curves.md` and
includes the case of rational function fields over bases algebraic over `ℚ`. -/
theorem existsUnique_eq_degScale_comp_map_functionField'
    {k l K L : Type*} [Field k] [Field l] [Field K] [Field L] [Algebra k K] [Algebra l L]
    [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃! p : (K ≃+* L) × ℚ, p.2 ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) p.2).comp
        (map (p.1 : K →+* L) bot_le) := by
  have : CharZero (algebraicClosure k K) :=
    charZero_of_injective_algebraMap (algebraMap k (algebraicClosure k K)).injective
  have : CharZero (algebraicClosure l L) :=
    charZero_of_injective_algebraMap (algebraMap l (algebraicClosure l L)).injective
  have := FunctionFieldCurve.isAlgebraic_algebraicClosure (k := k) (F := K)
  have := FunctionFieldCurve.isAlgebraic_algebraicClosure (k := l) (F := L)
  obtain ⟨τ, r, hr, h⟩ := exists_eq_degScale_comp_map_of_exact_constants
    hK.algebraicClosure hL.algebraicClosure inferInstance inferInstance φ hφ
  have := charZero_of_injective_algebraMap (algebraMap l L).injective
  refine ⟨(τ, r), ⟨hr, h⟩, fun ⟨τ', r'⟩ ⟨_, h'⟩ ↦ ?_⟩
  obtain ⟨hτ, hscale⟩ :=
    eq_of_degScale_comp_map_eq_functionField hL.algebraicClosure inferInstance hr (h.symm.trans h')
  rw [hτ, hscale]

/-- Every graded isomorphism of the absolute rational Milnor rings of two one-variable
function fields over constants algebraic over `ℚ` comes from a field isomorphism and
a nonzero rational degree scale. -/
theorem exists_eq_degScale_comp_map_functionField'
    {k l K L : Type*} [Field k] [Field l] [Field K] [Field L] [Algebra k K] [Algebra l L]
    [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃ (τ : K ≃+* L) (r : ℚ), r ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) r).comp (map (τ : K →+* L) bot_le) := by
  obtain ⟨⟨τ, r⟩, ⟨hr, h⟩, _⟩ := existsUnique_eq_degScale_comp_map_functionField' hK hL φ hφ
  exact ⟨τ, r, hr, h⟩

/-- For one-variable function fields over constants algebraic over `ℚ`, the absolute rational
Milnor rings are isomorphic as graded `ℚ`-algebras if and only if the fields are isomorphic. -/
theorem nonempty_algEquiv_functionField_iff'
    {k l K L : Type*} [Field k] [Field l] [Field K] [Field L] [Algebra k K] [Algebra l L]
    [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L) :
    (∃ φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ),
      IsGraded φ.toAlgHom) ↔ Nonempty (K ≃+* L) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨τ⟩ ↦ ⟨mapAlgEquiv τ, isGraded_map _ _⟩⟩
  obtain ⟨τ, -⟩ := exists_eq_degScale_comp_map_functionField' hK hL φ hφ
  exact ⟨τ⟩

/-- Over number fields, a graded isomorphism of absolute rational Milnor rings of function
fields uniquely determines a field isomorphism and a nonzero rational degree scale. -/
theorem existsUnique_eq_degScale_comp_map_functionField_of_numberField
    {k l K L : Type*} [Field k] [Field l] [Field K] [Field L] [Algebra k K] [Algebra l L]
    [NumberField k] [NumberField l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃! p : (K ≃+* L) × ℚ, p.2 ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) p.2).comp
        (map (p.1 : K →+* L) bot_le) :=
  existsUnique_eq_degScale_comp_map_functionField' hK hL φ hφ

end MilnorAlgDep.MilnorKQ
