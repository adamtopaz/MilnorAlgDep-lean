module

public import MilnorAlgDep.Kronecker.Rational.General.Correspondence
public import MilnorAlgDep.Kronecker.Rational.General.Dimension
public import MilnorAlgDep.Kronecker.Rational.General.Phase
public import MilnorAlgDep.Kronecker.Rational.General.Specialization
public import MilnorAlgDep.Kronecker.Rational.CurveGlue
public import MilnorAlgDep.Kronecker.Rational.PencilLift
public import MilnorAlgDep.Kronecker.Rational.PhaseConstants

/-!
# Rational reconstruction in transcendence degree one

Gluing and the conclusion of Blueprint Theorem 12.1.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open Filter RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

variable {ψ : VQ K ≃ₗ[ℚ] VQ L}

/-- Part of the proof of Blueprint Theorem 12.1. For extensions of transcendence degree
one with relatively algebraically closed bases, suppose a horizontal correspondence has
constant action given by a field isomorphism of the bases times a positive scale. If the
target base is algebraic over `ℚ` in characteristic zero, the degree-one map is induced by
a field isomorphism times the same scale. -/
theorem positive_lift [CharZero l] [Algebra.IsAlgebraic ℚ l]
    (hK : Algebra.trdeg k K = 1) (hL : Algebra.trdeg l L = 1)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    (C : Horizontal k l ψ) (σ : k ≃+* l) {s : ℚ} (hs : 0 < s)
    (hc : ∀ c : k, C.α (ratCls c) = s • ratCls (σ c)) :
    ∃ τ : K ≃+* L, ∀ x, ψ (ratCls x) = s • ratCls (τ x) := by
  classical
  let : CharZero k := σ.toRingHom.charZero
  let i : l →+* D := (IsAlgClosed.lift : l →ₐ[ℚ] D).toRingHom
  let U := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite
  have he := PencilLiftProof.two_pow_injective k
  have hSample (x : K) (hx : x ∉ (algebraMap k K).fieldRange) :
      Nonempty (Sample ψ C.α x (fun n ↦ (2 : k) ^ n) i U) := by
    have hxtr : Transcendental k x := fun halg ↦ by
      let := ek
      exact hx (IsIntegrallyClosedIn.algebraMap_eq_of_integral halg.isIntegral)
    exact sample_exists hK hL C hxtr he i U hU
  have hLift (x : K) (hx : x ∉ (algebraMap k K).fieldRange) : ∃ t, PairLift ψ s x t := by
    obtain ⟨S⟩ := hSample x hx
    exact pairLift_of_sample σ hc hU S hL el hs
  choose lift hlift using hLift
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
    simpa only [T, dite_eq_right hx] using hlift x hx
  have hTranslate (x : K) (c : k) : T (x + algebraMap k K c) = T x + algebraMap l L (σ c) := by
    by_cases hx : x ∈ (algebraMap k K).fieldRange
    · obtain ⟨d, rfl⟩ := hx
      rw [← map_add, hConst, hConst, map_add, map_add]
    have hxc : x + algebraMap k K c ∉ (algebraMap k K).fieldRange := fun hm ↦ hx (by
      have hd := (algebraMap k K).fieldRange.sub_mem hm
        (RingHom.mem_fieldRange_self (algebraMap k K) c)
      simpa using hd)
    obtain ⟨S⟩ := hSample x hx
    exact translate_of_sample σ hc hU S hs c (hPair x hx) (hPair _ hxc)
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
    have hx0 : x ≠ 0 := fun he ↦ hx (he ▸ (algebraMap k K).fieldRange.zero_mem)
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

end MilnorAlgDep.Kronecker.RationalGeneral

namespace MilnorAlgDep.MilnorKQ

open MilnorAlgDep.Kronecker MilnorAlgDep.Kronecker.RationalCurve
  MilnorAlgDep.Kronecker.RationalGeneral

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

/-- For fields of characteristic zero and transcendence degree one over `ℚ`, each graded
`ℚ`-algebra isomorphism of the absolute rational Milnor rings is induced by a unique pair
`(τ, r)`. Here `τ` is a field isomorphism and `r` is a nonzero rational number acting in
degree `d` by multiplication by `r^d`. The fields need not be finitely generated, even over
their full constant fields.

Blueprint Theorem 12.1. -/
theorem existsUnique_eq_degScale_comp_map_trdegOne
    (hK : Algebra.trdeg ℚ K = 1) (hL : Algebra.trdeg ℚ L = 1)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃! p : (K ≃+* L) × ℚ, p.2 ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) p.2).comp (map (p.1 : K →+* L) bot_le) := by
  let k := algebraicClosure ℚ K
  let l := algebraicClosure ℚ L
  have hk : Algebra.trdeg k K = 1 := full_constants_trdeg hK
  have hl : Algebra.trdeg l L = 1 := full_constants_trdeg hL
  obtain ⟨C⟩ := RationalGeneral.horizontal_of_graded hk hl inferInstance inferInstance φ hφ
  let i : l →+* D := (IsAlgClosed.lift : l →ₐ[ℚ] D).toRingHom
  obtain ⟨σ, r, hr, hc⟩ :=
    phaseConstants C.α i (phase_of_horizontal hk hl inferInstance C i)
  -- The orientation is determined by the scale on constants.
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
  obtain ⟨C'⟩ := RationalGeneral.horizontal_of_graded hk hl inferInstance inferInstance Φ hΦ
  have hc' (c : k) : C'.α (ratCls c) = (ε * r) • ratCls (σ c) := by
    apply push_injective (algebraMap l L)
    rw [← C'.commutes, hΦone, C.commutes, hc, map_smul, map_smul, smul_smul]
  obtain ⟨τ, hτ⟩ := positive_lift hk hl inferInstance inferInstance C' σ hpos hc'
  have hφclass (x : K) : degOneEquiv φ hφ (ratCls x) = r • ratCls (τ x) := by
    apply smul_right_injective _ hε
    change ε • degOneEquiv φ hφ (ratCls x) = ε • (r • ratCls (τ x))
    rw [← hΦone, hτ, smul_smul]
  have h : φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) r).comp (map (τ : K →+* L) bot_le) := by
    refine eq_degScale_comp_map hφ (τ : K →+* L) bot_le r fun a ↦ ?_
    rw [← ratCls_units, ← ratCls_units]
    exact hφclass (a : K)
  have hLalg : ¬ Algebra.IsAlgebraic ℚ L := by
    rw [← trdeg_eq_zero_iff, hL]
    exact one_ne_zero
  refine ⟨(τ, r), ⟨hr, h⟩, fun ⟨τ', r'⟩ ⟨_, h'⟩ ↦ ?_⟩
  obtain ⟨hτ', hr'⟩ := eq_of_degScale_comp_map_eq_charZero hLalg hr (h.symm.trans h')
  rw [hτ', hr']

/-- Over fields of characteristic zero and transcendence degree one over `ℚ`, every graded
`ℚ`-algebra isomorphism of the absolute rational Milnor rings comes from a field isomorphism
and a nonzero rational degree scale. -/
theorem exists_eq_degScale_comp_map_trdegOne
    (hK : Algebra.trdeg ℚ K = 1) (hL : Algebra.trdeg ℚ L = 1)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃ (τ : K ≃+* L) (r : ℚ), r ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) r).comp (map (τ : K →+* L) bot_le) := by
  obtain ⟨⟨τ, r⟩, ⟨hr, h⟩, _⟩ := existsUnique_eq_degScale_comp_map_trdegOne hK hL φ hφ
  exact ⟨τ, r, hr, h⟩

/-- The function-field theorem over algebraic bases follows by computing the absolute
transcendence degrees in the two towers. -/
theorem existsUnique_eq_degScale_comp_map_functionField_of_trdegOne
    {k l K L : Type*} [Field k] [Field l] [Field K] [Field L] [Algebra k K] [Algebra l L]
    [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ l]
    (hK : TauCeti.IsFunctionField k K) (hL : TauCeti.IsFunctionField l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃! p : (K ≃+* L) × ℚ, p.2 ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) p.2).comp (map (p.1 : K →+* L) bot_le) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap l L).injective
  apply existsUnique_eq_degScale_comp_map_trdegOne _ _ φ hφ
  · rw [← TauCeti.trdeg_eq_of_isAlgebraic_base (S := k)]
    exact hK.trdeg_eq_one
  · rw [← TauCeti.trdeg_eq_of_isAlgebraic_base (S := l)]
    exact hL.trdeg_eq_one

end MilnorAlgDep.MilnorKQ
