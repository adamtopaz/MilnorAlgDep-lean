module

public import MilnorAlgDep.Kronecker.Integral.Relative.TwoPlaces
public import MilnorAlgDep.Kronecker.Rational.General.CharZero
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Integral applications in characteristic zero

The absolute and torsion classifications from Part C of `notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep

variable {K L : Type*} [Field K] [Field L]

namespace MilnorKRel

variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

namespace CharZero

open WithZero

-- TODO(move): generalizes the torsion containment argument in Relative/Main.lean to saturation.
/-- The saturation of a torsion denominator consists of units algebraic over the rationals. -/
private theorem sat_le_algebraicClosure [_root_.CharZero L]
    (hH' : H' ≤ CommGroup.torsion Lˣ) :
    Subgroup.sat H' ≤ constUnits (algebraicClosure ℚ L).toSubfield L := by
  intro x hx
  obtain ⟨n, hn, hx⟩ := Subgroup.mem_sat.mp hx
  obtain ⟨m, hm, hxm⟩ := isOfFinOrder_iff_pow_eq_one.mp (hH' hx)
  rw [mem_constUnits_subfield, IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
  apply IsAlgebraic.of_pow (Nat.mul_pos hn hm)
  rw [← Units.val_pow_eq_pow_val, pow_mul, hxm, Units.val_one]
  exact isAlgebraic_one

/-- A valuation trivial on the rationals is trivial on the relative algebraic closure of the
rationals. -/
private theorem trivialOn_algebraicClosure [_root_.CharZero L]
    {v : Valuation L ℤᵐ⁰} (hv : v.IsTrivialOn ℚ) :
    v.IsTrivialOn (algebraicClosure ℚ L).toSubfield := by
  constructor
  intro a ha
  have hrat (q : ℚ) : algebraMap ℚ L q ∈ v.valuationSubring :=
    (v.mem_valuationSubring_iff _).mpr (Valuation.IsTrivialOn.valuation_algebraMap_le_one v q)
  apply v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.mpr
  exact ValuationExt.valuation_eq_one_of_isAlgebraic hrat
    (mem_algebraicClosure_iff.mp a.property) (Subtype.coe_injective.ne ha)

end CharZero

/-- For characteristic-zero fields of positive absolute transcendence degree, with two
distinct normalized target places trivial on the rationals and torsion denominators on both
sides, every graded integral isomorphism comes from a unique field isomorphism transporting the
actual denominators and a unique degree sign. See Part C of `notes/relative-general.md`.
This result is outside the blueprint. -/
theorem torsionIntegral [CharZero K] [CharZero L]
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L)
    (places : TwoPlaces ℚ L) (hH : H ≤ CommGroup.torsion Kˣ)
    (hH' : H' ≤ CommGroup.torsion Lˣ) (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : MilnorKRel.IsGraded φ.toRingHom) :
    ∃! p : {τ : K ≃+* L // H'.comap (onUnits τ) = H} × Bool,
      φ = if p.2 then (MilnorKRel.mapEquiv p.1.val p.1.property).trans (MilnorKRel.negDeg H')
          else MilnorKRel.mapEquiv p.1.val p.1.property := by
  have hpow (x : Kˣ) (hx : x ∈ H) := MilnorKQ.exists_pow_mem_bot_of_mem_torsion (hH hx)
  have hpow' (x : Lˣ) (hx : x ∈ H') := MilnorKQ.exists_pow_mem_bot_of_mem_torsion (hH' hx)
  let source := MilnorKQ.projEquiv bot_le hpow
  let target := MilnorKQ.projEquiv bot_le hpow'
  let Φ := (source.trans (ratAlgEquiv φ)).trans target.symm
  have hΦ : MilnorKQ.IsGraded Φ.toAlgHom := by
    change MilnorKQ.IsGraded
      (target.symm.toAlgHom.comp ((ratAlgEquiv φ).toAlgHom.comp source.toAlgHom))
    exact (MilnorKQ.isGraded_projEquiv_symm bot_le hpow').comp
      ((isGraded_ratAlgEquiv hφ).comp (MilnorKQ.isGraded_projEquiv bot_le hpow))
  have hformula (τ : K ≃+* L) (r : ℚ) :
      Φ.toAlgHom = (MilnorKQ.degScale (⊥ : Subgroup Lˣ) r).comp
          (MilnorKQ.map (τ : K →+* L) bot_le) ↔
        ∀ x : Kˣ, ratAlgEquiv φ (MilnorKQ.ι H (VOf.cls H (.ofMul x))) =
          r • MilnorKQ.ι H' (VOf.cls H' (.ofMul (onUnits τ x))) := by
    constructor
    · intro h x
      have hx := AlgHom.congr_fun h (MilnorKQ.ι ⊥ (VOf.cls ⊥ (.ofMul x)))
      apply_fun target at hx
      simpa only [Φ, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
        AlgHom.comp_apply, MilnorKQ.map_ι, VOf.mapRingHom_cls, MilnorKQ.degScale_ι, map_smul,
        source, target, MilnorKQ.projEquiv_apply, MilnorKQ.proj_ι, VOf.proj_cls] using hx
    · intro h
      apply MilnorKQ.algHom_ext_cls
      intro x
      apply target.injective
      simpa only [Φ, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
        AlgHom.comp_apply, MilnorKQ.map_ι, VOf.mapRingHom_cls, MilnorKQ.degScale_ι, map_smul,
        source, target, MilnorKQ.projEquiv_apply, MilnorKQ.proj_ι, VOf.proj_cls] using h x
  obtain ⟨⟨τ, r⟩, ⟨hr, hmap⟩, hunique⟩ :=
    MilnorKQ.existsUnique_eq_degScale_comp_map_charZero hK hL Φ hΦ
  have hunit (x : Kˣ) : VOf.ofQuot H' (.ofMul (degOneEquiv φ hφ x)) =
      r • VOf.cls H' (.ofMul (onUnits τ x)) := by
    apply MilnorKQ.ι_inj.mp
    rw [← degOne_ratAlgEquiv_cls hφ, ← (isGraded_ratAlgEquiv hφ).apply_ι, map_smul]
    exact (hformula τ r).mp hmap x
  have hplaces : TwoPlaces (algebraicClosure ℚ L).toSubfield L := by
    obtain ⟨v, w, hv, hw, hvq, hwq, hne⟩ := places
    exact ⟨v, w, hv, hw, CharZero.trivialOn_algebraicClosure hvq,
      CharZero.trivialOn_algebraicClosure hwq, hne⟩
  let signedMap (σ : {σ : K ≃+* L // H'.comap (onUnits σ) = H}) (b : Bool) :=
    if b then (mapEquiv σ.val σ.property).trans (negDeg H') else mapEquiv σ.val σ.property
  change ∃! p : {σ : K ≃+* L // H'.comap (onUnits σ) = H} × Bool, φ = signedMap p.1 p.2
  obtain ⟨hτ, h⟩ :=
    twoPlaceUpgrade _ (CharZero.sat_le_algebraicClosure hH') hplaces φ hφ τ
      (Units.mk0 r hr) hunit
  obtain ⟨b, hb, hrb⟩ : ∃ b : Bool, φ = signedMap ⟨τ, hτ⟩ b ∧ r = if b then -1 else 1 := by
    rcases h with ⟨hr, he⟩ | ⟨hr, he⟩
    · exact ⟨false, he, congrArg Units.val hr⟩
    · exact ⟨true, he, congrArg Units.val hr⟩
  refine ⟨(⟨τ, hτ⟩, b), hb, ?_⟩
  rintro ⟨⟨σ, hσ⟩, c⟩ hc
  let s : ℚ := if c then -1 else 1
  have hs : s ≠ 0 := by cases c <;> simp [s]
  have hσs : (σ, s) = (τ, r) := hunique (σ, s) ⟨hs, (hformula σ s).mpr (fun x ↦ by
    rw [hc, ← toMilnorKQ_ι_mk, ratAlgEquiv_toMilnorKQ]
    cases c <;> simp [s, signedMap, mapEquiv_ι, negDeg_ι])⟩
  apply Prod.ext (Subtype.ext (congrArg Prod.fst hσs))
  have hsign : s = r := congrArg Prod.snd hσs
  rw [hrb] at hsign
  cases b <;> cases c <;> first | rfl | norm_num [s] at hsign

/-- The valuations at zero and infinity give two distinct normalized places of the rational
function field over any field. -/
theorem twoPlaces_ratFunc (k : Type*) [Field k] : TwoPlaces k (RatFunc k) := by
  let P : TauCeti.Place k (RatFunc k) :=
    TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := k))
  let Q := TauCeti.Place.infty k
  refine ⟨P.valuation, Q.valuation, P.valuation_surjective, Q.valuation_surjective,
    P.isTrivialOn, Q.isTrivialOn, ?_⟩
  intro h
  apply TauCeti.Place.adicOfIrreducible_ne_infty (Polynomial.irreducible_X (R := k))
  apply TauCeti.Place.integers_injective
  simpa only [TauCeti.Place.integers_def] using h

/-- The two places of `ℚ(t)` are trivial for its canonical rational algebra structure. -/
theorem twoPlaces_ratFunc_rat : TwoPlaces ℚ (RatFunc ℚ) := by
  have h := Subsingleton.elim (RatFunc.instAlgebraOfPolynomial ℚ ℚ)
    (inferInstance : Algebra ℚ (RatFunc ℚ))
  exact Eq.mp (congrArg (fun A ↦ @TwoPlaces ℚ _ (RatFunc ℚ) _ A) h) (twoPlaces_ratFunc ℚ)

end MilnorKRel

namespace MilnorK

open MilnorKRel (TwoPlaces)

/-- For characteristic-zero fields of positive absolute transcendence degree, with two distinct
normalized target places trivial on the rationals, every graded absolute integral isomorphism
comes from a unique field isomorphism and a unique degree sign. See Part C of
`notes/relative-general.md`. This result is outside the blueprint. -/
theorem absoluteIntegral [CharZero K] [CharZero L]
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L)
    (places : TwoPlaces ℚ L) (φ : MilnorK K ≃+* MilnorK L) (hφ : MilnorK.IsGraded φ.toRingHom) :
    ∃! p : (K ≃+* L) × Bool, φ = if p.2 then (MilnorK.mapEquiv p.1).trans (MilnorK.negDeg L)
        else MilnorK.mapEquiv p.1 := by
  let relative (ψ : MilnorK K ≃+* MilnorK L) :=
    ((MilnorKRel.botEquiv K).trans ψ).trans (MilnorKRel.botEquiv L).symm
  have hrelative : Function.Injective relative := by
    intro ψ ψ' he
    ext x
    exact (MilnorKRel.botEquiv L).symm.injective
      (by simpa only [relative, RingEquiv.trans_apply, RingEquiv.apply_symm_apply] using
        RingEquiv.congr_fun he ((MilnorKRel.botEquiv K).symm x))
  have hgraded : MilnorKRel.IsGraded (relative φ).toRingHom := by
    apply MilnorKRel.isGraded_of_mem_grade_one
    intro a
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective a.toMul
    obtain rfl : Additive.ofMul (x : Kˣ ⧸ (⊥ : Subgroup Kˣ)) = a := congrArg Additive.ofMul hx
    change relative φ _ ∈ _
    dsimp only [relative]
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, MilnorKRel.botEquiv_ι,
      apply_ι_ofMul φ hφ, MilnorKRel.botEquiv_symm_ι]
    exact MilnorKRel.ι_mem_grade_one _
  have hsigned (τ : K ≃+* L) (hτ : (⊥ : Subgroup Lˣ).comap (onUnits τ) = ⊥) (b : Bool) :
      relative (if b then (mapEquiv τ).trans (negDeg L) else mapEquiv τ) =
        if b then (MilnorKRel.mapEquiv τ hτ).trans (MilnorKRel.negDeg ⊥)
          else MilnorKRel.mapEquiv τ hτ := by
    apply RingEquiv.toRingHom_injective
    apply MilnorKRel.ringHom_ext
    intro x
    cases b <;>
      simp [relative, mapEquiv_ι, MilnorKRel.mapEquiv_ι, negDeg_ι, MilnorKRel.negDeg_ι] <;>
      rfl
  obtain ⟨⟨⟨τ, hτ⟩, b⟩, hb, hunique⟩ :=
    MilnorKRel.torsionIntegral hK hL places bot_le bot_le (relative φ) hgraded
  refine ⟨(τ, b), hrelative (hb.trans (hsigned τ hτ b).symm), ?_⟩
  rintro ⟨σ, c⟩ hc
  have hσ : (⊥ : Subgroup Lˣ).comap (onUnits σ) = ⊥ := by
    ext x
    exact (map_eq_one_iff _ (Units.map_injective σ.injective))
  exact congrArg (fun q ↦ (q.1.val, q.2))
    (hunique (⟨σ, hσ⟩, c) ((congrArg relative hc).trans (hsigned σ hσ c)))

/-- With two normalized target places trivial on the rationals, a graded absolute integral
isomorphism between characteristic-zero fields of positive absolute transcendence degree is a
field map followed by a possible degree sign. -/
theorem exists_eq_mapEquiv_or_of_twoPlaces [CharZero K] [CharZero L]
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L)
    (places : TwoPlaces ℚ L) (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded φ.toRingHom) :
    ∃ τ : K ≃+* L, φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L) := by
  obtain ⟨⟨τ, b⟩, hb, _⟩ := absoluteIntegral hK hL places φ hφ
  cases b
  · exact ⟨τ, Or.inl hb⟩
  · exact ⟨τ, Or.inr hb⟩

/-- Under the characteristic-zero, positive absolute transcendence degree and two target place
hypotheses of `absoluteIntegral`, gradedness is equivalent to being a signed field map. -/
theorem isGraded_iff_exists_eq_mapEquiv_or_of_twoPlaces [CharZero K] [CharZero L]
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L)
    (places : TwoPlaces ℚ L) (φ : MilnorK K ≃+* MilnorK L) :
    IsGraded φ.toRingHom ↔
      ∃ τ : K ≃+* L, φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L) := by
  refine ⟨exists_eq_mapEquiv_or_of_twoPlaces hK hL places φ, ?_⟩
  rintro ⟨τ, rfl | rfl⟩
  · exact isGraded_mapEquiv τ
  · exact isGraded_negDeg_mapEquiv τ

-- Check the transcendence-degree-one specialization without a finite-type assumption.
example [CharZero K] [CharZero L] (dK : Algebra.trdeg ℚ K = 1)
    (dL : Algebra.trdeg ℚ L = 1) (places : MilnorKRel.TwoPlaces ℚ L)
    (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded φ.toRingHom) :
    ∃! p : (K ≃+* L) × Bool, φ = if p.2 then (mapEquiv p.1).trans (negDeg L)
        else mapEquiv p.1 := by
  apply absoluteIntegral _ _ places φ hφ
  · intro hK
    have h := trdeg_eq_zero_iff.mpr hK
    rw [dK] at h
    exact one_ne_zero h
  · intro hL
    have h := trdeg_eq_zero_iff.mpr hL
    rw [dL] at h
    exact one_ne_zero h

namespace CharZero

/-- Compatible factorial roots of the rational function parameter, starting with `X`. -/
private noncomputable def factorialRoot : ℕ → AlgebraicClosure (RatFunc ℚ)
  | 0 => algebraMap (RatFunc ℚ) _ RatFunc.X
  | n + 1 => (IsAlgClosed.exists_pow_nat_eq (factorialRoot n) (Nat.succ_pos n)).choose

/-- Each factorial-root stage embeds in the next one by the chosen power relation. -/
private theorem factorialRootStages_mono :
    Monotone (fun n ↦ IntermediateField.adjoin ℚ {factorialRoot n}) := by
  apply monotone_nat_of_le_succ
  intro n
  have hroot : factorialRoot (n + 1) ^ (n + 1) = factorialRoot n :=
    (IsAlgClosed.exists_pow_nat_eq (factorialRoot n) (Nat.succ_pos n)).choose_spec
  apply IntermediateField.adjoin_le_iff.mpr
  rw [Set.singleton_subset_iff, ← hroot]
  exact pow_mem (IntermediateField.mem_adjoin_of_mem ℚ (Set.mem_singleton _)) _

/-- The ascending union of the rational fields generated by the factorial roots. -/
private noncomputable abbrev factorialRootTower :
    IntermediateField ℚ (AlgebraicClosure (RatFunc ℚ)) :=
  ⨆ n, IntermediateField.adjoin ℚ {factorialRoot n}

-- The places at 1 and 2 constructed in Part C of the notes are assumed here.
example (places : TwoPlaces ℚ factorialRootTower)
    (φ : MilnorK factorialRootTower ≃+* MilnorK factorialRootTower) (hφ : IsGraded φ.toRingHom) :
    ∃! p : (factorialRootTower ≃+* factorialRootTower) × Bool,
      φ = if p.2 then (mapEquiv p.1).trans (negDeg factorialRootTower) else mapEquiv p.1 := by
  have h : ¬ Algebra.IsAlgebraic ℚ factorialRootTower := by
    intro halg
    let t : factorialRootTower := ⟨factorialRoot 0, by
      change factorialRoot 0 ∈ (factorialRootTower : Set _)
      rw [IntermediateField.coe_iSup_of_directed factorialRootStages_mono.directed_le]
      exact Set.mem_iUnion.mpr ⟨0, IntermediateField.mem_adjoin_of_mem ℚ (Set.mem_singleton _)⟩⟩
    let _ : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
    let inclusion := algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ))
    have ht : Transcendental ℚ (factorialRoot 0) :=
      (transcendental_ringHom_iff_of_comp_eq (RingEquiv.refl ℚ) inclusion
        inclusion.injective (Subsingleton.elim _ _)).mpr RatFunc.transcendental_X
    exact ht ((halg.isAlgebraic t).algHom factorialRootTower.val)
  exact absoluteIntegral h h places φ hφ

end CharZero

end MilnorK

end MilnorAlgDep
