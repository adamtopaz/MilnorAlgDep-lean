module

public import Mathlib.FieldTheory.PrimeField
public import MilnorAlgDep.Kronecker.Kaplansky
public import MilnorAlgDep.Kronecker.Rational.Constants
public import MilnorAlgDep.Kronecker.Rational.PhaseDefs
public import MilnorAlgDep.Kronecker.Rational.PowerPair
public import MilnorAlgDep.Milnor.TheoremD
public import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Characteristic-zero dimension split and uniqueness

The dimension and uniqueness arguments from §§11 and 12 of `notes/rational-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.MilnorKQ

open MilnorAlgDep.Kronecker MilnorAlgDep.Kronecker.RationalCurve

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

/-- In characteristic zero, independence over the prime subfield is independence over ℚ. -/
private theorem dimension_algebraicIndependent_bot_iff {ι : Type*} {x : ι → K} :
    AlgebraicIndependent (⊥ : Subfield K) x ↔ AlgebraicIndependent ℚ x :=
  algebraicIndependent_ringHom_iff_of_comp_eq (Subfield.botEquivRat K).symm (RingHom.id K)
    Function.injective_id (Subsingleton.elim _ _)

/-- §1 of `notes/rational-general.md` (WP6). Passing to the full constants preserves
transcendence degree one. -/
theorem full_constants_trdeg (hK : Algebra.trdeg ℚ K = 1) :
    Algebra.trdeg (algebraicClosure ℚ K) K = 1 := by
  rwa [TauCeti.trdeg_eq_of_isAlgebraic_base (R := ℚ)]

/-- §11 of `notes/rational-general.md` (WP6). In positive transcendence degree, the scaled Milnor
map determines both its scale and its field isomorphism. -/
theorem eq_of_degScale_comp_map_eq_charZero (hL : ¬ Algebra.IsAlgebraic ℚ L)
    {τ τ' : K ≃+* L} {r r' : ℚ} (hr : r ≠ 0)
    (h : (degScale (⊥ : Subgroup Lˣ) r).comp (map (τ : K →+* L) bot_le) =
      (degScale (⊥ : Subgroup Lˣ) r').comp (map (τ' : K →+* L) bot_le)) :
    τ = τ' ∧ r = r' := by
  have hclass (x : Kˣ) : r • ratCls (τ (x : K)) = r' • ratCls (τ' (x : K)) := by
    have he := LinearMap.congr_fun (congrArg degOne h) (ratCls (x : K))
    simpa only [degOne_degScale_comp_map, LinearMap.smul_apply, push_ratCls,
      RingEquiv.coe_toRingHom] using he
  have hscale : r = r' := by
    have htwo := hclass (Units.mk0 (2 : K) two_ne_zero)
    rw [Units.val_mk0, map_ofNat, map_ofNat, ← sub_eq_zero, ← sub_smul, smul_eq_zero,
      sub_eq_zero] at htwo
    refine htwo.resolve_right fun hzero ↦ ?_
    obtain ⟨n, hn, he⟩ := (ratCls_eq_zero_iff two_ne_zero).1 hzero
    exact notTorsion_two n hn he
  subst r'
  let ρ : L ≃+* L := τ.symm.trans τ'
  have hρ (x : L) (hx : x ≠ 0) : ratCls (ρ x) = ratCls x := by
    have he := hclass (Units.mk0 (τ.symm x) ((map_ne_zero τ.symm).2 hx))
    rw [Units.val_mk0, RingEquiv.apply_symm_apply] at he
    exact (smul_right_injective _ hr he).symm
  have hfix (x : L) (hx : Transcendental ℚ x) : ρ x = x := by
    have hx₁ : 1 - x ≠ 0 := sub_ne_zero.mpr fun he ↦ hx (he ▸ isAlgebraic_one)
    obtain ⟨u, ⟨n, hn, hu⟩, hmul⟩ :=
      (ratCls_eq_ratCls_iff ((map_ne_zero ρ).2 hx.ne_zero) hx.ne_zero).1 (hρ x hx.ne_zero)
    obtain ⟨v, ⟨m, hm, hv⟩, hcompl⟩ :=
      (ratCls_eq_ratCls_iff ((map_ne_zero ρ).2 hx₁) hx₁).1 (hρ (1 - x) hx₁)
    exact eq_of_scaled_complements hx
      (IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn) (hu ▸ isAlgebraic_one))
      (IsAlgebraic.of_pow (Nat.pos_of_ne_zero hm) (hv ▸ isAlgebraic_one))
      hmul (by simpa only [map_sub, map_one] using hcompl)
  obtain ⟨t, ht⟩ := Algebra.transcendental_def.mp
    (Algebra.transcendental_iff_not_isAlgebraic.mpr hL)
  have hρid (x : L) : ρ x = x := by
    by_cases hx : IsAlgebraic ℚ x
    · rcases eq_or_ne x 0 with rfl | hx₀
      · exact map_zero ρ
      have hxt : Transcendental ℚ (x * t) := fun he ↦ ht <| by
        have hd := he.isIntegral.div hx.isIntegral
        rw [mul_comm x t, mul_div_cancel_right₀ _ hx₀] at hd
        exact hd.isAlgebraic
      have he := hfix (x * t) hxt
      rw [map_mul, hfix t ht] at he
      exact mul_right_cancel₀ ht.ne_zero he
    · exact hfix x hx
  refine ⟨RingEquiv.ext fun x ↦ ?_, rfl⟩
  simpa [ρ] using (hρid (τ x)).symm

/-- §12 of `notes/rational-general.md` (WP6). A nonalgebraic characteristic-zero field has
transcendence degree one or admits an independent pair. -/
theorem one_or_independent (hK : ¬ Algebra.IsAlgebraic ℚ K) :
    Algebra.trdeg ℚ K = 1 ∨ ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x := by
  by_cases h : Algebra.trdeg ℚ K = 1
  · exact Or.inl h
  right
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  have hpos : 1 ≤ Algebra.trdeg ℚ K :=
    Cardinal.one_le_iff_ne_zero.mpr (mt trdeg_eq_zero_iff.mp hK)
  have htwo : (2 : Cardinal) ≤ Cardinal.mk s := by
    rw [hs.cardinalMk_eq_trdeg, Cardinal.two_le_iff_one_lt]
    exact lt_of_le_of_ne hpos (Ne.symm h)
  obtain ⟨e⟩ : Nonempty (Fin 2 ↪ s) := Cardinal.lift_mk_le'.mp (by simpa using htwo)
  exact ⟨Subtype.val ∘ e, dimension_algebraicIndependent_bot_iff.mpr (hs.1.comp e e.injective)⟩

/-- §12 of `notes/rational-general.md` (WP6). There is no graded equivalence from the
one-variable case to a field with an independent pair. -/
theorem no_gradedEquiv_one_high (hK : Algebra.trdeg ℚ K = 1)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x) :
    ¬ ∃ φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ),
      IsGraded φ.toAlgHom := by
  rintro ⟨φ, hφ⟩
  have htrdeg : Algebra.trdeg ℚ K ≠ 0 := by rw [hK]; exact one_ne_zero
  obtain ⟨t, ht⟩ := Algebra.transcendental_def.mp (trdeg_ne_zero_iff.mp htrdeg)
  have ht' : Transcendental (⊥ : Subfield K) t :=
    transcendental_ringHom_iff_of_comp_eq (Subfield.botEquivRat K).symm (RingHom.id K)
      Function.injective_id (Subsingleton.elim _ _) |>.mpr ht
  have hbij := degOne_bijective φ hφ
  obtain ⟨τ, r, hr, hτ⟩ := TheoremD.exists_eq_of_degOne_bijective φ.toAlgHom hφ hbij
    ⟨t, ht'⟩ hL (fun h ↦ absurd ringChar.eq_zero h)
  have hclasses : Function.Surjective (push τ) := by
    intro v
    obtain ⟨w, hw⟩ := hbij.2 (r • v)
    rw [hτ, degOne_degScale_comp_map, LinearMap.smul_apply] at hw
    exact ⟨w, smul_right_injective _ hr hw⟩
  -- Clearing denominators and torsion puts a positive power of each unit in the field range.
  have hsurj : Function.Surjective τ := by
    apply RingHom.fieldRange_eq_top_iff.mp
    apply subfield_eq_top_of_forall_pow_mem
    intro y hy
    obtain ⟨w, hw⟩ := hclasses (ratCls y)
    obtain ⟨n, a, hn, ha⟩ := VOf.exists_nsmul_eq_cls w
    have he : ratCls (τ (a : K)) = ratCls (y ^ n) := by
      rw [← push_ratCls, ratCls_units, ← ha, map_nsmul, hw, ratCls_pow]
    obtain ⟨ζ, ⟨m, hm, hζ⟩, hpow⟩ :=
      (ratCls_eq_ratCls_iff ((map_ne_zero τ).2 a.ne_zero) (pow_ne_zero n hy)).1 he
    refine ⟨n * m, mul_ne_zero hn.ne' hm, RingHom.mem_fieldRange.mpr ⟨(a : K) ^ m, ?_⟩⟩
    rw [map_pow, hpow, mul_pow, hζ, one_mul, pow_mul]
  obtain ⟨y, hy⟩ := hL
  choose x hx using fun i ↦ hsurj (y i)
  have hxy : τ ∘ x = y := funext hx
  have hind : AlgebraicIndependent ℚ x :=
    dimension_algebraicIndependent_bot_iff.mp ((algebraicIndependent_bot_map_iff τ).mp (hxy ▸ hy))
  have htwo := hind.lift_cardinalMk_le_trdeg
  simp only [hK, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_one] at htwo
  norm_cast at htwo

/-- §12 of `notes/rational-general.md` (WP6). With independent pairs on both sides, Theorem D
gives the field isomorphism and scale on the fields themselves. -/
theorem exists_eq_degScale_comp_map_high
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃ (τ : K ≃+* L) (r : ℚ), r ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) r).comp (map (τ : K →+* L) bot_le) := by
  let : IsPerfectClosure (algebraMap K K) 1 := IsPRadical.of_id _ _
  let : IsPerfectClosure (algebraMap L L) 1 := IsPRadical.of_id _ _
  obtain ⟨τ, r, hr, h⟩ := theoremD hK hL φ hφ 1 K 1 L
  refine ⟨τ, r, hr, ?_⟩
  simpa only [Algebra.algebraMap_self, map_id, AlgHom.id_comp, AlgHom.comp_id] using h

end MilnorAlgDep.MilnorKQ
