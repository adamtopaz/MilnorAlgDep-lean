module

public import MilnorAlgDep.Kronecker.Integral.Relative.NoTwist
public import MilnorAlgDep.Kronecker.Rational.CurveTheorem
public import MilnorAlgDep.Milnor.Integral.Relative.TheoremD

/-!
# Integral reconstruction of curves modulo roots of unity

Blueprint Theorem 11.18 extends Theorem 9.3 to integral Milnor rings modulo torsion subgroups
over constants algebraic over `ℚ`. Rational reconstruction recovers a field isomorphism and a
rational scale. A place gives a non-divisible integral lattice, forcing the scale to be a sign.
The relative tame symbol removes the remaining torsion twist before the two subgroups are
identified.
-/

@[expose] public section

namespace MilnorAlgDep.MilnorKRel

open TauCeti WithZero VOf

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L] [Algebra k K] [Algebra l L]
variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

private theorem exists_forall_cls_ne_nsmul_of_place (P : Place l L)
    (hH' : H' ≤ CommGroup.torsion Lˣ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ y : Lˣ, ∀ z : Lˣ, cls H' (.ofMul y) ≠ p • cls H' (.ofMul z) := by
  let v : Additive Lˣ →+ ℤ :=
    AddMonoidHom.mk' (fun x ↦ P.valuation.ord (x.toMul : L)) fun x y ↦
      P.valuation.ord_units_mul x.toMul y.toMul
  refine exists_forall_cls_ne_nsmul_of_surjective v (fun n ↦ ?_) (fun c hc ↦ ?_) hp
  · obtain ⟨x, hx⟩ := P.valuation_surjective (exp (-n))
    have hx0 : x ≠ 0 := by
      intro he
      rw [he, map_zero] at hx
      exact exp_ne_zero hx.symm
    exact ⟨.ofMul (Units.mk0 x hx0), by simp [v, Valuation.ord_def, hx]⟩
  · simp [v, Valuation.ord_def, MilnorK.valuation_eq_one_of_isOfFinOrder _ (hH' hc)]

private theorem eq_mapEquiv_of_ofQuot_eq (hL : IsFunctionField l L)
    (hH' : H' ≤ CommGroup.torsion Lˣ) {φ : MilnorKRel H ≃+* MilnorKRel H'}
    (hφ : IsGraded (φ : MilnorKRel H →+* MilnorKRel H')) (τ : K ≃+* L)
    (hτ : ∀ x : Kˣ, ofQuot H' (.ofMul (degOneEquiv φ hφ x)) =
      cls H' (.ofMul (Units.map ((τ : K →+* L) : K →* L) x))) :
    ∃ h : H'.comap (Units.map ((τ : K →+* L) : K →* L)) = H, φ = mapEquiv τ h := by
  let e : Kˣ ≃* Lˣ := Units.mapEquiv τ.toMulEquiv
  let ψ : Lˣ →* Lˣ ⧸ H' :=
    (degOneEquiv φ hφ).toMonoidHom.comp ((QuotientGroup.mk' H).comp e.symm.toMonoidHom)
  have hψ (x : Kˣ) : ψ (e x) = degOneEquiv φ hφ x := by
    change degOneEquiv φ hφ (e.symm (e x) : Kˣ ⧸ H) = _
    rw [e.symm_apply_apply]
  have hst : IsSteinberg ψ := by
    intro a b hab
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    change τ (x : K) + τ (y : K) = 1 at hab
    have hxy : (x : K) + y = 1 := τ.injective (by
      simpa only [map_add, map_one] using hab)
    rw [hψ, hψ, ← apply_ι_ofMul φ hφ, ← apply_ι_ofMul φ hφ, ← map_mul,
      ι_mul_ι_eq_zero H hxy, map_zero]
  have hfin (a b : Lˣ) (hb : (b : Lˣ ⧸ H') = ψ a) : IsOfFinOrder (b / a) := by
    obtain ⟨x, rfl⟩ := e.surjective a
    rw [hψ] at hb
    have hcls := hτ x
    rw [← hb, ofQuot_mk] at hcls
    have hzero : cls H' (.ofMul (b / e x)) = 0 := by
      rw [cls_div, sub_eq_zero]
      exact hcls
    obtain ⟨n, hn, hbn⟩ := (cls_eq_zero_iff (b / e x)).1 hzero
    obtain ⟨m, hm, hbm⟩ := isOfFinOrder_iff_pow_eq_one.1 (hH' hbn)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n * m, Nat.mul_pos hn hm, by rw [pow_mul, hbm]⟩
  have heq := eq_mk_of_isSteinberg_functionField hL hH' hfin hst
  have hdeg (x : Kˣ) : degOneEquiv φ hφ x = (e x : Lˣ ⧸ H') := by
    rw [← hψ, heq]
    rfl
  have hcomap : H'.comap (Units.map ((τ : K →+* L) : K →* L)) = H := by
    ext x
    change e x ∈ H' ↔ x ∈ H
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.eq_one_iff, ← hdeg, map_eq_one_iff _
      (degOneEquiv φ hφ).injective]
  exact ⟨hcomap, eq_mapEquiv_of_apply_ι hcomap fun x ↦ by
    rw [apply_ι_ofMul φ hφ, hdeg]
    rfl⟩

private theorem pow_mem_bot_of_le_torsion {F : Type*} [Field F] {G : Subgroup Fˣ}
    (hG : G ≤ CommGroup.torsion Fˣ) :
    ∀ a ∈ G, ∃ n : ℕ, 0 < n ∧ a ^ n ∈ (⊥ : Subgroup Fˣ) :=
  fun _ ha ↦ MilnorKQ.exists_pow_mem_bot_of_mem_torsion (hG ha)

private theorem exists_ofQuot_eq_smul_functionField
    [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (hH : H ≤ CommGroup.torsion Kˣ) (hH' : H' ≤ CommGroup.torsion Lˣ)
    (φ : MilnorKRel H ≃+* MilnorKRel H') (hφ : IsGraded (φ : MilnorKRel H →+* MilnorKRel H')) :
    ∃ (τ : K ≃+* L) (r : ℚ), ∀ x : Kˣ, ofQuot H' (.ofMul (degOneEquiv φ hφ x)) =
      r • cls H' (.ofMul (Units.map ((τ : K →+* L) : K →* L) x)) := by
  set P₀ := MilnorKQ.projEquiv bot_le (pow_mem_bot_of_le_torsion hH) with hP₀
  set P₁ := MilnorKQ.projEquiv bot_le (pow_mem_bot_of_le_torsion hH') with hP₁
  let Φ := (P₀.trans (ratAlgEquiv φ)).trans P₁.symm
  have hΦ : MilnorKQ.IsGraded Φ.toAlgHom := by
    change MilnorKQ.IsGraded (P₁.symm.toAlgHom.comp ((ratAlgEquiv φ).toAlgHom.comp P₀.toAlgHom))
    exact (MilnorKQ.isGraded_projEquiv_symm bot_le (pow_mem_bot_of_le_torsion hH')).comp
      ((isGraded_ratAlgEquiv hφ).comp
        (MilnorKQ.isGraded_projEquiv bot_le (pow_mem_bot_of_le_torsion hH)))
  obtain ⟨τ, r, _, hr⟩ := MilnorKQ.exists_eq_degScale_comp_map_functionField' hK hL Φ hΦ
  refine ⟨τ, r, fun x ↦ ?_⟩
  set gen : MilnorKQ (⊥ : Subgroup Kˣ) := MilnorKQ.ι ⊥ (cls ⊥ (.ofMul x)) with hgen_def
  have hgen : P₁ (Φ gen) = MilnorKQ.ι H' (ofQuot H' (.ofMul (degOneEquiv φ hφ x))) := by
    change P₁ (P₁.symm (ratAlgEquiv φ (P₀ gen))) = _
    rw [AlgEquiv.apply_symm_apply, hgen_def, hP₀, MilnorKQ.projEquiv_apply, MilnorKQ.proj_ι,
      proj_cls, ← toMilnorKQ_ι_mk, ratAlgEquiv_toMilnorKQ, apply_ι_ofMul φ hφ, toMilnorKQ_ι]
  have he := AlgHom.congr_fun hr gen
  rw [AlgEquiv.coe_toAlgHom, AlgHom.comp_apply, hgen_def, MilnorKQ.map_ι, mapRingHom_cls,
    MilnorKQ.degScale_ι] at he
  rw [← MilnorKQ.ι_inj, ← hgen, he, map_smul, hP₁, MilnorKQ.projEquiv_apply, MilnorKQ.proj_ι,
    proj_cls, map_smul]

/-- **Blueprint Theorem 11.18, existence.** Over constants algebraic over `ℚ`, a graded integral
Milnor ring isomorphism modulo torsion
subgroups of the units of one-variable function fields is induced by a field isomorphism
carrying one subgroup to the other, possibly followed by multiplication by `(-1)^n` in degree
`n`. -/
theorem exists_eq_mapEquiv_functionField_of_torsion
    [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (hH : H ≤ CommGroup.torsion Kˣ) (hH' : H' ≤ CommGroup.torsion Lˣ)
    (φ : MilnorKRel H ≃+* MilnorKRel H') (hφ : IsGraded (φ : MilnorKRel H →+* MilnorKRel H')) :
    ∃ (τ : K ≃+* L) (h : H'.comap (Units.map ((τ : K →+* L) : K →* L)) = H),
      φ = mapEquiv τ h ∨ φ = (mapEquiv τ h).trans (negDeg H') := by
  obtain ⟨τ, r, hcls⟩ := exists_ofQuot_eq_smul_functionField hK hL hH hH' φ hφ
  obtain ⟨t, ht⟩ := hL.exists_transcendental
  obtain ⟨P, _⟩ := Place.exists_ord_pos hL ht
  have hrs := eq_one_or_eq_neg_one_of_ofQuot_eq_smul (degOneEquiv φ hφ).surjective τ.surjective
    hcls (fun _ hp ↦ exists_forall_cls_ne_nsmul_of_place P hH' hp.two_le)
  rcases hrs with rfl | rfl
  · obtain ⟨h, he⟩ := eq_mapEquiv_of_ofQuot_eq hL hH' hφ τ (by simpa only [one_smul] using hcls)
    exact ⟨τ, h, Or.inl he⟩
  · let φ' := φ.trans (negDeg H')
    have hφ' := isGraded_trans_negDeg hφ
    have hdeg (x : Kˣ) : degOneEquiv φ' hφ' x = (degOneEquiv φ hφ x)⁻¹ := by
      apply degOneEquiv_eq_of_apply_ι φ' hφ'
      rw [RingEquiv.trans_apply, apply_ι_ofMul φ hφ, negDeg_ι, ofMul_inv, map_neg]
    have hcls' (x : Kˣ) : ofQuot H' (.ofMul (degOneEquiv φ' hφ' x)) =
        cls H' (.ofMul (Units.map ((τ : K →+* L) : K →* L) x)) := by
      rw [hdeg, ofMul_inv, map_neg, hcls, neg_one_smul, neg_neg]
    obtain ⟨h, he⟩ := eq_mapEquiv_of_ofQuot_eq hL hH' hφ' τ hcls'
    refine ⟨τ, h, Or.inr ?_⟩
    calc
      φ = φ'.trans (negDeg H') := by
        ext x
        exact (RingHom.congr_fun (negDegHom_comp_negDegHom (H := H')) (φ x)).symm
      _ = (mapEquiv τ h).trans (negDeg H') :=
        congrArg (fun e : MilnorKRel H ≃+* MilnorKRel H' ↦ e.trans (negDeg H')) he

private theorem torsion_mem_algebraicClosure (hH' : H' ≤ CommGroup.torsion Lˣ) :
    ∀ c ∈ H', (c : L) ∈ (algebraicClosure l L).toSubfield := by
  intro c hc
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.1 (hH' hc)
  rw [IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
  apply IsAlgebraic.of_pow hn
  rw [← Units.val_pow_eq_pow_val, he, Units.val_one]
  exact isAlgebraic_one

/-- **Blueprint Theorem 11.18, uniqueness of the field isomorphism and sign.** Under the
hypotheses of `exists_eq_mapEquiv_functionField_of_torsion`, the graded ring isomorphism
determines the field isomorphism and the sign. A sign of `true` applies `negDeg`, and a
sign of `false` leaves the induced map as it is. -/
theorem existsUnique_eq_mapEquiv_functionField_of_torsion
    [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (hH : H ≤ CommGroup.torsion Kˣ) (hH' : H' ≤ CommGroup.torsion Lˣ)
    (φ : MilnorKRel H ≃+* MilnorKRel H') (hφ : IsGraded (φ : MilnorKRel H →+* MilnorKRel H')) :
    ∃! p : {τ : K ≃+* L // H'.comap (Units.map ((τ : K →+* L) : K →* L)) = H} × Bool,
      φ = if p.2 then (mapEquiv p.1.val p.1.property).trans (negDeg H')
        else mapEquiv p.1.val p.1.property := by
  obtain ⟨t, ht⟩ := hL.algebraicClosure.exists_transcendental
  let F := (algebraicClosure l L).toSubfield
  have hconst : ∀ c ∈ H', (c : L) ∈ F := torsion_mem_algebraicClosure (l := l) hH'
  have htr (σ : K ≃+* L) : ∃ x : K, Transcendental F (σ x) :=
    ⟨σ.symm t, by rw [σ.apply_symm_apply]; exact ht⟩
  have hnot (σ : K ≃+* L) : ∃ x : K, σ x ∉ F :=
    ⟨σ.symm t, by
      rw [σ.apply_symm_apply]
      exact fun hm ↦ ht (isAlgebraic_algebraMap (⟨t, hm⟩ : F))⟩
  obtain ⟨τ, h, he | he⟩ := exists_eq_mapEquiv_functionField_of_torsion hK hL hH hH' φ hφ
  · refine ⟨(⟨τ, h⟩, false), he, ?_⟩
    rintro ⟨⟨σ, hσ⟩, b⟩ hb
    cases b
    · have e : mapEquiv τ h = mapEquiv σ hσ := he.symm.trans hb
      cases eq_of_mapEquiv_eq hconst (hnot σ) e
      rfl
    · exact False.elim (mapEquiv_ne_trans_negDeg hconst h hσ (htr σ) (he.symm.trans hb))
  · refine ⟨(⟨τ, h⟩, true), he, ?_⟩
    rintro ⟨⟨σ, hσ⟩, b⟩ hb
    cases b
    · exact False.elim (mapEquiv_ne_trans_negDeg hconst hσ h (htr τ) (hb.symm.trans he))
    · have e : (mapEquiv τ h).trans (negDeg H') = (mapEquiv σ hσ).trans (negDeg H') :=
        he.symm.trans hb
      cases eq_of_mapEquiv_eq hconst (hnot σ) (mapEquiv_eq_of_trans_negDeg_eq e)
      rfl

/-- **Blueprint Theorem 11.18, quotient by all roots of unity.** For two function fields of one
variable over constants algebraic over `ℚ`, every graded isomorphism of the integral Milnor
rings modulo all roots of unity determines a unique inducing field isomorphism and sign, with
`true` denoting the negative sign. -/
theorem existsUnique_eq_mapEquiv_functionField_mod_torsion
    [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (φ : MilnorKRel (CommGroup.torsion Kˣ) ≃+* MilnorKRel (CommGroup.torsion Lˣ))
    (hφ : IsGraded
      (φ : MilnorKRel (CommGroup.torsion Kˣ) →+* MilnorKRel (CommGroup.torsion Lˣ))) :
    ∃! p : (K ≃+* L) × Bool,
      φ = if p.2 then
        (mapEquiv p.1 (comap_torsion_units_map (p.1 : K →+* L))).trans
          (negDeg (CommGroup.torsion Lˣ))
        else mapEquiv p.1 (comap_torsion_units_map (p.1 : K →+* L)) := by
  obtain ⟨⟨⟨τ, _⟩, b⟩, hb, hu⟩ :=
    existsUnique_eq_mapEquiv_functionField_of_torsion hK hL le_rfl le_rfl φ hφ
  refine ⟨(τ, b), hb, ?_⟩
  rintro ⟨σ, c⟩ hc
  exact congrArg (fun p ↦ (p.1.val, p.2)) (hu (⟨σ, comap_torsion_units_map (σ : K →+* L)⟩, c) hc)

end MilnorAlgDep.MilnorKRel
