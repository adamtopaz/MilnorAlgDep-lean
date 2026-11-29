module

public import MilnorAlgDep.Kronecker.Rational.General.CharZero
public import MilnorAlgDep.Kronecker.Integral.Relative.TwoPlaces
public import MilnorAlgDep.Kronecker.Rational.Relative.SmallerBase
public import MilnorAlgDep.Kronecker.Rational.Relative.Constants
public import MilnorAlgDep.Kronecker.Rational.Relative.PencilLift
public import MilnorAlgDep.Kronecker.Rational.Relative.Glue

/-!
# Rational relative reconstruction

The graded classification under the two finiteness tests in Part B of
`notes/relative-general.md`, and the torsion classification for positive absolute
transcendence degree.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.MilnorKQ

open Kronecker.RationalRelative (UnitEquationFiniteness)

variable {K L : Type*} [Field K] [Field L]
variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

namespace Theorem

open Kronecker.RationalRelative
open Glue (exists_const_smul_of_cl_eq)
open Kronecker.RationalCurve (linearIndependent_transcendental_pair)

/-- Test the degree-one formula for an embedding on actual units. -/
private def EmbeddingFormula (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H') (f : K →+* L) (r : ℚ) : Prop :=
  ∀ x : Kˣ, degOne φ.toAlgHom (VOf.cls H (.ofMul x)) =
    r • VOf.cls H' (.ofMul (Units.map (f : K →* L) x))

/-- The inverse graded equivalence has the inverse field formula and reciprocal scalar. -/
private theorem formula_symm (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H')
    (hφ : IsGraded φ.toAlgHom) (τ : K ≃+* L) (r : ℚˣ) (h : UnitFormula φ τ (r : ℚ)) :
    UnitFormula φ.symm τ.symm (↑(r⁻¹) : ℚ) := by
  intro y
  let ψ := degOneEquiv φ hφ
  have hx := h (onUnits τ.symm y)
  have hunit : onUnits τ (onUnits τ.symm y) = y := by ext; simp
  rw [hunit] at hx
  change ψ (VOf.cls H (.ofMul (onUnits τ.symm y))) = _ at hx
  change ψ.symm (VOf.cls H' (.ofMul y)) = _
  apply smul_right_injective _ (Units.ne_zero r)
  change (r : ℚ) • ψ.symm (VOf.cls H' (.ofMul y)) =
    (r : ℚ) • ((↑(r⁻¹) : ℚ) • VOf.cls H (.ofMul (onUnits τ.symm y)))
  rw [← map_smul ψ.symm, ← hx, LinearEquiv.symm_apply_apply, smul_smul,
    Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero r), one_smul]

/-- A field of relative transcendence degree one has a transcendental parameter. -/
private theorem exists_parameter {l : Type*} [Field l] [Algebra l L]
    (dL : Algebra.trdeg l L = 1) : ∃ x : L, Transcendental l x :=
  have hne : Algebra.trdeg l L ≠ 0 := by rw [dL]; exact one_ne_zero
  (trdeg_ne_zero_iff.mp hne).transcendental

/-- The first scale base has nonzero class, since otherwise its powers cancel at every index. -/
private theorem exists_surviving_nat (l : Subfield L) [CharZero L]
    (J : Subgroup lˣ) (hJ : UnitEquationFiniteness J) :
    ∃ (p : ℕ) (hp : (p : L) ≠ 0), VOf.cls (inField L J) (.ofMul (Units.mk0 (p : L) hp)) ≠ 0 := by
  obtain ⟨p, hp, sparse⟩ := hJ.2
  have hp0 : p ≠ 0 := by omega
  refine ⟨p, Nat.cast_ne_zero.mpr hp0, ?_⟩
  intro hzero
  let a : lˣ := Units.mk0 (p : l) (Nat.cast_ne_zero.mpr hp0)
  let i := Units.map (algebraMap l L : l →* L)
  let j := Units.map (algebraMap l (AlgebraicClosure l) : l →* AlgebraicClosure l)
  have ha : i a = Units.mk0 (p : L) (Nat.cast_ne_zero.mpr hp0) := by ext; simp [i, a]
  rw [← ha, VOf.cls_eq_zero_iff_mem_sat] at hzero
  obtain ⟨m, hm, c, hc, he⟩ := hzero
  have hca : c = a ^ m := Units.map_injective (algebraMap l L).injective
    (he.trans (map_pow i a m).symm)
  have hrad : j a ∈ Rad l J := ⟨m, hm, a ^ m, hca ▸ hc, map_pow j a m⟩
  have hj : (j a : AlgebraicClosure l) = (p : AlgebraicClosure l) := by simp [j, a]
  let coeff : Fin 2 → AlgebraicClosure l := ![1, -1]
  let exponents : Fin 2 → ℕ × ℕ := ![(1, 0), (0, 0)]
  have hall (n : ℕ) : ∃ u : Fin 2 → Rad l J,
      (∑ m, coeff m * ((u m).val : AlgebraicClosure l) *
        ((p : AlgebraicClosure l) ^ (exponents m).1 *
          (1 - (p : AlgebraicClosure l)) ^ (exponents m).2) ^ n) = 0 ∧
      ∃ h : Fin 2, (∑ m ∈ Finset.univ.filter (fun m ↦ exponents m = exponents h),
        coeff m * ((u m).val : AlgebraicClosure l)) ≠ 0 := by
    let u : Fin 2 → Rad l J :=
      ![1, ⟨(j a) ^ n, (Rad l J).pow_mem hrad n⟩]
    refine ⟨u, ?_, 0, ?_⟩
    · simp [Fin.sum_univ_two, u, coeff, exponents, hj]
    · have hf : Finset.univ.filter (fun m ↦ exponents m = exponents 0) = {0} := by
        apply Finset.ext
        intro m
        rw [Finset.mem_filter, Finset.mem_singleton]
        fin_cases m <;> simp [exponents]
      simp [hf, u, coeff]
  exact Set.infinite_univ ((sparse 2 coeff exponents).subset (fun n _ ↦ hall n))

/-- Suppose `l` is relatively algebraically closed in `L`, some element of `L` is transcendental
over `l`, and `J ≤ lˣ`. An endomorphism of `L` fixing all rational unit classes modulo `inField L J`
is the identity. -/
private theorem eq_id_of_fixed_classes {l : Type*} [Field l] [Algebra l L]
    (el : IsIntegrallyClosedIn l L) (J : Subgroup lˣ) (w : L) (hw : Transcendental l w)
    (β : L →+* L)
    (hβ : ∀ x : Lˣ, VOf.cls (inField L J) (.ofMul (Units.map (β : L →* L) x)) =
      VOf.cls (inField L J) (.ofMul x)) : β = RingHom.id L := by
  have hfactor (x : L) (hx : x ≠ 0) : ∃ c : l, c ≠ 0 ∧ β x = c • x := by
    apply exists_const_smul_of_cl_eq el J ((map_ne_zero β).mpr hx) hx
    let u := Units.mk0 x hx
    change cl (inField L J) (↑(Units.map (β : L →* L) u) : L) = cl (inField L J) (u : L)
    simpa only [cl_unit] using hβ u
  have hfix (x : L) (hx : Transcendental l x) : β x = x := by
    have hx1 : x + 1 ≠ 0 := by
      intro he
      apply hx
      rw [eq_neg_of_add_eq_zero_left he]
      exact isAlgebraic_one.neg
    obtain ⟨a, _, ha⟩ := hfactor x hx.ne_zero
    obtain ⟨b, _, hb⟩ := hfactor (x + 1) hx1
    rw [map_add, map_one, ha, smul_add] at hb
    have he := Fintype.linearIndependent_iffₛ.mp (linearIndependent_transcendental_pair hx)
      (![a, 1]) (![b, b]) (by simpa [Fin.sum_univ_two] using hb)
    have hab : a = b := he 0
    have hb1 : 1 = b := he 1
    rw [ha, hab, ← hb1, one_smul]
  ext x
  change β x = x
  by_cases hx : Transcendental l x
  · exact hfix x hx
  · have hwx : Transcendental l (w + x) := fun h ↦ hw (by
      simpa using h.sub (not_not.mp hx))
    have he := hfix (w + x) hwx
    rw [map_add, hfix w hw] at he
    exact add_left_cancel he

/-- For the relatively algebraically closed target base of relative transcendence degree one
satisfying `UnitEquationFiniteness J`, a surviving rational constant determines the scale, and
fixing every relative unit class determines the field map. -/
private theorem eq_of_realizes [CharZero L] (l : Subfield L) (hl : IsIntegrallyClosedIn l L)
    (dL : Algebra.trdeg l L = 1) (J : Subgroup lˣ) (hJ : UnitEquationFiniteness J)
    (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ (inField L J))
    {τ τ' : K ≃+* L} {r r' : ℚˣ}
    (h : Realizes φ τ r) (h' : Realizes φ τ' r') : τ' = τ ∧ r' = r := by
  obtain ⟨p, hp, hpcl⟩ := exists_surviving_nat l J hJ
  let y := Units.mk0 (p : L) hp
  let x := onUnits τ.symm y
  have hτ : onUnits τ x = y := by ext; simp [x]
  have hτ' : onUnits τ' x = y := by ext; simp [x, y]
  have hr := (h'.2 x).symm.trans (h.2 x)
  rw [hτ, hτ'] at hr
  have hscale : r' = r := Units.ext (smul_left_injective ℚ hpcl hr)
  subst r'
  let β := (τ' : K →+* L).comp (τ.symm : L →+* K)
  obtain ⟨w, hw⟩ := exists_parameter dL
  have hβ : β = RingHom.id L := by
    apply eq_id_of_fixed_classes hl J w hw
    intro z
    have hz := (h'.2 (onUnits τ.symm z)).symm.trans (h.2 (onUnits τ.symm z))
    have hz' : onUnits τ (onUnits τ.symm z) = z := by ext; simp
    rw [hz'] at hz
    exact smul_right_injective _ (Units.ne_zero r) hz
  refine ⟨RingEquiv.ext fun a ↦ ?_, rfl⟩
  simpa [β] using DFunLike.congr_fun hβ (τ a)

/-- In the branch where both bases are algebraic over their generated subfields, recover a field
embedding and its unit formula. -/
private theorem exists_embedding [CharZero K] [CharZero L] (k : Subfield K) (l : Subfield L)
    (hk : IsIntegrallyClosedIn k K) (hl : IsIntegrallyClosedIn l L)
    (dK : Algebra.trdeg k K = 1) (dL : Algebra.trdeg l L = 1)
    (I : Subgroup kˣ) (J : Subgroup lˣ)
    (hI : UnitEquationFiniteness I) (hJ : UnitEquationFiniteness J)
    (ak : Algebra.IsAlgebraic (generated I) k) (al : Algebra.IsAlgebraic (generated J) l)
    (φ : MilnorKQ (inField K I) ≃ₐ[ℚ] MilnorKQ (inField L J)) (hφ : IsGraded φ.toAlgHom) :
    ∃ (f : K →+* L) (r : ℚˣ), EmbeddingFormula φ f r := by
  classical
  obtain ⟨C⟩ := correspondence k l hk hl dK dL I J hI hJ ak al φ hφ
  obtain ⟨σ, r, hr⟩ := descend I J C.α
    (relation_of_matches I J dK dL hl (degOneEquiv φ hφ) C) hJ
  let ε : ℚ := if 0 < (r : ℚ) then 1 else -1
  have hε : ε ≠ 0 := by
    dsimp [ε]
    split <;> norm_num
  have hpos : 0 < ε * (r : ℚ) := by
    dsimp [ε]
    split
    · simpa
    · rw [neg_one_mul]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt ‹¬ 0 < (r : ℚ)›) (Units.ne_zero r))
  let Φ := φ.trans (degScaleEquiv ε hε)
  have hΦhom : Φ.toAlgHom = (degScale (inField L J) ε).comp φ.toAlgHom := rfl
  have hΦ : IsGraded Φ.toAlgHom := hΦhom ▸ (isGraded_degScale ε).comp hφ
  have hΦone (v : VOf (inField K I)) : degOneEquiv Φ hΦ v = ε • degOneEquiv φ hφ v := by
    change degOne Φ.toAlgHom v = ε • degOne φ.toAlgHom v
    rw [hΦhom, degOne_comp _ hφ, degOne_degScale]
    rfl
  obtain ⟨C'⟩ := correspondence k l hk hl dK dL I J hI hJ ak al Φ hΦ
  have hc (x : kˣ) : C'.α (cl I (x : k)) = (ε * (r : ℚ)) • cl J (σ x) := by
    apply basePush_injective J (F := L)
    rw [← C'.constants, hΦone, C.constants, hr, map_smul, map_smul, smul_smul]
  obtain ⟨T, hconst, hunit, htr, ht⟩ :=
    lift_pencils dL dK hk hl I J hJ _ C' σ _ hpos hc
  obtain ⟨w, hw⟩ := exists_parameter dK
  let s := Units.mk0 (ε * (r : ℚ)) hpos.ne'
  obtain ⟨f, hf⟩ := glue_embedding I J hl w hw _ s σ T hconst hunit htr hk ht
  refine ⟨f, r, fun x ↦ ?_⟩
  apply smul_right_injective _ hε
  change ε • degOneEquiv φ hφ (VOf.cls (inField K I) (.ofMul x)) = ε • _
  rw [← hΦone, ← cl_unit, (hunit x).2, ← hf, smul_smul]
  exact congrArg ((ε * (r : ℚ)) • ·) (cl_unit _ (Units.map (f : K →* L) x))

/-- The reverse embedding is a right inverse after testing the product of the scales. -/
private theorem surjective_of_reverse [CharZero L] (l : Subfield L)
    (hl : IsIntegrallyClosedIn l L) (dL : Algebra.trdeg l L = 1)
    (J : Subgroup lˣ) (hJ : UnitEquationFiniteness J) (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ (inField L J))
    (hφ : IsGraded φ.toAlgHom) (f : K →+* L) (g : L →+* K) (r s : ℚˣ)
    (hf : EmbeddingFormula φ f r) (hg : EmbeddingFormula φ.symm g s) : Function.Surjective f := by
  let ψ := degOneEquiv φ hφ
  let β := f.comp g
  have hcomp (y : Lˣ) : VOf.cls (inField L J) (.ofMul y) =
      ((s : ℚ) * (r : ℚ)) • VOf.cls (inField L J) (.ofMul (Units.map (β : L →* L) y)) := by
    have he := congrArg ψ (hg y)
    change ψ (ψ.symm (VOf.cls (inField L J) (.ofMul y))) = _ at he
    rw [LinearEquiv.apply_symm_apply, map_smul] at he
    change _ = (s : ℚ) • degOne φ.toAlgHom (VOf.cls H (.ofMul (Units.map (g : L →* K) y))) at he
    rwa [hf, smul_smul] at he
  obtain ⟨p, hp, hpcl⟩ := exists_surviving_nat l J hJ
  let y := Units.mk0 (p : L) hp
  have hy : Units.map (β : L →* L) y = y := by ext; simp [y]
  have he := hcomp y
  rw [hy] at he
  have hs : 1 = (s : ℚ) * (r : ℚ) := smul_left_injective ℚ hpcl (by simpa only [one_smul])
  obtain ⟨w, hw⟩ := exists_parameter dL
  have hβ : β = RingHom.id L := by
    apply eq_id_of_fixed_classes hl J w hw
    intro z
    simpa only [← hs, one_smul] using (hcomp z).symm
  intro z
  exact ⟨g z, DFunLike.congr_fun hβ z⟩

end Theorem

open Kronecker.RationalRelative (generated smaller_base)
open Theorem

/-- Let two characteristic-zero fields have transcendence degree one over their respective
relatively algebraically closed bases. If the two base denominators satisfy the unit-equation
finiteness hypothesis `UnitEquationFiniteness` on their saturations in algebraic closures, every
graded rational isomorphism is realized by a unique field isomorphism transporting the ambient
saturations and a unique nonzero rational degree scale. For finite-rank denominators the deduction
of `Stable`, hence `UnitEquationFiniteness`, uses Evertse–Schlickewei–Schmidt, whose theorem is not
formalized here. See Part B of `notes/relative-general.md`. This result is outside the blueprint. -/
theorem rationalRelative [CharZero K] [CharZero L] (k : Subfield K) (l : Subfield L)
    (hk : IsIntegrallyClosedIn k K) (hl : IsIntegrallyClosedIn l L)
    (dK : Algebra.trdeg k K = 1) (dL : Algebra.trdeg l L = 1)
    (I : Subgroup kˣ) (J : Subgroup lˣ)
    (hI : UnitEquationFiniteness I) (hJ : UnitEquationFiniteness J)
    (φ : MilnorKQ (inField K I) ≃ₐ[ℚ] MilnorKQ (inField L J))
    (hφ : MilnorKQ.IsGraded φ.toAlgHom) :
    ∃! pair : (K ≃+* L) × ℚˣ, Realizes φ pair.1 pair.2 := by
  classical
  have hex : ∃ (τ : K ≃+* L) (r : ℚˣ), Realizes φ τ r := by
    by_cases al : Algebra.IsAlgebraic (generated J) l
    · by_cases ak : Algebra.IsAlgebraic (generated I) k
      · obtain ⟨f, r, hf⟩ := exists_embedding k l hk hl dK dL I J hI hJ ak al φ hφ
        obtain ⟨g, s, hg⟩ := exists_embedding l k hl hk dL dK J I hJ hI al ak φ.symm hφ.symm
        let τ := RingEquiv.ofBijective f
          ⟨f.injective, surjective_of_reverse l hl dL J hJ φ hφ f g r s hf hg⟩
        exact ⟨τ, r, realizes_of_formula φ hφ τ r hf⟩
      · obtain ⟨τ, r, h⟩ := smaller_base l k hl hk dL dK J I ak φ.symm hφ.symm
        exact ⟨τ.symm, r⁻¹, realizes_of_formula φ hφ τ.symm r⁻¹
          (formula_symm φ.symm hφ.symm τ r h.2)⟩
    · exact smaller_base k l hk hl dK dL I J al φ hφ
  obtain ⟨τ, r, h⟩ := hex
  refine ⟨(τ, r), h, fun ⟨τ', r'⟩ h' ↦ ?_⟩
  obtain ⟨hτ, hr⟩ := eq_of_realizes l hl dL J hJ φ h h'
  exact Prod.ext hτ hr

/-- Realization on actual units gives the graded algebra formula after identifying
each denominator with its saturation.
See Parts B10–B11 of `notes/relative-general.md`. Proof package G. -/
theorem saturatedSquare (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H') (hφ : MilnorKQ.IsGraded φ.toAlgHom)
    (τ : K ≃+* L) (r : ℚˣ) (h : Realizes φ τ r) :
    (MilnorKQ.satEquiv H').toAlgHom.comp φ.toAlgHom =
      (MilnorKQ.degScale (Subgroup.sat H') (r : ℚ)).comp
        ((MilnorKQ.map (τ : K →+* L) h.1.ge).comp (MilnorKQ.satEquiv H).toAlgHom) := by
  apply algHom_ext_cls
  intro x
  simp only [AlgHom.comp_apply, satEquiv_toAlgHom, hφ.apply_ι, proj_ι, VOf.proj_cls,
    map_ι, VOf.mapRingHom_cls, degScale_ι]
  rw [h.2 x, map_smul, VOf.proj_cls, map_smul]

/-- For two characteristic-zero fields of positive absolute transcendence degree and torsion
denominators, every graded rational isomorphism is realized by a unique field isomorphism
transporting the saturations and a unique nonzero rational degree scale. The absolute theorem
`existsUnique_eq_degScale_comp_map_charZero` applies via the rational projection equivalences. This
also covers the torsion case of Part B of `notes/relative-general.md`, where
`unitEquationFiniteness_of_torsion` supplies the finiteness hypothesis for the relative
transcendence-degree-one argument. -/
theorem rationalTorsion [CharZero K] [CharZero L]
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L)
    (hI : H ≤ CommGroup.torsion Kˣ) (hJ : H' ≤ CommGroup.torsion Lˣ)
    (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H') (hφ : MilnorKQ.IsGraded φ.toAlgHom) :
    ∃! pair : (K ≃+* L) × ℚˣ, Realizes φ pair.1 pair.2 := by
  have htK (x : Kˣ) (hx : x ∈ H) := exists_pow_mem_bot_of_mem_torsion (hI hx)
  have htL (y : Lˣ) (hy : y ∈ H') := exists_pow_mem_bot_of_mem_torsion (hJ hy)
  let pK := projEquiv bot_le htK
  let pL := projEquiv bot_le htL
  let Φ := (pK.trans φ).trans pL.symm
  have hΦ : IsGraded Φ.toAlgHom :=
    ((isGraded_projEquiv bot_le htL).symm).comp (hφ.comp (isGraded_projEquiv bot_le htK))
  have hc : pL.toAlgHom.comp Φ.toAlgHom = φ.toAlgHom.comp pK.toAlgHom := by
    apply AlgHom.ext
    intro x
    change pL (pL.symm (φ (pK x))) = φ (pK x)
    exact pL.apply_symm_apply _
  have hcomm (x : Kˣ) :
      VOf.proj bot_le (degOne Φ.toAlgHom (VOf.cls ⊥ (.ofMul x))) =
        degOne φ.toAlgHom (VOf.cls H (.ofMul x)) := by
    have he := congrArg (fun F ↦ degOne F (VOf.cls ⊥ (.ofMul x))) hc
    rw [degOne_comp _ hΦ, degOne_comp _ (isGraded_projEquiv bot_le htK)] at he
    simpa only [pL, pK, projEquiv_toAlgHom, LinearMap.comp_apply, degOne_proj, VOf.proj_cls]
      using he
  have hformula (τ : K ≃+* L) (r : ℚ) :
      UnitFormula φ τ r ↔ Φ.toAlgHom =
        (degScale (⊥ : Subgroup Lˣ) r).comp (map (τ : K →+* L) bot_le) := by
    constructor
    · intro h
      refine eq_degScale_comp_map hΦ (τ : K →+* L) bot_le r fun x ↦ ?_
      apply (projLinearEquiv bot_le htL).injective
      change VOf.proj bot_le _ = VOf.proj bot_le _
      rw [hcomm, map_smul, VOf.proj_cls]
      exact h x
    · intro h x
      rw [← hcomm, h, degOne_degScale_comp_map, LinearMap.smul_apply,
        VOf.mapRingHom_cls, map_smul, VOf.proj_cls]
  obtain ⟨⟨τ, r⟩, ⟨hr, h⟩, huniq⟩ := existsUnique_eq_degScale_comp_map_charZero hK hL Φ hΦ
  let u := Units.mk0 r hr
  refine ⟨(τ, u), realizes_of_formula φ hφ τ u ((hformula τ r).2 h), ?_⟩
  rintro ⟨τ', u'⟩ hu'
  have he : (τ', (u' : ℚ)) = (τ, r) :=
    huniq (τ', (u' : ℚ)) ⟨Units.ne_zero u', (hformula τ' u').1 hu'.2⟩
  have hτ : τ' = τ := congrArg Prod.fst he
  have hu : (u' : ℚ) = (u : ℚ) := congrArg Prod.snd he
  exact Prod.ext hτ (Units.ext hu)

end MilnorAlgDep.MilnorKQ

namespace MilnorAlgDep.MilnorKRel

open Kronecker.RationalRelative (UnitEquationFiniteness)

variable {K L : Type*} [Field K] [Field L]

/-- For two characteristic-zero fields of transcendence degree one over relatively algebraically
closed bases, assume `UnitEquationFiniteness` on both base denominators and two distinct normalized
target valuations trivial on the target base. Then a graded integral isomorphism comes from a unique
field isomorphism transporting the actual denominators and a unique degree sign. Relative algebraic
closedness puts the target saturation in the base units, as needed by `twoPlaceUpgrade`. The
finite-rank input to `UnitEquationFiniteness` uses the theorem of Evertse–Schlickewei–Schmidt, which
is not formalized here. -/
theorem integral_relative [CharZero K] [CharZero L] (k : Subfield K) (l : Subfield L)
    (hk : IsIntegrallyClosedIn k K) (hl : IsIntegrallyClosedIn l L)
    (dK : Algebra.trdeg k K = 1) (dL : Algebra.trdeg l L = 1)
    (I : Subgroup kˣ) (J : Subgroup lˣ)
    (hI : UnitEquationFiniteness I) (hJ : UnitEquationFiniteness J)
    (places : TwoPlaces l L)
    (φ : MilnorKRel (inField K I) ≃+* MilnorKRel (inField L J))
    (hφ : IsGraded φ.toRingHom) :
    ∃! p : {τ : K ≃+* L // (inField L J).comap (onUnits τ) = inField K I} × Bool,
      φ = if p.2 then (mapEquiv p.1.val p.1.property).trans (negDeg (inField L J))
          else mapEquiv p.1.val p.1.property := by
  obtain ⟨⟨τ, r⟩, h, hunique⟩ := MilnorKQ.rationalRelative k l hk hl dK dL I J hI hJ
    (ratAlgEquiv φ) (isGraded_ratAlgEquiv hφ)
  have hsat : Subgroup.sat (inField L J) ≤ constUnits l L := by
    intro x hx
    obtain ⟨n, hn, c, _, hc⟩ := Subgroup.mem_sat.mp hx
    have halg := V.isAlgebraic_of_pow_mem hn (show x ^ n ∈ constUnits l L from ⟨c, hc⟩)
    obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral halg.isIntegral
    exact mem_constUnits_subfield.mpr (ha ▸ a.property)
  obtain ⟨hτ, hsigned⟩ := twoPlaceUpgrade l hsat places φ hφ τ r
    (fun x ↦ (degOne_ratAlgEquiv_cls hφ x).symm.trans (h.2 x))
  obtain ⟨b, hb, hr⟩ : ∃ b : Bool,
      φ = (if b then (mapEquiv τ hτ).trans (negDeg (inField L J)) else mapEquiv τ hτ) ∧
      r = (if b then (-1 : ℚˣ) else 1) := by
    rcases hsigned with ⟨hr, he⟩ | ⟨hr, he⟩
    · exact ⟨false, he, hr⟩
    · exact ⟨true, he, hr⟩
  refine ⟨(⟨τ, hτ⟩, b), hb, ?_⟩
  rintro ⟨⟨σ, hσ⟩, c⟩ hc
  let s : ℚˣ := if c then -1 else 1
  have hformula : MilnorKQ.UnitFormula (ratAlgEquiv φ) σ s := by
    intro x
    apply MilnorKQ.ι_inj.mp
    rw [← (isGraded_ratAlgEquiv hφ).apply_ι, AlgEquiv.coe_toAlgHom, ← toMilnorKQ_ι_mk,
      ratAlgEquiv_toMilnorKQ, map_smul (MilnorKQ.ι _), hc]
    cases c <;> simp [s, mapEquiv_ι, negDeg_ι]
  have he := hunique (σ, s) (MilnorKQ.realizes_of_formula _ (isGraded_ratAlgEquiv hφ) σ s hformula)
  apply Prod.ext (Subtype.ext (congrArg Prod.fst he))
  have hsign : (s : ℚ) = (r : ℚ) := congrArg (fun p : (K ≃+* L) × ℚˣ ↦ (p.2 : ℚ)) he
  rw [hr] at hsign
  cases b <;> cases c <;> first | rfl | norm_num [s] at hsign

end MilnorAlgDep.MilnorKRel
