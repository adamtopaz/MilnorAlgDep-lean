module

public import MilnorAlgDep.Heights.Residues
public import MilnorAlgDep.Heights.TameUnits

/-!
# Descent to smaller root subgroups

Relative descent and elimination of the twist (Blueprint Lemma 13.14).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField
open MilnorKRel

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

namespace Relative

/-- The field-unit roots of unity of a number field form a finite group. -/
theorem finite_roots (F : Type*) [Field F] [NumberField F] : Finite (Mu F) := by
  let S := {a : F | IsIntegral ℤ a ∧ ∀ (f : F →+* ℂ), ‖f a‖ ≤ 1}
  let : Finite S := Set.finite_coe_iff.mpr (Embeddings.finite_of_norm_le F ℂ 1)
  refine Finite.of_injective (fun x : Mu F ↦ (⟨((x.val : Fˣ) : F), ?_⟩ : S)) ?_
  · have hx : IsOfFinOrder ((x.val : Fˣ) : F) := (Units.coeHom F).isOfFinOrder x.property
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    refine ⟨IsIntegral.of_pow hn ?_, fun f ↦ ((f.toMonoidHom.isOfFinOrder hx).norm_eq_one).le⟩
    rw [hpow]
    exact isIntegral_one
  · intro x y h
    exact Subtype.ext (Units.ext (congrArg Subtype.val h))

/-- Quotienting an abelian group by a torsion subgroup takes its torsion onto the torsion of the
quotient. -/
private theorem map_roots_mk {A : Type*} [CommGroup A] {B : Subgroup A}
    (hB : B ≤ CommGroup.torsion A) :
    (CommGroup.torsion A).map (QuotientGroup.mk' B) = CommGroup.torsion (A ⧸ B) := by
  refine le_antisymm (CommGroup.map_torsion_le _) ?_
  intro q hq
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨a, ?_, rfl⟩
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hq
  have ha : a ^ m ∈ B := (QuotientGroup.eq_one_iff (a ^ m)).mp
    (by simpa only [QuotientGroup.mk_pow] using hpow)
  obtain ⟨n, hn, hroot⟩ := isOfFinOrder_iff_pow_eq_one.mp (hB ha)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m * n, Nat.mul_pos hm hn, by rwa [pow_mul]⟩

/-- A group isomorphism between quotients by root subgroups induces an isomorphism between the
full-root quotients. -/
private def rootsQuotientEquiv (u : Kˣ ⧸ H ≃* Lˣ ⧸ H')
    (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) : G K ≃* G L :=
  (QuotientGroup.quotientQuotientEquivQuotient H (Mu K) hH).symm |>.trans
    ((QuotientGroup.congr _ _ u (by rw [map_roots_mk hH, map_roots_mk hH', u.map_torsion])).trans
      (QuotientGroup.quotientQuotientEquivQuotient H' (Mu L) hH'))

omit [NumberField K] [NumberField L] in
/-- Passing to the full-root quotients keeps the same matched representatives. -/
private theorem rootsQuotientEquiv_mk (u : Kˣ ⧸ H ≃* Lˣ ⧸ H')
    (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) {x : Kˣ} {y : Lˣ}
    (h : u (x : Kˣ ⧸ H) = (y : Lˣ ⧸ H')) :
    rootsQuotientEquiv u hH hH' (x : G K) = (y : G L) := by
  rw [rootsQuotientEquiv, MulEquiv.trans_apply, QuotientGroup.quotientQuotientEquivQuotient_symm_mk,
    MulEquiv.trans_apply, QuotientGroup.congr_mk, h,
    QuotientGroup.quotientQuotientEquivQuotient_apply_mk]

/-- The natural projection of relative Milnor rings from a root subgroup to the full root group.
-/
private def toRoots (hH : H ≤ Mu K) : MilnorKRel H →+* MilnorKRel (Mu K) :=
  MilnorKRel.map (RingHom.id K) (by simpa using hH)

omit [NumberField K] in
/-- The full-root projection sends the generator of a representative to the generator of the same
representative. -/
private theorem toRoots_ι (hH : H ≤ Mu K) (x : Kˣ) :
    toRoots hH (ι H (.ofMul (x : Kˣ ⧸ H))) = ι (Mu K) (.ofMul (x : G K)) := by
  rw [toRoots, map_ι]
  have he : Units.map (RingHom.id K : K →* K) x = x := Units.ext rfl
  rw [he]

/-- The map induced on the full-root rings by a graded isomorphism modulo root subgroups. -/
private def descend (φ : MilnorKRel H ≃+* MilnorKRel H') (hφ : IsGraded φ.toRingHom)
    (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) : MilnorKRel (Mu K) →+* MilnorKRel (Mu L) :=
  lift ((ι (Mu L)).comp (rootsQuotientEquiv (degOneEquiv φ hφ) hH hH').toAdditive.toAddMonoidHom)
    fun a b hab ↦ by
      obtain ⟨a', ha'⟩ := QuotientGroup.mk_surjective (degOneEquiv φ hφ (a : Kˣ ⧸ H))
      obtain ⟨b', hb'⟩ := QuotientGroup.mk_surjective (degOneEquiv φ hφ (b : Kˣ ⧸ H))
      have hzero : symbol H' a' b' = 0 := by
        simpa only [symbol, map_mul, apply_ι_ofMul φ hφ, ← ha', ← hb', map_zero] using
          congrArg φ (symbol_eq_zero H hab)
      have hproj := congrArg (toRoots hH') hzero
      let u := rootsQuotientEquiv (degOneEquiv φ hφ) hH hH'
      change ι (Mu L) (.ofMul (u (a : G K))) * ι (Mu L) (.ofMul (u (b : G K))) = 0
      rw [rootsQuotientEquiv_mk _ hH hH' ha'.symm, rootsQuotientEquiv_mk _ hH hH' hb'.symm]
      simpa only [symbol, map_mul, toRoots_ι, map_zero] using hproj

omit [NumberField K] [NumberField L] in
/-- The descended ring map sends generators according to the original matching of degree-one
representatives. -/
private theorem descend_ι (φ : MilnorKRel H ≃+* MilnorKRel H') (hφ : IsGraded φ.toRingHom)
    (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) {x : Kˣ} {y : Lˣ}
    (h : degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Lˣ ⧸ H')) :
    descend φ hφ hH hH' (ι (Mu K) (.ofMul (x : G K))) = ι (Mu L) (.ofMul (y : G L)) := by
  rw [descend, lift_ι]
  change ι (Mu L) (.ofMul (rootsQuotientEquiv (degOneEquiv φ hφ) hH hH' (x : G K))) = _
  rw [rootsQuotientEquiv_mk _ hH hH' h]

omit [NumberField K] [NumberField L] in
/-- The descents of a graded isomorphism and its inverse compose to the identity. -/
private theorem descend_comp_symm (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : IsGraded φ.toRingHom) (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) :
    (descend φ.symm hφ.symm hH' hH).comp (descend φ hφ hH hH') = RingHom.id _ := by
  apply ringHom_ext
  intro x
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (degOneEquiv φ hφ (x : Kˣ ⧸ H))
  have hy' : degOneEquiv φ.symm hφ.symm (y : Lˣ ⧸ H') = (x : Kˣ ⧸ H) := by
    rw [degOneEquiv_symm φ hφ, hy, MulEquiv.symm_apply_apply]
  rw [RingHom.comp_apply, descend_ι φ hφ hH hH' hy.symm, descend_ι φ.symm hφ.symm hH' hH hy',
    RingHom.id_apply]

/-- The index of a torsion subgroup in the full torsion group counts the torsion elements of the
quotient. -/
private theorem relIndex_roots {A : Type*} [CommGroup A] {B : Subgroup A}
    (hB : B ≤ CommGroup.torsion A) :
    B.relIndex (CommGroup.torsion A) = Nat.card (CommGroup.torsion (A ⧸ B)) := by
  rw [← map_roots_mk hB, ← Subgroup.relIndex_ker, QuotientGroup.ker_mk']

/-- There are two distinct finite places over primes prime to the root group order, with the
input a local unit at the second place. -/
private theorem good_pair (x : Kˣ) :
    ∃ (p q : ℕ) (v w : FinitePlace K), p.Prime ∧ q.Prime ∧ Over v p ∧ Over w q ∧
      ¬p ∣ NumberField.Units.torsionOrder K ∧ ¬q ∣ NumberField.Units.torsionOrder K ∧
      v ≠ w ∧ ordAt w x = 0 := by
  let m := NumberField.Units.torsionOrder K
  let P := {p : ℕ | p.Prime ∧ m < p}
  have hP : P.Infinite := by
    apply (Nat.infinite_setOfPred_prime.sdiff (Set.finite_Iic m)).mono
    intro p hp
    change p.Prime ∧ ¬p ≤ m at hp
    exact ⟨hp.1, lt_of_not_ge hp.2⟩
  have hndvd (p : P) : ¬p.val ∣ m :=
    fun h ↦ (not_le_of_gt p.property.2) (Nat.le_of_dvd (NumberField.Units.torsionOrder_pos K) h)
  choose v hv using fun p : P ↦ PrimePlaces.exists_over_prime (K := K) p.property.1
  have hinj : Function.Injective v := fun _ _ h ↦
    Subtype.ext (((PrimePlaces.over_iff _ _).mp (hv _)).symm.trans
      ((PrimePlaces.over_iff _ _).mp (h ▸ hv _)))
  obtain ⟨p, hp⟩ := hP.nonempty
  let p' : P := ⟨p, hp⟩
  have hS := (FinitePlace.hasFiniteMulSupport x.ne_zero).insert (v p')
  have : Infinite P := Set.infinite_coe_iff.mpr hP
  obtain ⟨q, hq⟩ := (hS.preimage hinj.injOn).exists_notMem
  have huv : v q (x : K) = 1 := by
    by_contra h
    exact hq (Set.mem_insert_of_mem _ h)
  have hval : valAt (v q) (x : K) = 1 := by
    have hn := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal (v q).maximalIdeal
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding'] at huv
    have he := NNReal.coe_injective (huv.trans NNReal.coe_one.symm)
    exact (WithZeroMulInt.toNNReal_eq_one_iff _ _ hn.ne').mp he
  exact ⟨p, q.val, v p', v q, hp.1, q.property.1, hv p', hv q, hndvd p', hndvd q,
    fun he ↦ hq (Set.mem_insert_iff.mpr (Or.inl he.symm)), by simp [ordAt, hval]⟩

/-- A graded automorphism trivial on degree one modulo all roots fixes the principal-unit classes
at any place of residue characteristic prime to the root group order. -/
private theorem fixes_principal_units (φ : MilnorKRel H ≃+* MilnorKRel H)
    (hφ : IsGraded φ.toRingHom) (hH : H ≤ Mu K)
    (h : ∀ x y : Kˣ, degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Kˣ ⧸ H) → y / x ∈ Mu K)
    {v : FinitePlace K} {p : ℕ} (hp : p.Prime) (hv : Over v p)
    (hm : ¬p ∣ NumberField.Units.torsionOrder K)
    {x : Kˣ} (hx : x ∈ MilnorK.principalUnits (valAt v)) :
    degOneEquiv φ hφ (x : Kˣ ⧸ H) = (x : Kˣ ⧸ H) := by
  have hunit : H ≤ (valAt v).valuationSubring.unitGroup := fun z hz ↦
    (Valuation.mem_unitGroup_iff K (valAt v) z).mpr
      (MilnorK.valuation_eq_one_of_isOfFinOrder (valAt v) (hH hz))
  have ho (a b : Kˣ) (hab : degOneEquiv φ hφ (a : Kˣ ⧸ H) = (b : Kˣ ⧸ H)) :
      (valAt v).ord (b : K) = ((1 : ℤˣ) : ℤ) * (valAt v).ord (a : K) := by
    have he : valAt v (b : K) = valAt v (a : K) := by
      rw [← div_mul_cancel b a, Units.val_mul, map_mul,
        MilnorK.valuation_eq_one_of_isOfFinOrder (valAt v) (h a b hab), one_mul]
    simp [Valuation.ord_def, he]
  have hsurj := v.maximalIdeal.valuation_surjective (K := K)
  have hmap := tame_first_units (valAt v) (valAt v) hsurj hsurj hunit hunit φ hφ 1 ho
  have himg : degOneEquiv φ hφ (x : Kˣ ⧸ H) ∈ U1image (valAt v) H := by
    rw [← hmap]
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨y, hy, he⟩ := himg
  have hyx := faithful_roots v hp hv hm (y / x) (h x y he.symm)
    ((MilnorK.principalUnits (valAt v)).div_mem hy hx)
  exact he.symm.trans (congrArg (QuotientGroup.mk' H) (div_eq_one.mp hyx))

end Relative

omit [NumberField K] [NumberField L] in
open Relative in
/-- A graded isomorphism modulo root subgroups descends to the full-root quotients with the same
action on representatives. Part of Blueprint Lemma 13.14. -/
theorem quotient_roots (φ : MilnorKRel H ≃+* MilnorKRel H') (hφ : IsGraded φ.toRingHom)
    (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) :
    ∃ (f : MilnorKRel (Mu K) ≃+* MilnorKRel (Mu L)) (hf : IsGraded f.toRingHom),
      ∀ (x : Kˣ) (y : Lˣ), degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Lˣ ⧸ H') →
        degOneEquiv f hf (x : G K) = (y : G L) := by
  let f := RingEquiv.ofRingHom (descend φ hφ hH hH') (descend φ.symm hφ.symm hH' hH)
    (descend_comp_symm φ.symm hφ.symm hH' hH) (descend_comp_symm φ hφ hH hH')
  have hf : IsGraded f.toRingHom := by
    apply isGraded_of_mem_grade_one
    intro a
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective a.toMul
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (degOneEquiv φ hφ (x : Kˣ ⧸ H))
    change f.toRingHom (ι (Mu K) (.ofMul a.toMul)) ∈ grade (Mu L) 1
    rw [← hx]
    change descend φ hφ hH hH' (ι (Mu K) (.ofMul (x : G K))) ∈ grade (Mu L) 1
    rw [descend_ι φ hφ hH hH' hy.symm]
    exact ι_mem_grade_one _
  exact ⟨f, hf, fun _ _ h ↦ degOneEquiv_eq_of_apply_ι f hf (descend_ι φ hφ hH hH' h)⟩

variable {J : Subgroup Lˣ} in
omit [NumberField K] [NumberField L] in
open Relative in
/-- In a finite root group, isomorphisms of the ambient fields and the unit quotients force
the root subgroups to correspond. Stage II, Lemma 13 of `notes/heights-function-fields.md`
(FF7) and Blueprint Lemma 13.14. -/
theorem subgroups_match_finite [Finite (Mu L)] (σ : K ≃+* L) (u : Kˣ ⧸ H ≃* Lˣ ⧸ J)
    (hH : H ≤ Mu K) (hJ : J ≤ Mu L) : J.comap (Units.map (σ : K →* L)) = H := by
  let e := Units.mapEquiv σ.toMulEquiv
  have he : Mu L = (Mu K).map e := e.map_torsion.symm
  let : IsCyclic (Mu L) := isCyclic_subgroup_units _
  have hi : (H.map e).relIndex (Mu L) = J.relIndex (Mu L) := by
    calc
      _ = H.relIndex (Mu K) := by
        rw [he]
        exact Subgroup.relIndex_map_map_of_injective H (Mu K)
          (f := e.toMonoidHom) e.injective
      _ = Nat.card (CommGroup.torsion (Kˣ ⧸ H)) := relIndex_roots hH
      _ = Nat.card (CommGroup.torsion (Lˣ ⧸ J)) :=
        Nat.card_congr ((CommGroup.torsion (Kˣ ⧸ H)).equivMapOfInjective
          u.toMonoidHom u.injective |>.trans (MulEquiv.subgroupCongr u.map_torsion)).toEquiv
      _ = _ := (relIndex_roots hJ).symm
  have hle : H.map e ≤ Mu L := he ▸ Subgroup.map_mono hH
  have heq : (H.map e).subgroupOf (Mu L) = J.subgroupOf (Mu L) :=
    IsCyclic.subgroup_eq_iff_index_eq.mpr hi
  have hm : H.map e = J := by
    simpa only [Subgroup.map_subgroupOf_eq_of_le hle, Subgroup.map_subgroupOf_eq_of_le hJ] using
      congrArg (Subgroup.map (Mu L).subtype) heq
  change J.comap e.toMonoidHom = H
  rw [← hm]
  exact Subgroup.comap_map_eq_self_of_injective e.injective H

omit [NumberField K] in
open Relative in
/-- Given a field isomorphism and an isomorphism of degree-one quotient groups, the field
isomorphism identifies the root subgroups. Part of Blueprint Lemma 13.14. -/
theorem subgroups_match (τ : K ≃+* L) (u : Kˣ ⧸ H ≃* Lˣ ⧸ H')
    (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) : H'.comap (Units.map (τ : K →* L)) = H := by
  let : Finite (Mu L) := finite_roots L
  exact subgroups_match_finite τ u hH hH'

open Relative in
/-- A graded automorphism modulo a root subgroup is the identity if its degree-one action is the
identity modulo all roots. Part of Blueprint Lemma 13.14. -/
theorem relative_no_twist (φ : MilnorKRel H ≃+* MilnorKRel H)
    (hφ : IsGraded φ.toRingHom) (hH : H ≤ Mu K)
    (h : ∀ x y : Kˣ, degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Kˣ ⧸ H) → y / x ∈ Mu K) :
    φ = RingEquiv.refl _ := by
  refine RingEquiv.ext (RingHom.congr_fun (ringHom_ext (f := φ.toRingHom) (g := RingHom.id _) ?_))
  intro x
  obtain ⟨p, q, v, w, hp, hq, hv, hw, hpm, hqm, hvw, hx⟩ := good_pair x
  obtain ⟨a, ha, hax⟩ := two_prime_CRT x hvw hx
  have ea := fixes_principal_units φ hφ hH h hp hv hpm ha
  have eax := fixes_principal_units φ hφ hH h hq hw hqm hax
  rw [QuotientGroup.mk_mul, map_mul, ea, mul_right_inj] at eax
  change φ (ι H (.ofMul (x : Kˣ ⧸ H))) = ι H (.ofMul (x : Kˣ ⧸ H))
  rw [apply_ι_ofMul φ hφ, eax]

end MilnorAlgDep.Heights
