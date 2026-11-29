module

public import MilnorAlgDep.Heights.FunctionField.IntegralDefs
public import MilnorAlgDep.Heights.Relative
public import TauCeti.FieldTheory.FunctionField.Place.Approximation

/-!
# Relative descent over finite constants

Stage II, Lemmas 6 and 13–14 of `notes/heights-function-fields.md`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti MilnorKRel

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]
variable {H : Subgroup Kˣ} {J : Subgroup Lˣ}

/-- The units of the exact finite constant field are precisely the field’s multiplicative torsion.
Stage II, Lemmas 6 and 13 of `notes/heights-function-fields.md`. -/
theorem constUnits_eq_mu [Finite k] (exK : IsIntegrallyClosedIn k K) :
    constUnits k K = Mu K := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact (Units.map (algebraMap k K : k →* K)).isOfFinOrder (isOfFinOrder_of_finite a)
  · intro a ha
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
    apply mem_constUnits.mpr
    exact isIntegrallyClosedIn_iff_forall_isAlgebraic.mp exK _
      (V.isAlgebraic_of_pow_mem hn (hpow.symm ▸ (constUnits k K).one_mem))

/-- In a one-variable function field, every unit is a ratio of principal units at two
distinct places.
Stage II, Lemma 13 of `notes/heights-function-fields.md`. -/
theorem two_place_factor (hK : IsFunctionField k K) (x : Kˣ) :
    ∃ (P W : Place k K) (a : Kˣ), P ≠ W ∧ a ∈ MilnorK.principalUnits P.valuation ∧
      a * x ∈ MilnorK.principalUnits W.valuation := by
  let := Place.infinite hK
  have hs := Place.finite_setOf_ord_ne_zero hK (x : K)
  obtain ⟨P, _⟩ := hs.exists_notMem
  obtain ⟨W, hW⟩ := (hs.insert P).exists_notMem
  have hPW : P ≠ W := fun h ↦ hW (h ▸ Set.mem_insert P _)
  have hWx : W.ord (x : K) = 0 := by
    by_contra h
    exact hW (Set.mem_insert_of_mem P h)
  have hval : W.valuation (x : K) = 1 := by
    apply (Valuation.mem_unitGroup_iff K W.valuation x).mp
    rw [← W.integers_def]
    exact (W.mem_unitGroup_iff_ord_eq_zero x).mpr hWx
  let places (i : Bool) := if i then P else W
  let targets (i : Bool) : K := if i then 1 else (x : K)⁻¹
  have hinj : Function.Injective places := by
    intro i j hij
    cases i <;> cases j <;> simp_all [places, ne_comm]
  obtain ⟨a, ha⟩ := Place.exists_forall_valuation_sub_lt_one hinj targets
  have haP : P.valuation (a - 1) < 1 := by simpa [places, targets] using ha true
  have haW : W.valuation (a - (x : K)⁻¹) < 1 := by simpa [places, targets] using ha false
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at haP
  refine ⟨P, W, Units.mk0 a ha0, hPW, MilnorK.mem_principalUnits.mpr haP, ?_⟩
  apply MilnorK.mem_principalUnits.mpr
  change W.valuation (a * (x : K) - 1) < 1
  have he : (a - (x : K)⁻¹) * (x : K) = a * (x : K) - 1 := by
    rw [sub_mul, inv_mul_cancel₀ x.ne_zero]
  rwa [← he, map_mul, hval, mul_one]

namespace Relative

/-- Reduction to a place is faithful on constants, so a constant principal unit is one. -/
private theorem const_eq_one_of_mem_principalUnits (P : Place k K) {z : Kˣ}
    (hz : z ∈ constUnits k K) (hu : z ∈ MilnorK.principalUnits P.valuation) : z = 1 := by
  obtain ⟨c, hc⟩ := mem_constUnits.mp hz
  have hred : algebraMap k P.ResidueField (c - 1) = 0 := by
    rw [P.algebraMap_residueField, P.residue_eq_zero_iff_valuation_lt_one,
      P.coe_algebraMap_constants, map_sub, map_one, hc]
    exact MilnorK.mem_principalUnits.mp hu
  have hc1 : c = 1 := sub_eq_zero.mp ((algebraMap k P.ResidueField).injective
    (hred.trans (map_zero _).symm))
  exact Units.ext (by rw [← hc, hc1, map_one, Units.val_one])

/-- For a graded automorphism of the integral Milnor ring modulo a subgroup of constant units,
trivial action modulo all constants forces the degree-one map to fix each principal-unit
class. -/
private theorem fixes_principal_units (hH : H ≤ constUnits k K)
    (φ : MilnorKRel H ≃+* MilnorKRel H) (hφ : IsGraded φ.toRingHom)
    (hid : ∀ (x y : Kˣ), degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Kˣ ⧸ H) →
      (x : PG k K) = (y : PG k K)) (P : Place k K) {x : Kˣ}
    (hx : x ∈ MilnorK.principalUnits P.valuation) :
    degOneEquiv φ hφ (x : Kˣ ⧸ H) = (x : Kˣ ⧸ H) := by
  have hunit : H ≤ P.valuation.valuationSubring.unitGroup := by
    intro z hz
    obtain ⟨c, hc⟩ := mem_constUnits.mp (hH hz)
    rw [← P.integers_def]
    exact (P.mem_unitGroup_iff_ord_eq_zero z).mpr (hc ▸ P.ord_algebraMap c)
  have ho (a b : Kˣ) (hab : degOneEquiv φ hφ (a : Kˣ ⧸ H) = (b : Kˣ ⧸ H)) :
      P.valuation.ord (b : K) = ((1 : ℤˣ) : ℤ) * P.valuation.ord (a : K) := by
    simpa only [P.ord_valuation, Units.val_one, one_mul, ordClass_mk] using
      (congrArg (ordClass P) (hid a b hab)).symm
  have hmap := tame_first_units P.valuation P.valuation P.valuation_surjective
    P.valuation_surjective hunit hunit φ hφ 1 ho
  have himg : degOneEquiv φ hφ (x : Kˣ ⧸ H) ∈ U1image P.valuation H := by
    rw [← hmap]
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨y, hy, he⟩ := himg
  -- The two principal-unit representatives have constant ratio, with residue one.
  have hratio := const_eq_one_of_mem_principalUnits P
    (QuotientGroup.eq_iff_div_mem.mp (hid x y he.symm).symm)
    ((MilnorK.principalUnits P.valuation).div_mem hy hx)
  exact he.symm.trans (congrArg (QuotientGroup.mk' H) (div_eq_one.mp hratio))

end Relative

/-- For a one-variable function field, a graded automorphism of the integral Milnor ring
modulo a subgroup of base-field units is the identity if its degree-one action is trivial
modulo all base-field units.
Stage II, Lemma 13 of `notes/heights-function-fields.md`. -/
theorem no_twist (hK : IsFunctionField k K) (hH : H ≤ constUnits k K)
    (φ : MilnorKRel H ≃+* MilnorKRel H) (hφ : IsGraded φ.toRingHom)
    (hid : ∀ (x y : Kˣ), degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Kˣ ⧸ H) →
      (x : PG k K) = (y : PG k K)) : φ = RingEquiv.refl _ := by
  refine RingEquiv.ext (RingHom.congr_fun (ringHom_ext (f := φ.toRingHom) (g := RingHom.id _) ?_))
  intro x
  obtain ⟨P, W, a, _, ha, hax⟩ := two_place_factor hK x
  have ea := Relative.fixes_principal_units hH φ hφ hid P ha
  have eax := Relative.fixes_principal_units hH φ hφ hid W hax
  rw [QuotientGroup.mk_mul, map_mul, ea, mul_right_inj] at eax
  change φ (ι H (.ofMul (x : Kˣ ⧸ H))) = ι H (.ofMul (x : Kˣ ⧸ H))
  rw [apply_ι_ofMul φ hφ, eax]

namespace Relative

/-- A field isomorphism between fields with exact finite constants sends the source constant
field into the target constant field. -/
private theorem map_mem_constants [Finite k] [Finite l] (exK : IsIntegrallyClosedIn k K)
    (exL : IsIntegrallyClosedIn l L) (σ : K ≃+* L) {x : K}
    (hx : x ∈ (algebraMap k K).range) : σ x ∈ (algebraMap l L).range := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero]
    exact (algebraMap l L).range.zero_mem
  let a := Units.mk0 x hx0
  have ha : a ∈ Mu K := constUnits_eq_mu exK ▸ mem_constUnits.mpr hx
  change ((Units.map (σ : K →* L) a : Lˣ) : L) ∈ (algebraMap l L).range
  rw [← mem_constUnits, constUnits_eq_mu exL]
  exact (Units.map (σ : K →* L)).isOfFinOrder ha

end Relative

/-- A field isomorphism restricts to an isomorphism of the exact finite constant fields.
Stage II, Lemma 14 of `notes/heights-function-fields.md`. -/
theorem field_constants [Finite k] [Finite l] (exK : IsIntegrallyClosedIn k K)
    (exL : IsIntegrallyClosedIn l L) (σ : K ≃+* L) :
    ∃ θ : k ≃+* l, ∀ a, σ (algebraMap k K a) = algebraMap l L (θ a) := by
  let ek := RingEquiv.ofLeftInverse (Function.leftInverse_invFun (algebraMap k K).injective)
  let el := RingEquiv.ofLeftInverse (Function.leftInverse_invFun (algebraMap l L).injective)
  let er := σ.restrict (algebraMap k K).range (algebraMap l L).range fun x ↦
    ⟨Relative.map_mem_constants exK exL σ, fun h ↦ by
      simpa only [σ.symm_apply_apply] using Relative.map_mem_constants exL exK σ.symm h⟩
  refine ⟨ek.trans (er.trans el.symm), fun a ↦ ?_⟩
  change (er (ek a) : L) = (el (el.symm (er (ek a))) : L)
  rw [RingEquiv.apply_symm_apply]

end MilnorAlgDep.Heights.FunctionField
