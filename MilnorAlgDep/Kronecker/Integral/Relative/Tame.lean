module

public import MilnorAlgDep.Kronecker.Integral.Milnor
public import MilnorAlgDep.Milnor.Integral.Relative.Defs

/-!
# Tame symbols modulo a subgroup of valuation units

The integral tame symbol of Blueprint Lemma 9.6 (a) descends to `MilnorKRel H` if the valuation
is trivial on `H`. Its values are residue units modulo the image of `H`. Pairing with an element
of `H` in either slot gives a power of its residue, so the pairing descends in both slots.
-/

@[expose] public section

namespace MilnorAlgDep.MilnorKRel

open WithZero

variable {L : Type*} [Field L] (v : Valuation L ℤᵐ⁰) (H : Subgroup Lˣ)

/-- The image of the valuation units of `H` in the residue field units. -/
noncomputable def residueSubgroup : Subgroup (IsLocalRing.ResidueField v.valuationSubring)ˣ :=
  (H.comap v.valuationSubring.unitGroup.subtype).map v.valuationSubring.unitGroupToResidueFieldUnits

variable {v H}

private theorem tameSymbol_mem_residueSubgroup_right
    (hH : H ≤ v.valuationSubring.unitGroup) (a : Lˣ) {b : Lˣ} (hb : b ∈ H) :
    v.tameSymbol a b ∈ residueSubgroup v H := by
  let u : v.valuationSubring.unitGroup := ⟨b, hH hb⟩
  have hu : v.valuationSubring.unitGroupToResidueFieldUnits u ∈ residueSubgroup v H :=
    Subgroup.mem_map_of_mem _ hb
  change v.tameSymbol a u ∈ residueSubgroup v H
  rw [v.tameSymbol_coe_right]
  exact (residueSubgroup v H).zpow_mem hu _

variable (v H)

private noncomputable def tamePairingRight (hH : H ≤ v.valuationSubring.unitGroup)
    (a : Additive Lˣ) :
    Additive (Lˣ ⧸ H) →+ Additive ((IsLocalRing.ResidueField v.valuationSubring)ˣ ⧸
      residueSubgroup v H) :=
  quotLift H ((MonoidHom.toAdditiveLeft (QuotientGroup.mk' (residueSubgroup v H))).comp
    (MilnorK.tamePairing v a)) (fun _ hb ↦
      congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).2
        (tameSymbol_mem_residueSubgroup_right hH a.toMul hb)))

private theorem tamePairingRight_mk (hH : H ≤ v.valuationSubring.unitGroup)
    (a : Additive Lˣ) (b : Lˣ) :
    tamePairingRight v H hH a (.ofMul (b : Lˣ ⧸ H)) =
      (MonoidHom.toAdditiveLeft (QuotientGroup.mk' (residueSubgroup v H)))
        (MilnorK.tamePairing v a (.ofMul b)) :=
  rfl

private noncomputable def tamePairing (hH : H ≤ v.valuationSubring.unitGroup) :
    Additive (Lˣ ⧸ H) →+ Additive (Lˣ ⧸ H) →+
      Additive ((IsLocalRing.ResidueField v.valuationSubring)ˣ ⧸ residueSubgroup v H) :=
  quotLift H (AddMonoidHom.mk' (tamePairingRight v H hH) fun a b ↦
    AddMonoidHom.ext fun q ↦ by
      obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective (s := H) q.toMul
      have hq : q = .ofMul (c : Lˣ ⧸ H) := hc.symm
      subst q
      change tamePairingRight v H hH (a + b) (.ofMul (c : Lˣ ⧸ H)) =
        tamePairingRight v H hH a (.ofMul (c : Lˣ ⧸ H)) +
          tamePairingRight v H hH b (.ofMul (c : Lˣ ⧸ H))
      simp only [tamePairingRight_mk, map_add, AddMonoidHom.add_apply]) (fun a ha ↦
    AddMonoidHom.ext fun q ↦ by
      obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (s := H) q.toMul
      have hq : q = .ofMul (b : Lˣ ⧸ H) := hb.symm
      subst q
      change Additive.ofMul (v.tameSymbol a b : _ ⧸ residueSubgroup v H) = 0
      refine congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).2 ?_)
      rw [v.tameSymbol_swap b a]
      exact (residueSubgroup v H).inv_mem (tameSymbol_mem_residueSubgroup_right hH b ha))

private theorem tamePairing_mk (hH : H ≤ v.valuationSubring.unitGroup) (a b : Lˣ) :
    tamePairing v H hH (.ofMul (a : Lˣ ⧸ H)) (.ofMul (b : Lˣ ⧸ H)) =
      .ofMul (v.tameSymbol a b : _ ⧸ residueSubgroup v H) :=
  rfl

private abbrev TameModule :=
  ℤ × Additive (Lˣ ⧸ H) ×
    Additive ((IsLocalRing.ResidueField v.valuationSubring)ˣ ⧸ residueSubgroup v H)

private noncomputable def tameOp (hH : H ≤ v.valuationSubring.unitGroup)
    (a : Additive (Lˣ ⧸ H)) : AddMonoid.End (TameModule v H) where
  toFun x := (0, x.fst • a, tamePairing v H hH a x.snd.fst)
  map_zero' := by simp
  map_add' x y := by simp [add_smul]

private theorem tameOp_apply (hH : H ≤ v.valuationSubring.unitGroup)
    (a : Additive (Lˣ ⧸ H)) (x : TameModule v H) :
    tameOp v H hH a x = (0, x.fst • a, tamePairing v H hH a x.snd.fst) :=
  rfl

private noncomputable def tameOpHom (hH : H ≤ v.valuationSubring.unitGroup) :
    Additive (Lˣ ⧸ H) →+ AddMonoid.End (TameModule v H) :=
  AddMonoidHom.mk' (tameOp v H hH) fun a b ↦ AddMonoidHom.ext fun x ↦ by
    change tameOp v H hH (a + b) x = tameOp v H hH a x + tameOp v H hH b x
    simp [tameOp_apply, smul_add]

/-- As in the absolute case, the relative ring acts on the three factors in degrees zero, one
and two. The last factor carries the tame symbol modulo the residues of `H`. -/
private noncomputable def tameRep (hH : H ≤ v.valuationSubring.unitGroup) :
    MilnorKRel H →+* AddMonoid.End (TameModule v H) :=
  lift (tameOpHom v H hH) fun a b hab ↦ AddMonoidHom.ext fun x ↦ by
    change tameOp v H hH (.ofMul (a : Lˣ ⧸ H)) (tameOp v H hH (.ofMul (b : Lˣ ⧸ H)) x) = 0
    simp [tameOp_apply, tamePairing_mk, v.tameSymbol_of_add_eq_one hab]

private theorem tameRep_ι (hH : H ≤ v.valuationSubring.unitGroup) (a : Additive (Lˣ ⧸ H)) :
    tameRep v H hH (ι H a) = tameOp v H hH a :=
  lift_ι _ _ a

/-- The integral tame symbol on `MilnorKRel H`, with values in the residue units modulo the image
of `H`. -/
@[no_expose]
noncomputable def tameSymbol (hH : H ≤ v.valuationSubring.unitGroup) :
    MilnorKRel H →+ Additive ((IsLocalRing.ResidueField v.valuationSubring)ˣ ⧸ residueSubgroup v H)
    where
  toFun x := (tameRep v H hH x (1, 0, 0)).snd.snd
  map_zero' := by simp
  map_add' x y := by rw [map_add]; rfl

/-- On a symbol the relative tame symbol is the ordinary tame symbol modulo the image of `H`. -/
theorem tameSymbol_symbol (hH : H ≤ v.valuationSubring.unitGroup) (a b : Lˣ) :
    tameSymbol v H hH (symbol H a b) =
      .ofMul (v.tameSymbol a b : _ ⧸ residueSubgroup v H) := by
  simp [tameSymbol, symbol, tameRep_ι, tameOp_apply, tamePairing_mk]

/-- If a symbol vanishes in the relative ring, its tame symbol belongs to the image of `H`. -/
theorem tameSymbol_mem_of_symbol_eq_zero (hH : H ≤ v.valuationSubring.unitGroup) {a b : Lˣ}
    (h : symbol H a b = 0) : v.tameSymbol a b ∈ residueSubgroup v H := by
  have he := tameSymbol_symbol v H hH a b
  rw [h, map_zero] at he
  exact (QuotientGroup.eq_one_iff _).1 (Additive.ofMul.injective he.symm)

end MilnorAlgDep.MilnorKRel
