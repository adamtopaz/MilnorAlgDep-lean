module

public import MilnorAlgDep.Milnor.General.Saturation

/-!
# Unit formulas for relative reconstruction

Shared unit maps and the realization predicate for Parts A–C of `notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep

variable {K L : Type*} [Field K] [Field L]

/-- The homomorphism on units induced by a field isomorphism. Parts A–C of
`notes/relative-general.md` test the reconstructed formula on these actual units. -/
abbrev onUnits (τ : K ≃+* L) := Units.map ((τ : K →+* L) : K →* L)

/-- The image of a subgroup of base-field units under the algebra map. Parts A and B
of `notes/relative-general.md` use it for denominators in ambient and residue fields. -/
abbrev inField {k : Type*} [Field k] (F : Type*) [Field F] [Algebra k F]
    (J : Subgroup kˣ) := J.map (Units.map (algebraMap k F : k →* F))

namespace MilnorKQ

variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

/-- The rational degree-one formula tested on actual field units. It makes sense even
before subgroup transport, as in Parts A and B of `notes/relative-general.md`. -/
def UnitFormula (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H') (τ : K ≃+* L) (r : ℚ) : Prop :=
  ∀ x : Kˣ, MilnorKQ.degOne φ.toAlgHom (VOf.cls H (.ofMul x)) =
    r • VOf.cls H' (.ofMul (onUnits τ x))

/-- The rational unit formula with nonzero scale and exact transport of subgroup
saturations under the field isomorphism. See Part B of `notes/relative-general.md`. -/
def Realizes (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H') (τ : K ≃+* L) (r : ℚˣ) : Prop :=
  (Subgroup.sat H').comap (onUnits τ) = Subgroup.sat H ∧ UnitFormula φ τ (r : ℚ)

end MilnorKQ

end MilnorAlgDep
