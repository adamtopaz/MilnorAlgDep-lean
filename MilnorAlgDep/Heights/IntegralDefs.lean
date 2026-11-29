module

public import MilnorAlgDep.Heights.Defs
public import MilnorAlgDep.Milnor.Integral.NoTwist
public import MilnorAlgDep.Milnor.Integral.Relative.Defs

/-!
# Interfaces for integral reconstruction

Principal-unit images and the height and induction predicates for integral reconstruction (Lemma 9
and A2 of `notes/heights.md`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField WithZero
open MilnorKRel

/-- The image of the principal-unit subgroup in the multiplicative quotient by `B`, as in the
local test of Lemma 9. Used in “Recovering the field” in `notes/heights.md`. -/
def U1image {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (B : Subgroup Fˣ) :=
  (MilnorK.principalUnits v).map (QuotientGroup.mk' B)

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

/-- The induced map on degree one preserves the normalized absolute logarithmic height. This is
the height hypothesis in A2. Used in “Recovering the field” in `notes/heights.md`. -/
def HeightPreserving (φ : MilnorKRel H ≃+* MilnorKRel H') (hφ : IsGraded φ.toRingHom)
    (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) : Prop :=
  ∀ x, height L hH' (degOneEquiv φ hφ x) = height K hH x

/-- The field isomorphism carries the specified root subgroup onto its counterpart and induces
the relative Milnor ring isomorphism in A2. The negative sign composes the field map with the
target grading involution. Used in “Recovering the field” in `notes/heights.md`. -/
def Induces (g : (K ≃+* L) × ℤˣ) (φ : MilnorKRel H ≃+* MilnorKRel H') : Prop :=
  ∃ h : H'.comap (Units.map (g.1 : K →* L)) = H,
    φ = if g.2 = 1 then mapEquiv g.1 h else (mapEquiv g.1 h).trans (negDeg H')

end MilnorAlgDep.Heights
