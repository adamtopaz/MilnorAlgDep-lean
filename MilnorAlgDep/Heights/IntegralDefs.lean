module

public import MilnorAlgDep.Heights.Defs
public import MilnorAlgDep.Milnor.Integral.NoTwist
public import MilnorAlgDep.Milnor.Integral.Relative.Defs

/-!
# Interfaces for integral reconstruction

The orders, height predicate and signed maps for Blueprint Lemma 13.11 and Theorem 13.8.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField WithZero
open MilnorKRel

/-- The image of the principal-unit subgroup in the multiplicative quotient by `B`, as in the
local test of Blueprint Lemma 13.11. Used in Blueprint Section 13.3. -/
def U1image {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (B : Subgroup Fˣ) :=
  (MilnorK.principalUnits v).map (QuotientGroup.mk' B)

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

/-- The induced map on degree one preserves the normalized absolute logarithmic height. This is
the height hypothesis in Blueprint Theorem 13.8. Used in Blueprint Section 13.3. -/
def HeightPreserving (φ : MilnorKRel H ≃+* MilnorKRel H') (hφ : IsGraded φ.toRingHom)
    (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) : Prop :=
  ∀ x, height L hH' (degOneEquiv φ hφ x) = height K hH x

/-- The field isomorphism carries the specified subgroup onto its counterpart and induces
the relative Milnor ring isomorphism in A2. The negative sign composes the field map with the
target grading involution. Used in Blueprint Section 13.3. -/
def Induces (g : (K ≃+* L) × ℤˣ) (φ : MilnorKRel H ≃+* MilnorKRel H') : Prop :=
  ∃ h : H'.comap (Units.map (g.1 : K →* L)) = H,
    φ = if g.2 = 1 then mapEquiv g.1 h else (mapEquiv g.1 h).trans (negDeg H')

end MilnorAlgDep.Heights
