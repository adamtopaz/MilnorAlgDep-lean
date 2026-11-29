module

public import MilnorAlgDep.Kronecker.Integral.Relative.Formula
public import MilnorAlgDep.Kronecker.Integral.Relative.NoTwist
public import MilnorAlgDep.Milnor.Integral.Relative.Lattice

/-!
# Integral lifting from two horizontal places

The local sign and twist-vanishing interfaces for Part C of `notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.MilnorKRel

open WithZero

variable {K L : Type*} [Field K] [Field L]
variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

/-- Two valuations with different valuation rings, both trivial on the base `l` and
surjective onto `ℤᵐ⁰`. On nonzero elements the latter gives integer orders and a
uniformizer at each place. This is the hypothesis of Part C of
`notes/relative-general.md`. -/
def TwoPlaces (l : Type*) [Field l] (L : Type*) [Field L] [Algebra l L] : Prop :=
  ∃ v w : Valuation L ℤᵐ⁰, Function.Surjective v ∧ Function.Surjective w ∧
    v.IsTrivialOn l ∧ w.IsTrivialOn l ∧ v.valuationSubring ≠ w.valuationSubring

/-- A surjective discrete target valuation forces the rational degree scalar to be a sign.
See Part C (The scale) of `notes/relative-general.md`.
Proof package U. -/
theorem onePlaceSign (v : Valuation L ℤᵐ⁰) (hv : Function.Surjective v)
    (hH : H' ≤ v.valuationSubring.unitGroup) (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : MilnorKRel.IsGraded φ.toRingHom) (τ : K ≃+* L) (r : ℚˣ)
    (h : ∀ x : Kˣ, VOf.ofQuot H' (.ofMul (MilnorKRel.degOneEquiv φ hφ x)) =
      (r : ℚ) • VOf.cls H' (.ofMul (onUnits τ x))) :
    r = 1 ∨ r = -1 := by sorry

/-- A Steinberg map with error in the saturation is the canonical quotient map
when the saturation is constant at two distinct discrete places.
See Part C (The residual error and two principal-unit groups) of `notes/relative-general.md`.
Proof package U. -/
theorem killTwist (l : Subfield L) (hH : Subgroup.sat H' ≤ constUnits l L)
    (places : TwoPlaces l L) (f : Lˣ →* Lˣ ⧸ H') (hf : MilnorKRel.IsSteinberg f)
    (herr : ∀ x y : Lˣ, (y : Lˣ ⧸ H') = f x → y / x ∈ Subgroup.sat H') :
    f = QuotientGroup.mk' H' := by sorry

/-- Upgrade the rational unit formula to an integral signed field map transporting the
actual denominators.
See Part C of `notes/relative-general.md`.
Proof package U. -/
theorem twoPlaceUpgrade (l : Subfield L) (hH : Subgroup.sat H' ≤ constUnits l L)
    (places : TwoPlaces l L) (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : MilnorKRel.IsGraded φ.toRingHom) (τ : K ≃+* L) (r : ℚˣ)
    (h : ∀ x : Kˣ, VOf.ofQuot H' (.ofMul (MilnorKRel.degOneEquiv φ hφ x)) =
      (r : ℚ) • VOf.cls H' (.ofMul (onUnits τ x))) :
    ∃ hτ : H'.comap (onUnits τ) = H,
      (r = 1 ∧ φ = MilnorKRel.mapEquiv τ hτ) ∨
      (r = -1 ∧ φ = (MilnorKRel.mapEquiv τ hτ).trans (MilnorKRel.negDeg H')) := by sorry

end MilnorAlgDep.MilnorKRel
