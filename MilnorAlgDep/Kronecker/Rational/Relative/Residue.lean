module

public import MilnorAlgDep.Kronecker.Integral.Relative.Formula
public import MilnorAlgDep.Kronecker.Rational.General.Geometry

/-!
# Relative residue exact sequence

The local quotient and residue term from Part B1 of `notes/relative-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalRelative

open RationalGeneral (Point κ G Over value)

variable {k l L : Type*} [Field k] [Field l] [Field L]

/-- The rational unit space modulo the denominator and the principal units at a
horizontal point. This is the middle term of the local exact sequence in Part B1 of
`notes/relative-general.md`. -/
abbrev localW {k K : Type*} [Field k] [Field K] [Algebra k K]
    (H : Subgroup Kˣ) (Q : Point k K) := VOf (H ⊔ Q.val.principalUnitGroup)

/-- The projection from the rational relative unit space to the quotient that also
kills principal units. See Part B1 of `notes/relative-general.md`. -/
abbrev angular {k K : Type*} [Field k] [Field K] [Algebra k K]
    (H : Subgroup Kˣ) (Q : Point k K) : VOf H →ₗ[ℚ] localW H Q :=
  VOf.proj le_sup_left

/-- The rational class of a nonzero field element, extended by zero at zero. Used for
residue and unit formulas in Parts B1–B11 of `notes/relative-general.md`. -/
def cl {F : Type*} [Field F] (J : Subgroup Fˣ) (x : F) : VOf J := by
  classical
  exact if h : x = 0 then 0 else VOf.cls J (.ofMul (Units.mk0 x h))

/-- The linear map on rational relative unit spaces induced by the embedding of a base
field, with its denominator mapped along that embedding. See Part B1 of
`notes/relative-general.md`. -/
abbrev basePush (J : Subgroup kˣ) (F : Type*) [Field F] [Algebra k F] :
    VOf J →ₗ[ℚ] VOf (inField F J) :=
  VOf.mapRingHom (algebraMap k F) (Subgroup.le_comap_map _ _)

variable [Algebra l L] (J : Subgroup lˣ)

/-- Embed the rational relative residue space as the kernel of the local map to
values, sending the class of a unit's reduction to its class modulo principal units.
See Part B1 of `notes/relative-general.md`. Proof package L. -/
theorem residueExact (p : Point l L) (h : inField L J ≤ p.val.unitGroup) :
    ∃ i : VOf (inField (κ p) J) →ₗ[ℚ] localW (inField L J) p,
      Function.Injective i ∧ LinearMap.range i =
        LinearMap.ker (VOf.proj (sup_le h p.val.principal_units_le_units)) ∧
      ∀ x : Lˣ, p.val.valuation (x : L) = 1 →
        i (cl (inField (κ p) J) (value p (x : L))) =
          angular (inField L J) p (cl (inField L J) (x : L)) := by sorry

end MilnorAlgDep.Kronecker.RationalRelative
