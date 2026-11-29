module

public import MilnorAlgDep.Kronecker.Integral.Relative.Formula
public import MilnorAlgDep.Kronecker.Integral.RatFunc

/-!
# Factor coordinates on the rational line

The degree-one calculation in Part A of `notes/relative-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RelativeLine

variable {k : Type*} [Field k]

/-- The denominator on the rational line obtained by embedding a subgroup of constant
units. Used in Part A of `notes/relative-general.md`. -/
abbrev lineGroup (J : Subgroup kˣ) := inField (RatFunc k) J

/-- The linear factor `X - C a` as a unit of the rational function field. Its class is
the affine coordinate generator in Part A of `notes/relative-general.md`. -/
def factor (a : k) : (RatFunc k)ˣ :=
  Units.mk0 (RatFunc.X - RatFunc.C a) (TauCeti.RatFunc.X_sub_C_ne_zero a)

/-- Use the leading coefficient modulo `J` and the finite family of signed root
multiplicities as coordinates on units of the split line modulo `J`.
See Part A (The product in degree two) of `notes/relative-general.md`. Proof package F. -/
theorem lineDegreeOne [IsAlgClosed k] (J : Subgroup kˣ) :
    ∃ d : Additive ((RatFunc k)ˣ ⧸ lineGroup J) ≃+ Additive (kˣ ⧸ J) × (k →₀ ℤ),
      (∀ a, d (.ofMul (factor a : (RatFunc k)ˣ ⧸ lineGroup J)) = (0, Finsupp.single a 1)) ∧
      ∀ c : kˣ,
        let x := Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) c
        d (.ofMul (x : (RatFunc k)ˣ ⧸ lineGroup J)) = (.ofMul (c : kˣ ⧸ J), 0) := by sorry

end MilnorAlgDep.Kronecker.RelativeLine
