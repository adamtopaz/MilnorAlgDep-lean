module

public import MilnorAlgDep.Kronecker.Integral.Relative.Formula
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Unit-equation finiteness

The hypotheses and arithmetic inputs in Part B of `notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalRelative

open scoped BigOperators

variable {k : Type*} [Field k]

/-- The saturation of the image of `J` in the units of an algebraic closure of `k`.
Membership means that some positive power lies in that image. This is the group used
in the two finiteness tests of Part B of `notes/relative-general.md`. -/
noncomputable abbrev Rad (k : Type*) [Field k] (J : Subgroup kˣ) :=
  Subgroup.sat (inField (AlgebraicClosure k) J)

/-- Finiteness of solutions of a sum-one equation in two fixed cosets of `B`. This is
the first test in Part B of `notes/relative-general.md`. -/
def Binary {D : Type*} [Field D] (B : Subgroup Dˣ) : Prop :=
  ∀ a b : Dˣ, {z : B × B | (a : D) * (z.1.val : D) + (b : D) * (z.2.val : D) = 1}.Finite

/-- Finiteness of the exceptional indices for the scales with bases `p` and `1 - p`.
The coefficients may vary by factors in `B`, and at least one coefficient after
collecting terms with identical exponent pairs must be nonzero. This is the second
test in Part B of `notes/relative-general.md`. -/
def Sparse {D : Type*} [Field D] (B : Subgroup Dˣ) (p : ℕ) : Prop :=
  ∀ (m : ℕ) (c : Fin m → D) (e : Fin m → ℕ × ℕ),
    {n : ℕ | ∃ u : Fin m → B,
      (∑ j, c j * ((u j).val : D) * ((p : D) ^ (e j).1 * (1 - (p : D)) ^ (e j).2) ^ n) = 0 ∧
      ∃ h : Fin m,
        (∑ j ∈ Finset.univ.filter (fun j ↦ e j = e h), c j * ((u j).val : D)) ≠ 0}.Finite

/-- The two unit-equation finiteness tests on the radical of the denominator, with some
integer base `p > 1` for the second test. See Part B of `notes/relative-general.md`. -/
def P (J : Subgroup kˣ) : Prop :=
  Binary (Rad k J) ∧
  ∃ p : ℕ, 1 < p ∧ Sparse (Rad k J) p

/-- Finiteness of normalized unit equations without a nonempty vanishing subsum in every
saturated finite enlargement of `B`. This is the sufficient arithmetic hypothesis
in Part B of `notes/relative-general.md`. -/
def Stable {D : Type*} [Field D] (B : Subgroup Dˣ) : Prop :=
  ∀ (S : Finset Dˣ) (m : ℕ), let G := Subgroup.sat (B ⊔ Subgroup.closure (S : Set Dˣ))
    {x : Fin m → G | (∑ j, ((x j).val : D)) = 1 ∧
      ∀ s : Finset (Fin m), s.Nonempty → (∑ j ∈ s, ((x j).val : D)) ≠ 0}.Finite

/-- Finiteness for nondegenerate normalized unit equations in finite enlargements
implies the two tests.
See Part B (Arithmetic inputs for P) of `notes/relative-general.md`. Proof package E. -/
theorem P_of_stable [CharZero k] (J : Subgroup kˣ) (h : Stable (Rad k J)) : P J := by sorry

/-- Torsion denominators satisfy both unit-equation tests in characteristic zero.
See Part B (Arithmetic inputs for P) of `notes/relative-general.md`. Proof package E. -/
theorem P_torsion [CharZero k] (J : Subgroup kˣ) (h : J ≤ CommGroup.torsion kˣ) : P J := by sorry

-- The trivial denominator still gives the entire root-of-unity group in the tests.
example : Rad k (⊥ : Subgroup kˣ) = CommGroup.torsion (AlgebraicClosure k)ˣ := by
  ext u
  simp only [Rad, inField, Subgroup.map_bot, Subgroup.mem_sat, Subgroup.mem_bot,
    CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]

-- In particular, the finiteness hypothesis admits the trivial denominator.
example [CharZero k] : P (⊥ : Subgroup kˣ) :=
  P_torsion ⊥ bot_le

end MilnorAlgDep.Kronecker.RationalRelative
