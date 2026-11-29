module

public import MilnorAlgDep.Kronecker.Rational.General.Interfaces
public import Mathlib.RingTheory.Valuation.Algebraic

/-!
# Valuation geometry in transcendence degree one

The value line, residue fields and fibres in §§1 and 6 of `notes/rational-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open RationalCurve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- §1 of `notes/rational-general.md` (WP1). A transcendental parameter generates a subfield over
which the field is algebraic. -/
theorem algebraic_over_parameter (hK : Algebra.trdeg k K = 1) {f : K}
    (hf : Transcendental k f) : Algebra.IsAlgebraic (IntermediateField.adjoin k {f}) K := by sorry

/-- §1 of `notes/rational-general.md` (WP1). Every constant fibre of a transcendental parameter
has a point. -/
theorem exists_over {f : K} (hf : Transcendental k f) (e : k) :
    ∃ Q : Point k K, Over Q f e := by sorry

/-- §1 of `notes/rational-general.md` (WP1). Every value is commensurable with the value of a
nonzero element of the maximal ideal. -/
theorem value_commensurable (hK : Algebra.trdeg k K = 1) (P : Point k K)
    (t : Kˣ) (ht : P.val.valuation t < 1) (x : Kˣ) :
    ∃ (n : ℕ) (j : ℤ), 0 < n ∧ P.val.valuation x ^ n = P.val.valuation t ^ j := by sorry

/-- §1 of `notes/rational-general.md` (WP1). The rational value group admits a positive
coordinate. -/
theorem coordinate_nonempty (hK : Algebra.trdeg k K = 1) (P : Point k K) :
    Nonempty (Coordinate P) := by sorry

/-- §1 of `notes/rational-general.md` (WP1). The residue field at a point is algebraic over the
base. -/
theorem residue_algebraic (hK : Algebra.trdeg k K = 1) (P : Point k K) :
    Algebra.IsAlgebraic k (κ P) := by sorry

/-- §1 of `notes/rational-general.md` (WP1). The intersection of the value kernels consists of
rational constant classes. -/
theorem constants_iff (ek : IsIntegrallyClosedIn k K) (w : VQ K) :
    w ∈ LinearMap.range (push (algebraMap k K)) ↔ ∀ Q : Point k K, vq Q w = 0 := by sorry

/-- §6 of `notes/rational-general.md` (WP1). Only finitely many parameter values can have a point
where a given nonzero element fails to be a valuation unit. -/
theorem finite_bad_fibres (hK : Algebra.trdeg k K = 1) {f : K} (hf : Transcendental k f)
    (a : Kˣ) : {e : k | ∃ Q : Point k K, Over Q f e ∧ Q.val.valuation a ≠ 1}.Finite := by sorry

end MilnorAlgDep.Kronecker.RationalGeneral
