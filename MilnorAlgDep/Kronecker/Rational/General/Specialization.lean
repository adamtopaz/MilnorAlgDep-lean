module

public import MilnorAlgDep.Kronecker.Rational.General.Evaluation
public import MilnorAlgDep.Kronecker.Rational.General.Geometry
public import MilnorAlgDep.Kronecker.Rational.General.Residue

/-!
# Specialization along transported fibres

Sampling injective parameter values in §6 of `notes/rational-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open Filter RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

variable {ψ : VQ K ≃ₗ[ℚ] VQ L}

/-- §6 of `notes/rational-general.md` (WP4). Along injective parameter values every nonzero
target element is a unit cofinitely often in the transported rings. -/
theorem transported_units (hK : Algebra.trdeg k K = 1) (C : Horizontal k l ψ)
    {f : K} (hf : Transcendental k f) {e : ℕ → k} (he : Function.Injective e)
    (P : ℕ → Point l L) (hp : ∀ n, Over (C.π (P n)) f (e n)) (z : Lˣ) :
    ∀ᶠ n in cofinite, (P n).val.valuation z = 1 := by sorry

/-- §6 of `notes/rational-general.md` (WP4). Injective parameter values admit a sample for an
ultrafilter containing the cofinite sets and the fixed embedding of constants. -/
theorem sample_exists (hK : Algebra.trdeg k K = 1) (hL : Algebra.trdeg l L = 1)
    (C : Horizontal k l ψ) {f : K} (hf : Transcendental k f)
    {e : ℕ → k} (he : Function.Injective e) (i : l →+* D)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    Nonempty (Sample ψ C.α f e i U) := by sorry

end MilnorAlgDep.Kronecker.RationalGeneral
