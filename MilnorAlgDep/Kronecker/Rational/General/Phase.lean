module

public import MilnorAlgDep.Kronecker.Rational.PhaseRelation
public import MilnorAlgDep.Kronecker.Rational.General.Geometry
public import MilnorAlgDep.Kronecker.Rational.General.Residue

/-!
# Phase relations from horizontal points

The constant-pair polynomial in §2 of `notes/rational-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

variable {ψ : VQ K ≃ₗ[ℚ] VQ L}

/-- §2 of `notes/rational-general.md` (WP5). A horizontal correspondence supplies the tests for
the phase relation on constant classes. -/
theorem phase_of_horizontal (hK : Algebra.trdeg k K = 1) (hL : Algebra.trdeg l L = 1)
    (el : IsIntegrallyClosedIn l L) (C : Horizontal k l ψ) (i : l →+* D) :
    PhaseRelation C.α i := by
  have htr : Algebra.Transcendental k K :=
    trdeg_ne_zero_iff.mp (by rw [hK]; exact one_ne_zero)
  obtain ⟨f, hf⟩ := htr.transcendental
  obtain ⟨N, g, h, hN, hg, hh⟩ :=
    PhaseRelationProof.exists_pair_representatives (ψ (ratCls f)) (ψ (ratCls (1 - f)))
  have hgtr := PhaseRelationProof.transcendental_of_transport C.commutes el hf hN hg
  refine phase_of_tests i hN hg hh hgtr hL fun e ↦ ?_
  obtain ⟨Q, hQ⟩ := exists_over hf e
  let P := C.π.symm Q
  have hQP : C.π P = Q := C.π.apply_symm_apply Q
  let : Algebra l D := i.toAlgebra
  let : Algebra.IsAlgebraic l (κ P) := residue_algebraic hL P
  let j : κ P →ₐ[l] D := IsAlgClosed.lift
  exact ⟨Q, P, j.toRingHom, hQ, hQP ▸ fibre_rule C P, RingHom.ext fun c ↦ j.commutes c⟩

end MilnorAlgDep.Kronecker.RationalGeneral
