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
theorem phase_of_horizontal [CharZero k] (hK : Algebra.trdeg k K = 1)
    (hL : Algebra.trdeg l L = 1) (ek : IsIntegrallyClosedIn k K)
    (el : IsIntegrallyClosedIn l L) (C : Horizontal k l ψ) (i : l →+* D) :
    PhaseRelation C.α i := by
  have htr : Algebra.Transcendental k K :=
    trdeg_ne_zero_iff.mp (by rw [hK]; exact one_ne_zero)
  obtain ⟨f, hf⟩ := htr.transcendental
  obtain ⟨N, g, h, hN, hg, hh⟩ :=
    PhaseRelationProof.exists_pair_representatives (ψ (ratCls f)) (ψ (ratCls (1 - f)))
  have hgtr : Transcendental l (g : L) := by
    intro hAlg
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp (isAlgebraic_iff_isIntegral.mp hAlg)
    have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    let v := (N : ℚ)⁻¹ • ratCls c
    have hv : push (algebraMap l L) v = ψ (ratCls f) := by
      change push (algebraMap l L) ((N : ℚ)⁻¹ • ratCls c) = ψ (ratCls f)
      rw [map_smul, push_ratCls, hc, hg, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ hNq, one_smul]
    have hfconst : push (algebraMap k K) (C.α.symm v) = ratCls f := by
      apply ψ.injective
      rw [C.commutes, LinearEquiv.apply_symm_apply, hv]
    obtain ⟨Q, hQ⟩ := exists_over hf 0
    have hsmall : Q.val.valuation f < 1 := by simpa only [Over, map_zero, sub_zero] using hQ
    have hval := (constants_iff ek (ratCls f)).mp ⟨C.α.symm v, hfconst⟩ Q
    let u := Units.mk0 f hf.ne_zero
    exact hsmall.ne ((vq_eq_zero Q u).mp hval)
  refine phase_of_tests i hN hg hh hgtr hL fun e ↦ ?_
  obtain ⟨Q, hQ⟩ := exists_over hf e
  let P := C.π.symm Q
  have hQP : C.π P = Q := C.π.apply_symm_apply Q
  let : Algebra l D := i.toAlgebra
  let : Algebra.IsAlgebraic l (κ P) := residue_algebraic hL P
  let j : κ P →ₐ[l] D := IsAlgClosed.lift
  exact ⟨Q, P, j.toRingHom, hQ, hQP ▸ fibre_rule C P, RingHom.ext fun c ↦ j.commutes c⟩

end MilnorAlgDep.Kronecker.RationalGeneral
