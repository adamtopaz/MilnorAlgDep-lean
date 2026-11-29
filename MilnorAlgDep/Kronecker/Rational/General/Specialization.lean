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
    ∀ᶠ n in cofinite, (P n).val.valuation z = 1 := by
  obtain ⟨N, a, hN, ha⟩ := VOf.exists_nsmul_eq_cls (ψ.symm (ratCls (z : L)))
  have hclass : ψ (ratCls (a : K)) = N • ratCls (z : L) := by
    rw [ratCls_units, ← ha, map_nsmul, LinearEquiv.apply_symm_apply]
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfinite := (finite_bad_fibres hK hf a).preimage he.injOn
  filter_upwards [hfinite.eventually_cofinite_notMem] with n hn
  have haunit : (C.π (P n)).val.valuation a = 1 := by
    by_contra hbad
    exact hn ⟨C.π (P n), hp n, hbad⟩
  have hvalue := (C.atPair (P n)).val_comm (ratCls (a : K))
  rw [(vq_eq_zero _ a).2 haunit, map_zero, hclass, map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℚ] at hvalue
  exact (vq_eq_zero (P n) z).1 ((smul_eq_zero.mp hvalue.symm).resolve_left hNq)

/-- §6 of `notes/rational-general.md` (WP4). Injective parameter values admit a sample for an
ultrafilter containing the cofinite sets and the fixed embedding of constants. -/
theorem sample_exists (hK : Algebra.trdeg k K = 1) (hL : Algebra.trdeg l L = 1)
    (C : Horizontal k l ψ) {f : K} (hf : Transcendental k f)
    {e : ℕ → k} (he : Function.Injective e) (i : l →+* D)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    Nonempty (Sample ψ C.α f e i U) := by
  choose Q hQ using fun n ↦ exists_over hf (e n)
  let P (n : ℕ) : Point l L := C.π.symm (Q n)
  have hπ (n : ℕ) : C.π (P n) = Q n := C.π.apply_symm_apply _
  have hP (n : ℕ) : Over (C.π (P n)) f (e n) := hπ n ▸ hQ n
  have regular (z : L) : ∀ᶠ n in (U : Filter ℕ), z ∈ (P n).val := by
    rcases eq_or_ne z 0 with rfl | hz
    · exact Eventually.of_forall fun n ↦ zero_mem (P n).val
    refine hU ((transported_units hK C hf he P hP (Units.mk0 z hz)).mono fun n hn ↦ ?_)
    exact (P n).val.mem_of_valuation_le_one z hn.le
  let : Algebra l D := i.toAlgebra
  let j (n : ℕ) : κ (P n) →ₐ[l] D := by
    letI := residue_algebraic hL (P n)
    exact IsAlgClosed.lift
  have hj (n : ℕ) : (j n).toRingHom.comp (algebraMap l (κ (P n))) = i :=
    RingHom.ext (j n).commutes
  obtain ⟨J, hJ, hJc⟩ := specialize_of_eventually_mem U P regular i
    (fun n ↦ (j n).toRingHom) hj
  exact ⟨{ Q := Q, P := P, over := hQ
           rule := fun n ↦ hπ n ▸ fibre_rule C (P n)
           j := fun n ↦ (j n).toRingHom, extends_i := hj, J := J, eval_J := hJ, const_J := hJc }⟩

end MilnorAlgDep.Kronecker.RationalGeneral
