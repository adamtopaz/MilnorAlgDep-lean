module

public import MilnorAlgDep.Kronecker.Rational.Relative.Correspondence
public import MilnorAlgDep.Kronecker.Rational.Relative.Evaluation

/-!
# Sampling matched fibres

Choose horizontal branches over distinct base values as in Parts B6–B9 of
`notes/relative-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalRelative

open Filter
open RationalGeneral (Point κ G Over value exists_over finite_bad_fibres residue_algebraic)

variable {k l : Type*} [Field k] [Field l]
variable {K L : Type*} [Field K] [Field L]

variable [Algebra k K] [Algebra l L] (I : Subgroup kˣ) (J : Subgroup lˣ)
variable (ψ : VOf (inField K I) ≃ₗ[ℚ] VOf (inField L J))

/-- Target points matching a sequence of source fibres, with residue embeddings and the
resulting field evaluation into the ultrapower that is diagonal on constants. See
Parts B6–B9 of `notes/relative-general.md`. -/
structure MatchedSample (f : K) (e : ℕ → k) (C : HorizontalMatches I J ψ) (U : Ultrafilter ℕ) where
  /-- The sampled horizontal target points. -/
  p : ℕ → Point l L
  /-- Each matched source point lies over the prescribed parameter value. -/
  over (n) : Over (C.π (p n)) f (e n)
  /-- The residue embedding into the chosen algebraic closure of the target base. -/
  j (n) : κ (p n) →ₐ[l] AlgebraicClosure l
  /-- The evaluation homomorphism into the ultrapower of the algebraic closure. -/
  E : L →+* (U : Filter ℕ).Germ (AlgebraicClosure l)
  /-- Evaluation is represented by the sequence of embedded residues. -/
  evalAt (z : L) :
    E z = ((fun n ↦ j n (value (p n) z)) : (U : Filter ℕ).Germ (AlgebraicClosure l))
  /-- On the target base, evaluation is the diagonal embedding. -/
  const_E : E.comp (algebraMap l L) =
    (PolynomialPair.constHom U (AlgebraicClosure l)).comp (algebraMap l (AlgebraicClosure l))

namespace SpecializationProof

/-- A unit has zero rational value class exactly when its valuation is one. -/
private theorem value_class_eq_zero (p : Point k K) (a : Kˣ) :
    cl p.val.unitGroup (a : K) = 0 ↔ p.val.valuation (a : K) = 1 := by
  rw [cl_unit, VOf.cls_eq_zero_iff, ← ValuationSubring.mem_unitGroup_iff]
  exact ⟨fun ⟨n, hn, h⟩ ↦ (ValuationExt.pow_mem_unitGroup_iff hn.ne').1 h,
    fun h ↦ ⟨1, one_pos, by simpa only [pow_one] using h⟩⟩

-- TODO(move): This is the relative version of transported regularity.
/-- An actual target representative is a unit at almost every matched point over distinct source
values. -/
private theorem transported_units (C : HorizontalMatches I J ψ) (dK : Algebra.trdeg k K = 1)
    {f : K} (hf : Transcendental k f) {e : ℕ → k} (he : Function.Injective e)
    (p : ℕ → Point l L) (hover : ∀ n, Over (C.π (p n)) f (e n)) (z : Lˣ) :
    ∀ᶠ n in cofinite, (p n).val.valuation (z : L) = 1 := by
  obtain ⟨N, a, hN, ha⟩ := VOf.exists_nsmul_eq_cls (ψ.symm (cl (inField L J) (z : L)))
  have hclass : cl (inField K I) (a : K) = N • ψ.symm (cl (inField L J) (z : L)) :=
    (cl_unit _ _).trans ha.symm
  have hfinite := (finite_bad_fibres dK hf a).preimage he.injOn
  filter_upwards [hfinite.eventually_cofinite_notMem] with n hn
  have hval := C.value_comm (p n) a (z ^ N) 1 (by
    rw [cl_unit, VOf.cls_pow, ← cl_unit, one_smul, hclass, map_nsmul,
      LinearEquiv.apply_symm_apply])
  have hau : (C.π (p n)).val.valuation (a : K) = 1 := by
    by_contra h
    exact hn ⟨C.π (p n), hover n, h⟩
  rw [(value_class_eq_zero _ a).2 hau, map_zero, smul_zero] at hval
  rw [cl_unit, VOf.cls_pow, ← cl_unit] at hval
  exact (value_class_eq_zero _ z).1 (VOf.nsmul_left_cancel hN.ne' (hval.trans (smul_zero _).symm))

end SpecializationProof

/-- A transcendental parameter sampled at distinct base values gives a sequence of
matched fibres carrying an ultrapower evaluation of the target field.
See Parts B6–B9 of `notes/relative-general.md`. Proof package S. -/
theorem matched_sample_exists (C : HorizontalMatches I J ψ) (dK : Algebra.trdeg k K = 1)
    (dL : Algebra.trdeg l L = 1) (f : K) (hf : Transcendental k f)
    (e : ℕ → k) (he : Function.Injective e) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    Nonempty (MatchedSample I J ψ f e C U) := by
  choose q hq using fun n ↦ exists_over hf (e n)
  let p (n : ℕ) : Point l L := C.π.symm (q n)
  have hover (n : ℕ) : Over (C.π (p n)) f (e n) := C.π.apply_symm_apply (q n) ▸ hq n
  have regular (z : L) : ∀ᶠ n in (U : Filter ℕ), z ∈ (p n).val := by
    rcases eq_or_ne z 0 with rfl | hz
    · exact Eventually.of_forall fun n ↦ zero_mem (p n).val
    refine hU ((SpecializationProof.transported_units I J ψ C dK hf he p hover
      (Units.mk0 z hz)).mono fun n hn ↦ ?_)
    exact (p n).val.mem_of_valuation_le_one z hn.le
  let j (n : ℕ) : κ (p n) →ₐ[l] AlgebraicClosure l := by
    letI := residue_algebraic dL (p n)
    exact IsAlgClosed.lift
  have hj (n : ℕ) : (j n).toRingHom.comp (algebraMap l (κ (p n))) =
      algebraMap l (AlgebraicClosure l) :=
    RingHom.ext (j n).commutes
  obtain ⟨E, hE, hEc⟩ := evaluate U p regular _ (fun n ↦ (j n).toRingHom) hj
  exact ⟨{ p := p, over := hover, j := j, E := E, evalAt := hE, const_E := hEc }⟩

end MilnorAlgDep.Kronecker.RationalRelative
