module

public import MilnorAlgDep.Kronecker.Rational.Relative.Correspondence
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import MilnorAlgDep.Kronecker.Rational.PhaseRelation

/-!
# A uniform polynomial for the constant action

The simultaneous fibre tests in Parts B2–B4 of `notes/relative-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalRelative

variable {k l : Type*} [Field k] [Field l]
variable {K L : Type*} [Field K] [Field L]

/-- One polynomial over the target base with no identically zero vertical
specialization, vanishing on suitable representatives of each transported sum-one
pair. See Parts B2–B5 of `notes/relative-general.md`. -/
def Relation (I : Subgroup kˣ) (J : Subgroup lˣ) (α : VOf I ≃ₗ[ℚ] VOf J) : Prop :=
  let D := AlgebraicClosure l
  let i := algebraMap l D
  ∃ F : MvPolynomial (Fin 2) l, F ≠ 0 ∧
    (∀ z : D, ∃ w : D, MvPolynomial.eval₂ i ![z, w] F ≠ 0) ∧
    ∀ x y : kˣ, (x : k) + y = 1 → ∃ a b : Dˣ,
      cl (inField D J) (a : D) = basePush J D (α (cl I (x : k))) ∧
      cl (inField D J) (b : D) = basePush J D (α (cl I (y : k))) ∧
      MvPolynomial.eval₂ i ![(a : D), (b : D)] F = 0

namespace PhaseRelationProof

open MvPolynomial
open RationalGeneral (Point κ Over value value_spec residue_algebraic)

variable [Algebra l L]
variable {D : Type*} [Field D]

/-- The relative class of a unit is computed by the tensor quotient map. -/
theorem cl_unit {F : Type*} [Field F] (H : Subgroup Fˣ) (x : Fˣ) :
    cl H (x : F) = VOf.cls H (.ofMul x) := by
  simp only [cl, dite_eq_right x.ne_zero]
  congr 2
  exact Units.ext rfl

-- TODO(move): Share these relative class and representative lemmas with their
-- absolute specializations in Rational/PhaseDefs.lean and Rational/PhaseRelation.lean.

/-- Class formation commutes with a field embedding and a compatible denominator. -/
theorem map_cl {F E : Type*} [Field F] [Field E] {H : Subgroup Fˣ} {H' : Subgroup Eˣ}
    (j : F →+* E) (hj : H ≤ H'.comap (Units.map j.toMonoidHom)) (x : F) :
    VOf.mapRingHom j hj (cl H x) = cl H' (j x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [cl]
  · let u := Units.mk0 x hx
    change VOf.mapRingHom j hj (cl H (u : F)) = cl H' (j (u : F))
    rw [cl_unit, VOf.mapRingHom_cls]
    exact (cl_unit H' (Units.map j.toMonoidHom u)).symm

/-- The base inclusion is injective on the rational relative unit space. -/
theorem basePush_injective {F E : Type*} [Field F] [Field E] [Algebra F E] (H : Subgroup Fˣ) :
    Function.Injective (basePush H E) := by
  apply (injective_iff_map_eq_zero (basePush H E)).2
  intro v hv
  obtain ⟨n, x, hn, hx⟩ := VOf.exists_nsmul_eq_cls v
  have hi : VOf.cls (inField E H)
      (.ofMul (Units.map (algebraMap F E).toMonoidHom x)) = 0 := by
    have hm : basePush H E (VOf.cls H (.ofMul x)) = 0 := by
      rw [← hx, map_nsmul, hv, nsmul_zero]
    exact (VOf.mapRingHom_cls (algebraMap F E) (Subgroup.le_comap_map _ _) x).symm.trans hm
  obtain ⟨m, hm, hxm⟩ := (VOf.cls_eq_zero_iff _).mp hi
  rw [← map_pow] at hxm
  obtain ⟨u, hu, he⟩ := hxm
  have hinj := Units.map_injective (f := (algebraMap F E).toMonoidHom)
    (algebraMap F E).injective
  have hz := (VOf.cls_eq_zero_iff x).mpr ⟨m, hm, hinj he ▸ hu⟩
  rw [hz, ← Nat.cast_smul_eq_nsmul ℚ] at hx
  exact (smul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- Clear a single positive denominator for two relative classes. -/
theorem exists_pair {F : Type*} [Field F] {H : Subgroup Fˣ} (v w : VOf H) :
    ∃ (N : ℕ) (g h : Fˣ), 0 < N ∧ cl H (g : F) = N • v ∧ cl H (h : F) = N • w := by
  obtain ⟨m, g, hm, hg⟩ := VOf.exists_nsmul_eq_cls v
  obtain ⟨n, h, hn, hh⟩ := VOf.exists_nsmul_eq_cls w
  refine ⟨m * n, g ^ n, h ^ m, Nat.mul_pos hm hn, ?_, ?_⟩
  · rw [cl_unit, VOf.cls_pow, ← hg, smul_smul, Nat.mul_comm n m]
  · rw [cl_unit, VOf.cls_pow, ← hh, smul_smul]

-- TODO(move): Share the primitive-polynomial and residue-evaluation helpers with
-- RationalGeneral.PhaseRelationProof, whose corresponding helpers are private.
/-- Evaluate a nested polynomial at its inner and outer variables in order. -/
private noncomputable def evalPair {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (x y : S) :
    Polynomial (Polynomial R) →+* S :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom i x) y

/-- Changing the target ring commutes with evaluation at a pair. -/
private theorem comp_evalPair {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (i : R →+* S) (j : S →+* T) (x y : S) :
    j.comp (evalPair i x y) = evalPair (j.comp i) (j x) (j y) := by
  apply Polynomial.ringHom_ext
  · intro p
    simpa only [RingHom.comp_apply, evalPair, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      using Polynomial.hom_eval₂ p i j x
  · simp [evalPair]

/-- In transcendence degree one, a pair of functions satisfies a primitive relation in the
second variable if the first function is transcendental over the constants. -/
private theorem exists_primitive_relation (hL : Algebra.trdeg l L = 1) {x : L}
    (hx : Transcendental l x) (y : L) :
    ∃ J : Polynomial (Polynomial l), J.IsPrimitive ∧ evalPair (algebraMap l L) x y J = 0 := by
  have hdep : ¬ AlgebraicIndependent l (![y, x] : Fin 2 → L) := by
    intro h
    have hdim := h.lift_cardinalMk_le_trdeg
    rw [hL] at hdim
    simp at hdim
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨G, hG, hG₀⟩ := hdep
  let E : MvPolynomial (Fin 2) l →+* Polynomial (Polynomial l) :=
    (Polynomial.mapRingHom (uniqueAlgEquiv l (Fin 1)).toRingHom).comp
      (finSuccEquiv l 1).toRingHom
  have hcoeff : (Polynomial.eval₂RingHom (algebraMap l L) x).comp
      (uniqueAlgEquiv l (Fin 1)).toRingHom = eval₂Hom (algebraMap l L) (fun _ ↦ x) :=
    RingHom.ext fun _ ↦ eval₂_const_uniqueAlgEquiv
  have hJ : evalPair (algebraMap l L) x y (E G) = 0 := by
    change Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap l L) x) y
      (Polynomial.map (uniqueAlgEquiv l (Fin 1)).toRingHom (finSuccEquiv l 1 G)) = 0
    rwa [Polynomial.eval₂_map, hcoeff, PolynomialPair.eval₂_pair_finSucc, ← aeval_def]
  have hJ₀ : E G ≠ 0 := by
    exact (map_ne_zero_iff _ ((Polynomial.map_injective _
      (uniqueAlgEquiv l (Fin 1)).injective).comp (finSuccEquiv l 1).injective)).mpr hG₀
  let : NormalizedGCDMonoid (Polynomial l) := Classical.choice inferInstance
  refine ⟨(E G).primPart, Polynomial.isPrimitive_primPart _, ?_⟩
  exact Polynomial.eval₂_primPart_eq_zero (transcendental_iff_injective.mp hx) hJ₀ hJ

/-- A primitive polynomial in the second variable remains nonzero after specializing the first. -/
private theorem exists_evalPair_ne_zero [Infinite D] (i : l →+* D) {J : Polynomial (Polynomial l)}
    (hJ : J.IsPrimitive) (z : D) : ∃ w : D, evalPair i z w J ≠ 0 := by
  have htop : J.contentIdeal = ⊤ :=
    (Submodule.IsPrincipal.isPrimitive_iff_contentIdeal_eq_top inferInstance).mp hJ
  let R := J.map (Polynomial.eval₂RingHom i z)
  have hR : R ≠ 0 := by
    have hRtop : R.contentIdeal = ⊤ := by
      change (J.map (Polynomial.eval₂RingHom i z)).contentIdeal = ⊤
      rw [Polynomial.contentIdeal_map_eq_map_contentIdeal, htop, Ideal.map_top]
    exact fun h ↦ top_ne_bot (hRtop.symm.trans (by rw [h, Polynomial.contentIdeal_zero]))
  by_contra! h
  apply hR
  apply Polynomial.funext
  intro w
  rw [Polynomial.eval_zero, Polynomial.eval_map]
  exact h w

/-- A relation on a regular pair survives reduction and residue embedding. -/
private theorem evalPair_value_eq_zero (P : Point l L) (i : l →+* D)
    (j : κ P →+* D) (hj : j.comp (algebraMap l (κ P)) = i)
    {g h : L} (hg : g ∈ P.val) (hh : h ∈ P.val)
    {J : Polynomial (Polynomial l)} (hJ : evalPair (algebraMap l L) g h J = 0) :
    evalPair i (j (value P g)) (j (value P h)) J = 0 := by
  let u : P.val := ⟨g, hg⟩
  let v : P.val := ⟨h, hh⟩
  let incl := algebraMap P.val L
  let ρ := j.comp (IsLocalRing.residue P.val)
  have hincl : incl.comp (algebraMap l P.val) = algebraMap l L :=
    RingHom.ext fun _ ↦ rfl
  have hρ : ρ.comp (algebraMap l P.val) = i := hj
  have hzero : evalPair (algebraMap l P.val) u v J = 0 := by
    apply FaithfulSMul.algebraMap_injective P.val L
    rw [map_zero]
    have heval := DFunLike.congr_fun (comp_evalPair (algebraMap l P.val) incl u v) J
    rw [hincl] at heval
    exact heval.trans hJ
  rw [(value_spec P).1 g hg, (value_spec P).1 h hh]
  have heval := DFunLike.congr_fun (comp_evalPair (algebraMap l P.val) ρ u v) J
  rw [hρ] at heval
  exact heval.symm.trans (by simp only [RingHom.comp_apply, hzero, map_zero])

/-- An `N`-th root of a unit representing `N • v` represents `v`. -/
theorem exists_root [IsAlgClosed D] {H : Subgroup Dˣ} {N : ℕ} (hN : 0 < N)
    {z : D} (hz : z ≠ 0) {v : VOf H} (hclass : cl H z = N • v) :
    ∃ a : Dˣ, (a : D) ^ N = z ∧ cl H (a : D) = v := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq z hN
  have hane : a ≠ 0 := fun h ↦ hz (by rw [← ha, h, zero_pow hN.ne'])
  let u := Units.mk0 a hane
  refine ⟨u, ha, ?_⟩
  have he : ((u ^ N : Dˣ) : D) = z := ha
  rw [← he, cl_unit, VOf.cls_pow, ← cl_unit, ← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ] at hclass
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr hN.ne' : (N : ℚ) ≠ 0) hclass

/-- A residue-field embedding over the base preserves the transported relative classes. -/
private theorem push_residue [Algebra l D] (J : Subgroup lˣ) (P : Point l L)
    (j : κ P →ₐ[l] D) {z : κ P} {w : VOf J}
    (hz : cl (inField (κ P) J) z = basePush J (κ P) w) :
    cl (inField D J) (j z) = basePush J D w := by
  let hmap : inField (κ P) J ≤ (inField D J).comap (Units.map j.toRingHom.toMonoidHom) := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := hu
    exact ⟨a, ha, Units.ext (j.commutes (a : l)).symm⟩
  have he : VOf.mapRingHom j.toRingHom hmap ∘ₗ basePush J (κ P) = basePush J D := by
    apply VOf.linearMap_ext
    intro u
    simp only [basePush, LinearMap.comp_apply, VOf.mapRingHom_cls]
    congr 2
    exact Units.ext (j.commutes (u : l))
  change cl (inField D J) (j.toRingHom z) = basePush J D w
  rw [← map_cl j.toRingHom hmap z, hz, ← LinearMap.comp_apply, he]

/-- Specialize a primitive relation on representatives of the transported pencil. -/
private theorem of_tests [Algebra k K] (I : Subgroup kˣ) (J : Subgroup lˣ)
    {ψ : VOf (inField K I) ≃ₗ[ℚ] VOf (inField L J)} (C : Matches I J ψ)
    (dL : Algebra.trdeg l L = 1) {f f' : Kˣ} (hff' : (f' : K) = 1 - f)
    (test : ∀ x : k, ∃ P : Point l L, Over (C.π P) (f : K) x)
    {g h : Lˣ} {N : ℕ} (hN : 0 < N) (hgtr : Transcendental l (g : L))
    (hg : cl (inField L J) (g : L) = N • ψ (cl (inField K I) (f : K)))
    (hh : cl (inField L J) (h : L) = N • ψ (cl (inField K I) (f' : K))) :
    Relation I J C.α := by
  let D := AlgebraicClosure l
  let i : l →+* D := algebraMap l D
  obtain ⟨R, hRprim, hR⟩ := exists_primitive_relation dL hgtr (h : L)
  let F := evalPair (MvPolynomial.C : l →+* MvPolynomial (Fin 2) l) (X 0 ^ N) (X 1 ^ N) R
  have hF (x y : D) : eval₂ i ![x, y] F = evalPair i (x ^ N) (y ^ N) R := by
    have heval := DFunLike.congr_fun
      (comp_evalPair (MvPolynomial.C : l →+* MvPolynomial (Fin 2) l) (eval₂Hom i ![x, y])
        (X 0 ^ N) (X 1 ^ N)) R
    have hi : (eval₂Hom i ![x, y]).comp (MvPolynomial.C : l →+* MvPolynomial (Fin 2) l) = i :=
      RingHom.ext fun c ↦ eval₂_C _ _ c
    simpa only [F, hi, RingHom.comp_apply, coe_eval₂Hom, map_pow, eval₂_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] using heval
  have hvert (z : D) : ∃ w : D, eval₂ i ![z, w] F ≠ 0 := by
    obtain ⟨t, ht⟩ := exists_evalPair_ne_zero i hRprim (z ^ N)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq t hN
    exact ⟨w, by rwa [hF, hw]⟩
  refine ⟨F, fun hzero ↦ ?_, hvert, ?_⟩
  · obtain ⟨w, hw⟩ := hvert 0
    exact hw (by rw [hzero, eval₂_zero])
  intro x y hxy
  obtain ⟨P, hx⟩ := test (x : k)
  let : Algebra.IsAlgebraic l (κ P) := residue_algebraic dL P
  let j : κ P →ₐ[l] D := IsAlgClosed.lift
  have hy_value : (y : k) = 1 - (x : k) := by linear_combination hxy
  have hy : Over (C.π P) (f' : K) (y : k) := by
    rw [hff', hy_value]
    exact RationalGeneral.PhaseRelationProof.complement_fibre _ hx
  obtain ⟨hgv, hgc⟩ := fibre I J ψ C P f x g N hg hx
  obtain ⟨hhv, hhc⟩ := fibre I J ψ C P f' y h N hh hy
  have hclass {z : κ P} {w : VOf J}
      (hz : cl (inField (κ P) J) z = N • basePush J (κ P) w) :
      cl (inField D J) (j z) = N • basePush J D w := by
    rw [← map_nsmul] at hz
    rw [push_residue J P j hz, map_nsmul]
  obtain ⟨a, ha, hac⟩ := exists_root hN
    ((map_ne_zero j).2 (RationalGeneral.PhaseRelationProof.value_ne_zero P hgv)) (hclass hgc)
  obtain ⟨b, hb, hbc⟩ := exists_root hN
    ((map_ne_zero j).2 (RationalGeneral.PhaseRelationProof.value_ne_zero P hhv)) (hclass hhc)
  refine ⟨a, b, hac, hbc, ?_⟩
  rw [hF, ha, hb]
  exact evalPair_value_eq_zero P i j.toRingHom (RingHom.ext j.commutes)
    ((P.val.valuation_le_one_iff _).mp hgv.le) ((P.val.valuation_le_one_iff _).mp hhv.le) hR

end PhaseRelationProof

open RationalGeneral (Point Over exists_over)
open PhaseRelationProof

/-- Use simultaneous evaluations at matched horizontal fibres to produce one
polynomial relation for the transported complementary pairs of constants.
See Parts B2–B4 of `notes/relative-general.md`. Proof package C. -/
theorem relationOfMatches [Algebra k K] [Algebra l L] (I : Subgroup kˣ) (J : Subgroup lˣ)
    (dK : Algebra.trdeg k K = 1) (dL : Algebra.trdeg l L = 1) (hl : IsIntegrallyClosedIn l L)
    (ψ : VOf (inField K I) ≃ₗ[ℚ] VOf (inField L J)) (C : Matches I J ψ) :
    Relation I J C.α := by
  have htr : Algebra.Transcendental k K :=
    trdeg_ne_zero_iff.mp (by rw [dK]; exact one_ne_zero)
  obtain ⟨t, ht⟩ := htr.transcendental
  let f := Units.mk0 t ht.ne_zero
  let f' := Units.mk0 (1 - t) (fun h ↦ ht ((sub_eq_zero.mp h) ▸ isAlgebraic_one))
  obtain ⟨N, g, h, hN, hg, hh⟩ :=
    exists_pair (ψ (cl (inField K I) (f : K))) (ψ (cl (inField K I) (f' : K)))
  have hgtr : Transcendental l (g : L) := by
    intro hAlg
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hAlg.isIntegral
    obtain ⟨Q, hQ⟩ := exists_over ht 0
    let P := C.π.symm Q
    have hgval : P.val.valuation (g : L) = 1 := by
      have hc0 : c ≠ 0 := fun h₀ ↦ g.ne_zero (by rw [← hc, h₀, map_zero])
      rw [← hc]
      exact Valuation.IsTrivialOn.eq_one _ hc0
    have hgzero : cl P.val.unitGroup (g : L) = 0 := by
      rw [cl_unit]
      exact VOf.cls_eq_zero_of_mem ((P.val.mem_unitGroup_iff _).2 hgval)
    have he := C.value_comm P f g N hg
    rw [hgzero, ← Nat.cast_smul_eq_nsmul ℚ, eq_comm, smul_eq_zero] at he
    have hz := he.resolve_left (Nat.cast_ne_zero.mpr hN.ne')
    rw [← map_zero (C.values P), (C.values P).injective.eq_iff, cl_unit,
      VOf.cls_eq_zero_iff] at hz
    obtain ⟨m, hm, hfm⟩ := hz
    have hval := ((C.π P).val.mem_unitGroup_iff _).1 hfm
    have hsmall : (C.π P).val.valuation (f : K) < 1 := by
      rw [show C.π P = Q from C.π.apply_symm_apply Q]
      change Q.val.valuation t < 1
      simpa only [Over, map_zero, sub_zero] using hQ
    rw [Units.val_pow_eq_pow_val, map_pow] at hval
    exact (pow_lt_one₀ zero_le hsmall hm.ne').ne hval
  refine PhaseRelationProof.of_tests I J C dL rfl (fun x ↦ ?_) hN hgtr hg hh
  obtain ⟨Q, hQ⟩ := exists_over ht x
  refine ⟨C.π.symm Q, ?_⟩
  rw [C.π.apply_symm_apply]
  exact hQ

end MilnorAlgDep.Kronecker.RationalRelative
