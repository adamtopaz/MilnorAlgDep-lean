module

public import MilnorAlgDep.Kronecker.Rational.CurveInterfaces
public import MilnorAlgDep.Kronecker.Rational.FunctionField
public import MilnorAlgDep.Kronecker.Rational.Theorem
public import MilnorAlgDep.Kronecker.Integral.FunctionField.Main
public import MilnorAlgDep.Kronecker.Rational.General.Evaluation
public import MilnorAlgDep.Kronecker.Rational.General.Geometry

/-!
# Fibre correspondence and specialization along places

Lemmas 1 and 6 of `notes/rational-curves.md`, with adapters for the valuation-ring
and sampling interfaces of `notes/rational-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalCurve

open Filter TauCeti

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- The rational constant submodule is the image of the base field's rational classes. -/
theorem push_range_constants :
    LinearMap.range (push (algebraMap l L)) =
      constSubmodule (FunctionFieldCurve.constants l L) := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨n, a, hn, ha⟩ := VOf.exists_nsmul_eq_cls w
    refine mem_constSubmodule_iff.mpr
      ⟨n, hn, Units.map (algebraMap l L) a,
        FunctionFieldCurve.algebraMap_mem_constants (a : l), ?_⟩
    rw [← map_nsmul, ha, VOf.mapRingHom_cls]
  · intro hv
    obtain ⟨n, hn, a, ha, hv⟩ := mem_constSubmodule_iff.mp hv
    obtain ⟨c, hc⟩ := FunctionFieldCurve.mem_constants.mp ha
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    refine ⟨(n : ℚ)⁻¹ • ratCls c, ?_⟩
    rw [map_smul, push_ratCls, hc, ratCls_units, ← hv, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_smul, inv_mul_cancel₀ hnq, one_smul]

/-- Reduction at a place commutes with powers of regular functions. -/
private theorem value_pow_of_mem (P : Place l L) {a : L} (ha : a ∈ P.integers) (m : ℕ) :
    value P (a ^ m) = value P a ^ m := by
  rw [value_of_mem P (pow_mem ha m), value_of_mem P ha]
  exact map_pow (IsLocalRing.residue P.integers) ⟨a, ha⟩ m

/-- For units at a place, equality of rational unit parts implies equality of residue classes. -/
private theorem ratCls_value_eq_of_unitQ_eq [CharZero l] (hL : IsFunctionField l L)
    (el : IsIntegrallyClosedIn l L) (P : Place l L) (a b : Lˣ)
    (ha : P.valuation a = 1) (hb : P.valuation b = 1)
    (h : (functionFieldCurveData l L hL el).unitQ P (ratCls (a : L)) =
      (functionFieldCurveData l L hL el).unitQ P (ratCls (b : L))) :
    ratCls (value P a) = ratCls (value P b) := by
  rw [ratCls_units, ratCls_units, CurveData.unitQ_cls, CurveData.unitQ_cls, ← sub_eq_zero,
    ← VOf.cls_div, VOf.cls_eq_zero_iff] at h
  obtain ⟨m, hm, hprincipal⟩ := h
  have hv : P.valuation (((a : L) / b) ^ m - 1) < 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, functionFieldCurveData_v] using
      CurveData.mem_oneUnits.mp hprincipal
  have hdiff : P.valuation ((a : L) ^ m - (b : L) ^ m) < 1 := by
    rw [show (a : L) ^ m - (b : L) ^ m =
        (((a : L) / b) ^ m - 1) * (b : L) ^ m by
          rw [sub_mul, one_mul, ← mul_pow, div_mul_cancel₀ _ b.ne_zero],
      map_mul, map_pow, hb, one_pow, mul_one]
    exact hv
  have ha' := P.mem_integers_iff.mpr ha.le
  have hb' := P.mem_integers_iff.mpr hb.le
  have ham := pow_mem ha' m
  have hbm := pow_mem hb' m
  have hzero := (value_eq_zero_iff P (sub_mem ham hbm)).mpr hdiff
  rw [value_of_mem P (sub_mem ham hbm),
    show (⟨(a : L) ^ m - (b : L) ^ m, sub_mem ham hbm⟩ : P.integers) =
      ⟨(a : L) ^ m, ham⟩ - ⟨(b : L) ^ m, hbm⟩ from rfl,
    map_sub, sub_eq_zero, ← value_of_mem P ham, ← value_of_mem P hbm,
    value_pow_of_mem P ha', value_pow_of_mem P hb'] at hzero
  have hcls := congrArg ratCls hzero
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  simpa only [ratCls_pow, ← Nat.cast_smul_eq_nsmul ℚ, smul_right_inj hmq] using hcls

/-- Lemma 1 of `notes/rational-curves.md` (WP1). A graded isomorphism induces
the place and constant correspondence with its residue identity. -/
theorem horizontal_of_graded [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ k]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : MilnorKQ.IsGraded φ.toAlgHom) :
    Nonempty (Horizontal (k := k) (l := l) (MilnorKQ.degOneEquiv φ hφ)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap l L).injective
  let DK := functionFieldCurveData k K hK ek
  let DL := functionFieldCurveData l L hL el
  let ψ := MilnorKQ.degOneEquiv φ hφ
  have hψ : IsRatTameCompatible DL ψ.toLinearMap :=
    MilnorKQ.isRatTameCompatible_degOne hφ _
  have hψ' : IsRatTameCompatible DK ψ.symm.toLinearMap :=
    MilnorKQ.isRatTameCompatible_degOne hφ.symm _
  have hc := map_mem_constSubmodule_iff_mem_of_bijective DL ψ DK hψ
    fun _ ↦ FunctionFieldCurve.isAlgebraic_of_mem_constants
  obtain ⟨C⟩ := exists_ratLocalCorrespondence DK DL
    (functionFieldCurveData_allPlaces k K hK ek) (functionFieldCurveData_allPlaces l L hL el)
    ψ hψ hψ' hc
  let A := LinearMap.range (push (algebraMap k K))
  let B := LinearMap.range (push (algebraMap l L))
  have hA : A = constSubmodule (FunctionFieldCurve.constants k K) := push_range_constants
  have hB : B = constSubmodule (FunctionFieldCurve.constants l L) := push_range_constants
  have hab : A.map ψ.toLinearMap = B := by
    ext v
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hB.symm ▸ (hc w).2 (hA ▸ hw)
    · intro hv
      refine ⟨ψ.symm v, ?_, ψ.apply_symm_apply v⟩
      rw [hA, ← hc, ψ.apply_symm_apply]
      exact hB ▸ hv
  let eA : VQ k ≃ₗ[ℚ] A := LinearEquiv.ofInjective _ (push_injective (algebraMap k K))
  let eB : VQ l ≃ₗ[ℚ] B := LinearEquiv.ofInjective _ (push_injective (algebraMap l L))
  let eAB := (ψ.submoduleMap A).trans (LinearEquiv.ofEq _ _ hab)
  let α := eA.trans (eAB.trans eB.symm)
  have hα (v : VQ k) : ψ (push (algebraMap k K) v) = push (algebraMap l L) (α v) := by
    exact congrArg Subtype.val (eB.apply_symm_apply (eAB (eA v))).symm
  refine ⟨{ π := C.equiv, α := α, commutes := hα, residue := ?_ }⟩
  intro P f e g N hg he
  change ratCls (g : L) = N • ψ.toLinearMap (ratCls f) at hg
  change (C.π P).valuation (f - algebraMap k K (e : k)) < 1 at he
  have he1 : (C.π P).valuation (algebraMap k K (e : k)) = 1 :=
    (C.π P).isTrivialOn.eq_one _ e.ne_zero
  have hf1 : (C.π P).valuation f = 1 :=
    ((C.π P).valuation.map_eq_of_sub_lt (by simpa only [he1] using he)).trans he1
  have hf0 : f ≠ 0 := by
    intro hf
    simp [hf] at hf1
  have hord : DL.ordQ P (ratCls (g : L)) = 0 := by
    rw [hg, map_nsmul, C.ordQ_map, CurveData.ordQ_ratCls,
      (CurveData.ord_eq_zero_iff hf0).mpr hf1, Int.cast_zero, mul_zero, nsmul_zero]
  have hg1 : P.valuation g = 1 := by
    rw [CurveData.ordQ_ratCls, Int.cast_eq_zero] at hord
    exact (CurveData.ord_eq_zero_iff g.ne_zero).mp hord
  refine ⟨hg1, ?_⟩
  have hunit : DL.unitQ P (ψ.toLinearMap (ratCls f)) =
      DL.unitQ P (push (algebraMap l L) (α (ratCls (e : k)))) := by
    rw [← hα, push_ratCls]
    exact C.unitQ_map_ratCls_eq P he1 he
  obtain ⟨m, c, hm, hmc⟩ := VOf.exists_nsmul_eq_cls (N • α (ratCls (e : k)))
  rw [← ratCls_units] at hmc
  have hcompare : DL.unitQ P (ratCls ((g : L) ^ m)) =
      DL.unitQ P (ratCls (algebraMap l L (c : l))) := by
    rw [ratCls_pow, ← push_ratCls, ← hmc, hg]
    simp only [map_nsmul, hunit]
  let d : Lˣ := Units.map (algebraMap l L).toMonoidHom c
  have hd : P.valuation d = 1 := P.isTrivialOn.eq_one _ c.ne_zero
  have hres := ratCls_value_eq_of_unitQ_eq hL el P (g ^ m) d
    (by rw [Units.val_pow_eq_pow_val, map_pow, hg1, one_pow]) hd hcompare
  have hreg : (g : L) ∈ P.integers := P.mem_integers_iff.mpr hg1.le
  change ratCls (value P ((g : L) ^ m)) =
    ratCls (value P (algebraMap l L (c : l))) at hres
  rw [value_pow_of_mem P hreg, ratCls_pow, value_algebraMap, ← push_ratCls, ← hmc,
    map_nsmul] at hres
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  simpa only [← Nat.cast_smul_eq_nsmul ℚ, smul_right_inj hmq] using hres

/-- Lemma 1 of `notes/rational-curves.md` in the inverse direction (WP0, from WP1's
`horizontal_of_graded` applied to the graded inverse). -/
theorem horizontal_of_graded_symm [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : MilnorKQ.IsGraded φ.toAlgHom) :
    Nonempty (Horizontal (k := l) (l := k) (MilnorKQ.degOneEquiv φ hφ).symm) :=
  horizontal_of_graded hL hK el ek φ.symm hφ.symm

end MilnorAlgDep.Kronecker.RationalCurve

namespace MilnorAlgDep.Kronecker.RationalGeneral

open Filter RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

variable {ψ : VQ K ≃ₗ[ℚ] VQ L}

/-- The horizontal point underlying a function-field place. Used in §§1 and 6 of
`notes/rational-general.md`. -/
def ofPlace (p : TauCeti.Place k K) : Point k K :=
  ⟨p.integers, p.integers_ne_top,
    ⟨fun _ ha ↦ ValuationExt.valuation_algebraMap_eq_one p.algebraMap_mem_integers ha⟩⟩

/-- §1 of `notes/rational-general.md` (WP4). The underlying valuation ring of the associated
point is the place's valuation ring. -/
theorem ofPlace_val (p : TauCeti.Place k K) : (ofPlace p).val = p.integers := rfl

/-- §1 of `notes/rational-general.md` (WP4). Function-field places are in bijection with
horizontal points. -/
theorem ofPlace_bijective (hK : TauCeti.IsFunctionField k K) :
    Function.Bijective (ofPlace (k := k) (K := K)) := by
  refine ⟨fun p q h ↦ TauCeti.Place.integers_injective (congrArg Subtype.val h), fun P ↦ ?_⟩
  obtain ⟨p, hp⟩ := FunctionFieldCurve.exists_integers_eq hK P.val P.property.1
    P.val.algebraMap_mem_of_isTrivialOn
  exact ⟨p, Subtype.ext hp⟩

/-- Both evaluations use the residue field of the same valuation ring. -/
private theorem fiber_value_ofPlace (P : TauCeti.Place l L) (z : L) :
    value (ofPlace P) z = RationalCurve.value P z := rfl

/-- The point and curve residue embeddings of constants agree. -/
private theorem fiber_algebraMap_ofPlace (P : TauCeti.Place l L) :
    algebraMap l (κ (ofPlace P)) = algebraMap l P.ResidueField := by
  refine RingHom.ext fun c ↦ ?_
  exact ((value_spec (ofPlace P)).2 c).symm.trans
    ((fiber_value_ofPlace P (algebraMap l L c)).trans (value_algebraMap P c))

/-- The canonical valuation of the point is equivalent to the curve valuation. -/
private theorem fiber_valuation_equiv (P : TauCeti.Place l L) :
    P.valuation.IsEquiv (ofPlace P).val.valuation := by
  change P.valuation.IsEquiv P.integers.valuation
  rw [P.integers_def]
  exact P.valuation.isEquiv_valuation_valuationSubring

/-- Finite support of a function on a curve gives eventual regularity at distinct places. -/
private theorem fiber_eventually_mem_of_injective_places (hL : TauCeti.IsFunctionField l L)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (P : ℕ → TauCeti.Place l L)
    (hP : Function.Injective P) (z : L) : ∀ᶠ n in (U : Filter ℕ), z ∈ (ofPlace (P n)).val := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact Eventually.of_forall fun n ↦ zero_mem (P n).integers
  have hfinite := FunctionFieldCurve.finite_mulSupport_valuation hL hz
  refine hU ((eventually_cofinite.mpr (hfinite.preimage hP.injOn)).mono ?_)
  intro n hn
  exact (P n).mem_integers_iff.mpr hn.le

/-- §1 of `notes/rational-general.md` (WP4). The curve fibre identity agrees with the
valuation-ring fibre rule. -/
theorem fibre_rule_of_curve {ψ : VQ K ≃ₗ[ℚ] VQ L}
    (C : RationalCurve.Horizontal (k := k) (l := l) ψ) (P : TauCeti.Place l L) :
    FibreRule ψ C.α (ofPlace (C.π P)) (ofPlace P) := by
  intro f e g N hg he
  have he' : (C.π P).valuation (f - algebraMap k K (e : k)) < 1 :=
    (fiber_valuation_equiv (C.π P)).lt_one_iff_lt_one.2 he
  obtain ⟨hunit, hres⟩ := C.residue P f e g N hg he'
  refine ⟨(fiber_valuation_equiv P).eq_one_iff_eq_one.1 hunit, ?_⟩
  rw [fiber_value_ofPlace P, fiber_algebraMap_ofPlace P]
  exact hres

/-- §6 of `notes/rational-general.md` (WP4). A curve correspondence supplies a sample at distinct
constant values of a nonconstant parameter. -/
theorem sample_of_curve (hK : TauCeti.IsFunctionField k K)
    (hL : TauCeti.IsFunctionField l L) (ek : IsIntegrallyClosedIn k K)
    (C : RationalCurve.Horizontal (k := k) (l := l) ψ) {f : K}
    (hf : f ∉ (algebraMap k K).fieldRange) {e : ℕ → k} (he : Function.Injective e)
    (i : l →+* D) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    Nonempty (Sample ψ C.α f e i U) := by
  have hftr : Transcendental k f := fun ha ↦
    hf (IsIntegrallyClosedIn.algebraMap_eq_of_integral ha.isIntegral)
  have hzero (n : ℕ) :
      ∃ Q : TauCeti.Place k K, Q.valuation (f - algebraMap k K (e n)) < 1 := by
    obtain ⟨Q, hQ⟩ := exists_over hftr (e n)
    obtain ⟨p, rfl⟩ := (ofPlace_bijective hK).2 Q
    exact ⟨p, (fiber_valuation_equiv p).lt_one_iff_lt_one.2 hQ⟩
  choose Q hQ using hzero
  let P (n : ℕ) : TauCeti.Place l L := C.π.symm (Q n)
  have hPinj : Function.Injective P := by
    intro n m hnm
    apply he
    have hplaces : Q n = Q m := C.π.symm.injective hnm
    have hlt : (Q n).valuation (algebraMap k K (e m - e n)) < 1 := by
      rw [map_sub, show algebraMap k K (e m) - algebraMap k K (e n) =
        (f - algebraMap k K (e n)) - (f - algebraMap k K (e m)) by ring]
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt (hQ n) (hplaces.symm ▸ hQ m))
    by_contra hne
    rw [(Q n).isTrivialOn.eq_one _ (sub_ne_zero.mpr (Ne.symm hne))] at hlt
    exact lt_irrefl _ hlt
  let : Algebra l D := i.toAlgebra
  let j (n : ℕ) : (P n).ResidueField →ₐ[l] D := by
    letI := (P n).finiteDimensional_residueField hL
    exact IsAlgClosed.lift
  have hj (n : ℕ) : (j n).toRingHom.comp (algebraMap l (κ (ofPlace (P n)))) = i := by
    rw [fiber_algebraMap_ofPlace]
    exact RingHom.ext (j n).commutes
  obtain ⟨J, hJ, hJc⟩ := specialize_of_eventually_mem U (fun n ↦ ofPlace (P n))
    (fiber_eventually_mem_of_injective_places hL U hU P hPinj) i (fun n ↦ (j n).toRingHom) hj
  refine ⟨{ Q := fun n ↦ ofPlace (Q n), P := fun n ↦ ofPlace (P n)
            over := fun n ↦ (fiber_valuation_equiv (Q n)).lt_one_iff_lt_one.1 (hQ n)
            rule := fun n ↦ ?_
            j := fun n ↦ (j n).toRingHom, extends_i := hj, J := J, eval_J := hJ, const_J := hJc }⟩
  simpa only [P, Equiv.apply_symm_apply] using fibre_rule_of_curve C (P n)

end MilnorAlgDep.Kronecker.RationalGeneral

namespace MilnorAlgDep.Kronecker.RationalCurve

open Filter TauCeti RationalGeneral

variable {l L : Type*} [Field l] [Field L] [Algebra l L]

/-- Lemma 6 of `notes/rational-curves.md` (WP1). Evaluation at distinct places
induces a field embedding into the ultrapower over the diagonal constants. -/
theorem specialize_injective_places (hL : IsFunctionField l L) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (P : ℕ → Place l L) (hP : Function.Injective P)
    (i : l →+* D) (j : ∀ n, (P n).ResidueField →+* D)
    (hj : ∀ n, (j n).comp (algebraMap l (P n).ResidueField) = i) :
    ∃ S : L →+* Ω U, (∀ z : L, S z = ((fun n ↦ j n (value (P n) z)) : Ω U)) ∧
      S.comp (algebraMap l L) = (PolynomialPair.constHom U D).comp i := by
  have hj' (n : ℕ) : (j n).comp (algebraMap l (κ (ofPlace (P n)))) = i := by
    rw [RationalGeneral.fiber_algebraMap_ofPlace, hj n]
  obtain ⟨J, hJ, hJc⟩ := specialize_of_eventually_mem U (fun n ↦ ofPlace (P n))
    (RationalGeneral.fiber_eventually_mem_of_injective_places hL U hU P hP) i j hj'
  refine ⟨J, fun z ↦ (hJ z).trans ?_, hJc⟩
  apply Germ.coe_eq.mpr (Eventually.of_forall fun n ↦ ?_)
  exact congrArg (j n) (RationalGeneral.fiber_value_ofPlace (P n) z)

end MilnorAlgDep.Kronecker.RationalCurve
