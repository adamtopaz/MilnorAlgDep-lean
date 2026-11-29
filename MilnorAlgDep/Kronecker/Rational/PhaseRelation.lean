module

public import Mathlib.RingTheory.Polynomial.ContentIdeal
public import MilnorAlgDep.Kronecker.PolynomialPair.Descent
public import MilnorAlgDep.Kronecker.Rational.Fiber
public import MilnorAlgDep.Kronecker.Rational.General.Geometry

/-!
# A polynomial relation on transported constant classes

Lemma 2 of `notes/rational-curves.md` and §2 of `notes/rational-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open RationalCurve

open MvPolynomial

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

namespace PhaseRelationProof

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
private theorem exists_evalPair_ne_zero (i : l →+* D) {J : Polynomial (Polynomial l)}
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

/-- An `N`-th root of a representative for `N • v` represents `v`. -/
private theorem exists_pow_representative {N : ℕ} (hN : 0 < N) {z : D} (hz : z ≠ 0)
    {v : VQ D} (hclass : ratCls z = N • v) :
    ∃ a : Dˣ, (a : D) ^ N = z ∧ ratCls (a : D) = v := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq z hN
  have ha₀ : a ≠ 0 := fun h ↦ hz (by rw [← ha, h, zero_pow hN.ne'])
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨Units.mk0 a ha₀, ha, ?_⟩
  change ratCls a = v
  simpa only [← ha, ratCls_pow, ← Nat.cast_smul_eq_nsmul ℚ, smul_right_inj hNq] using hclass

/-- The reduction of a valuation unit is a unit in the residue field. -/
theorem value_ne_zero (P : Point l L) {g : Lˣ} (hg : P.val.valuation g = 1) :
    value P g ≠ 0 := by
  have hmem := (P.val.valuation_le_one_iff (g : L)).mp hg.le
  rw [(value_spec P).1 (g : L) hmem]
  exact (((P.val.valuation_eq_one_iff ⟨g, hmem⟩).mpr hg).map
    (IsLocalRing.residue P.val)).ne_zero

/-- Embedding a residue class into the common target transports the base coefficients by `i`. -/
theorem push_residue_class (P : Point l L) {i : l →+* D} (j : κ P →+* D)
    (hj : j.comp (algebraMap l (κ P)) = i) {z : κ P} {w : VQ l}
    (hz : ratCls z = push (algebraMap l (κ P)) w) : ratCls (j z) = push i w := by
  rw [← push_ratCls, hz, ← LinearMap.comp_apply]
  simp only [push, VOf.mapRingHom_comp, hj]

/-- Clear the same positive denominator for each of two rational multiplicative classes. -/
theorem exists_pair_representatives (v w : VQ L) :
    ∃ (N : ℕ) (g h : Lˣ), 0 < N ∧ ratCls (g : L) = N • v ∧ ratCls (h : L) = N • w := by
  obtain ⟨m, g, hm, hg⟩ := VOf.exists_nsmul_eq_cls v
  obtain ⟨n, h, hn, hh⟩ := VOf.exists_nsmul_eq_cls w
  refine ⟨m * n, g ^ n, h ^ m, Nat.mul_pos hm hn, ?_, ?_⟩
  · rw [Units.val_pow_eq_pow_val, ratCls_pow, ratCls_units, ← hg, smul_smul, Nat.mul_comm n m]
  · rw [Units.val_pow_eq_pow_val, ratCls_pow, ratCls_units, ← hh, smul_smul]

/-- Transport across the constant square preserves transcendence of representatives of
nonzero multiples of rational classes. -/
theorem transcendental_of_transport {ψ : VQ K ≃ₗ[ℚ] VQ L} {α : VQ k ≃ₗ[ℚ] VQ l}
    (commutes : ∀ w, ψ (push (algebraMap k K) w) = push (algebraMap l L) (α w))
    (el : IsIntegrallyClosedIn l L) {f : K} (hf : Transcendental k f)
    {g : L} {N : ℕ} (hN : 0 < N) (hg : ratCls g = N • ψ (ratCls f)) :
    Transcendental l g := by
  intro hAlg
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hAlg.isIntegral
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let v := (N : ℚ)⁻¹ • ratCls c
  have hv : push (algebraMap l L) v = ψ (ratCls f) := by
    change push (algebraMap l L) ((N : ℚ)⁻¹ • ratCls c) = ψ (ratCls f)
    rw [map_smul, push_ratCls, hc, hg, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ hNq, one_smul]
  have hfconst : push (algebraMap k K) (α.symm v) = ratCls f := by
    apply ψ.injective
    rw [commutes, LinearEquiv.apply_symm_apply, hv]
  obtain ⟨Q, hQ⟩ := exists_over hf 0
  have hsmall : Q.val.valuation f < 1 := by simpa only [Over, map_zero, sub_zero] using hQ
  let u := Units.mk0 f hf.ne_zero
  exact hsmall.ne ((vq_eq_zero Q u).mp (vq_eq_zero_of_mem_constants Q ⟨α.symm v, hfconst⟩))

/-- A fibre of a function is a fibre of its complement at the complementary value. -/
theorem complement_fibre (Q : Point k K) {f : K} {e : k} (h : Over Q f e) :
    Over Q (1 - f) (1 - e) := by
  change Q.val.valuation (1 - f - algebraMap k K (1 - e)) < 1
  rw [map_sub (algebraMap k K), map_one, show 1 - f - (1 - algebraMap k K e) =
    -(f - algebraMap k K e) by ring, Valuation.map_neg]
  exact h

end PhaseRelationProof

open PhaseRelationProof

variable {ψ : VQ K ≃ₗ[ℚ] VQ L}

/-- §2 of `notes/rational-general.md` (WP5). Fibre tests for a fixed pair of representatives give
the polynomial phase relation on constants. -/
theorem phase_of_tests {α : VQ k ≃ₗ[ℚ] VQ l} (i : l →+* D)
    {f : K} {g h : Lˣ} {N : ℕ} (hN : 0 < N) (hg : ratCls (g : L) = N • ψ (ratCls f))
    (hh : ratCls (h : L) = N • ψ (ratCls (1 - f))) (hgtr : Transcendental l (g : L))
    (hL : Algebra.trdeg l L = 1)
    (test : ∀ e : k, ∃ (Q : Point k K) (P : Point l L) (j : κ P →+* D),
      Over Q f e ∧ FibreRule ψ α Q P ∧ j.comp (algebraMap l (κ P)) = i) :
    PhaseRelation α i := by
  obtain ⟨J, hJprim, hJ⟩ := exists_primitive_relation hL hgtr (h : L)
  let F := evalPair (MvPolynomial.C : l →+* MvPolynomial (Fin 2) l) (X 0 ^ N) (X 1 ^ N) J
  have hF (x y : D) : eval₂ i ![x, y] F = evalPair i (x ^ N) (y ^ N) J := by
    have heval := DFunLike.congr_fun
      (comp_evalPair (MvPolynomial.C : l →+* MvPolynomial (Fin 2) l) (eval₂Hom i ![x, y])
        (X 0 ^ N) (X 1 ^ N)) J
    have hi : (eval₂Hom i ![x, y]).comp (MvPolynomial.C : l →+* MvPolynomial (Fin 2) l) = i :=
      RingHom.ext fun c ↦ eval₂_C _ _ c
    simpa only [F, hi, RingHom.comp_apply, coe_eval₂Hom, map_pow, eval₂_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] using heval
  have hvert (z : D) : ∃ w : D, eval₂ i ![z, w] F ≠ 0 := by
    obtain ⟨t, ht⟩ := exists_evalPair_ne_zero i hJprim (z ^ N)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq t hN
    exact ⟨w, by rwa [hF, hw]⟩
  refine ⟨F, fun hzero ↦ ?_, hvert, ?_⟩
  · obtain ⟨w, hw⟩ := hvert 0
    exact hw (by rw [hzero, eval₂_zero])
  intro x y hxy
  obtain ⟨Q, P, j, hx, rule, hj⟩ := test (x : k)
  have hy_value : (y : k) = 1 - (x : k) := by linear_combination hxy
  have hy : Over Q (1 - f) (y : k) :=
    hy_value.symm ▸ complement_fibre Q hx
  obtain ⟨hgv, hgc⟩ := rule f x g N hg hx
  obtain ⟨hhv, hhc⟩ := rule (1 - f) y h N hh hy
  have hclass {z : κ P} {w : VQ l}
      (hz : ratCls z = push (algebraMap l (κ P)) (N • w)) :
      ratCls (j z) = N • push i w :=
    (push_residue_class P j hj hz).trans (map_nsmul (push i) N w)
  obtain ⟨a, ha, hac⟩ := exists_pow_representative hN
    (map_ne_zero j |>.2 (value_ne_zero P hgv)) (hclass hgc)
  obtain ⟨b, hb, hbc⟩ := exists_pow_representative hN
    (map_ne_zero j |>.2 (value_ne_zero P hhv)) (hclass hhc)
  refine ⟨a, b, hac, hbc, ?_⟩
  rw [hF, ha, hb]
  exact evalPair_value_eq_zero P i j hj
    ((P.val.valuation_le_one_iff _).mp hgv.le) ((P.val.valuation_le_one_iff _).mp hhv.le) hJ

end MilnorAlgDep.Kronecker.RationalGeneral

namespace MilnorAlgDep.Kronecker.RationalCurve

open TauCeti
open RationalGeneral (ofPlace phase_of_tests fibre_rule_of_curve κ Over)
open RationalGeneral.PhaseRelationProof (exists_pair_representatives transcendental_of_transport)

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- Lemma 2 of `notes/rational-curves.md` (WP1). Transporting a pencil
gives one polynomial relation on all unit pairs summing to one, up to roots of unity. -/
theorem phaseRelation_of_horizontal [CharZero k]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    {ψ : VQ K ≃ₗ[ℚ] VQ L} (C : Horizontal (k := k) (l := l) ψ) (i : l →+* D) :
    PhaseRelation C.α i := by
  obtain ⟨f, hf⟩ := hK.exists_transcendental
  let DK := functionFieldCurveData k K hK ek
  have hfconst : f ∉ FunctionFieldCurve.constants k K := by
    rintro ⟨c, rfl⟩
    exact hf (isAlgebraic_algebraMap c)
  obtain ⟨N, g, h, hN, hg, hh⟩ :=
    exists_pair_representatives (ψ (ratCls f)) (ψ (ratCls (1 - f)))
  have hgtr := transcendental_of_transport C.commutes el hf hN hg
  refine phase_of_tests i hN hg hh hgtr hL.trdeg_eq_one ?_
  intro e
  have hnotconst : f - algebraMap k K e ∉ FunctionFieldCurve.constants k K := by
    intro hmem
    exact hfconst (by
      simpa only [sub_add_cancel] using
        add_mem hmem (FunctionFieldCurve.algebraMap_mem_constants e))
  obtain ⟨Q, hQ⟩ := CurveData.exists_v_lt_one (D := DK) hnotconst
  let P := C.π.symm Q
  have hover : Over (ofPlace (C.π P)) f e := by
    change (C.π (C.π.symm Q)).integers.valuation (f - algebraMap k K e) < 1
    rw [Equiv.apply_symm_apply, Place.integers_def,
      ← Q.valuation.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one]
    exact hQ
  let : Algebra l D := i.toAlgebra
  let : FiniteDimensional l P.ResidueField := P.finiteDimensional_residueField hL
  let j : P.ResidueField →ₐ[l] D := IsAlgClosed.lift
  exact ⟨ofPlace (C.π P), ofPlace P, j.toRingHom, hover, fibre_rule_of_curve C P,
    RingHom.ext fun x ↦ j.commutes x⟩

end MilnorAlgDep.Kronecker.RationalCurve
