module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import MilnorAlgDep.Heights.Coordinates
public import MilnorAlgDep.Heights.Space

/-!
# Realification of the logarithmic embedding

Logarithmic embedding and realification of the number-field multiplicative group modulo roots of
unity (Lemmas 1–2 of `notes/heights.md`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField IsDedekindDomain
open scoped TensorProduct NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

namespace Realification

/-- Vanishing of the primitive order is equivalent to having valuation one. -/
private theorem ord_zero_iff (v : FinitePlace K) (x : Kˣ) :
    ordAt v x = 0 ↔ valAt v (x : K) = 1 := by
  have hx := (map_ne_zero (valAt v)).mpr x.ne_zero
  unfold ordAt
  rw [neg_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, WithZero.log_one]⟩
  rw [← WithZero.exp_log hx, h, WithZero.exp_zero]

/-- On integral elements the primitive order is the ideal factorization count. -/
private theorem ord_of_integer (v : FinitePlace K) {a : 𝓞 K} (ha : a ≠ 0) :
    ordAt v (Units.mk0 (algebraMap (𝓞 K) K a) (RingOfIntegers.coe_ne_zero_iff.mpr ha)) =
      FractionalIdeal.count K v.maximalIdeal (↑(Ideal.span {a} : Ideal (𝓞 K))) := by
  rw [FractionalIdeal.count_coeIdeal K v.maximalIdeal (by simpa using ha)]
  simp [ordAt, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_if_neg _ ha]

end Realification

open Classical in
/-- One positive exponent principalizes every finite prime ideal. The corresponding generators
have the indicated orders. Part of Lemma 2 of `notes/heights.md` (package W2). -/
theorem principal_powers : ∃ C : ℕ, 0 < C ∧ ∀ v : FinitePlace K, ∃ t : Kˣ,
    ∀ w : FinitePlace K, ordAt w t = if w = v then (C : ℤ) else 0 := by
  let C := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨C, Fintype.card_pos, fun v ↦ ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨v.maximalIdeal.asIdeal,
    mem_nonZeroDivisors_of_ne_zero v.maximalIdeal.ne_bot⟩
  have h : ClassGroup.mk0 (I ^ C) = 1 := by
    rw [map_pow, pow_card_eq_one]
  have hI : (v.maximalIdeal.asIdeal ^ C).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff (I ^ C).property).mp h
  obtain ⟨a, ha⟩ := hI
  change v.maximalIdeal.asIdeal ^ C = Ideal.span {a} at ha
  have ha₀ : a ≠ 0 := by
    intro hzero
    rw [hzero, Ideal.span_singleton_zero] at ha
    exact (pow_ne_zero C v.maximalIdeal.ne_bot) ha
  refine ⟨Units.mk0 (algebraMap (𝓞 K) K a) (RingOfIntegers.coe_ne_zero_iff.mpr ha₀), fun w ↦ ?_⟩
  rw [Realification.ord_of_integer w ha₀, ← ha, FractionalIdeal.coeIdeal_pow,
    FractionalIdeal.count_pow, FractionalIdeal.count_maximal]
  simp only [FinitePlace.maximalIdeal_inj, eq_comm (a := v), mul_ite, mul_one, mul_zero]

/-- Vanishing of all finite orders characterizes the image of the integral unit group. Part of
Lemma 2 of `notes/heights.md` (package W2). -/
theorem unit_kernel (x : Kˣ) : (∀ v, ordAt v x = 0) ↔
    ∃ t : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K).toMonoidHom t = x := by
  simp_rw [Realification.ord_zero_iff]
  constructor
  · intro h
    have h' (v : HeightOneSpectrum (𝓞 K)) : v.valuation K (x : K) = 1 := by
      have hv := h (FinitePlace.equivHeightOneSpectrum.symm v)
      change (FinitePlace.equivHeightOneSpectrum
        (FinitePlace.equivHeightOneSpectrum.symm v)).valuation K (x : K) = 1 at hv
      simpa only [Equiv.apply_symm_apply] using hv
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (x : K)
      (fun v ↦ (h' v).le)
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((x⁻¹ : Kˣ) : K)
      (fun (v : HeightOneSpectrum (𝓞 K)) ↦ by
        rw [Units.val_inv_eq_inv_val, map_inv₀, h' v, inv_one])
    have hab : a * b = 1 := FaithfulSMul.algebraMap_injective (𝓞 K) K (by simp [ha, hb])
    refine ⟨⟨a, b, hab, by rwa [mul_comm]⟩, Units.ext ha⟩
  · rintro ⟨t, rfl⟩ v
    change v.maximalIdeal.valuation K (algebraMap (𝓞 K) K (t : 𝓞 K)) = 1
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.mpr fun ht ↦
      v.maximalIdeal.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ht t.isUnit)

variable (K)

/-- The common kernel of the normalized logarithmic coordinates consists of the roots of unity.
Part of Lemma 1 of `notes/heights.md` (package W2). -/
theorem coord_kernel (x : Kˣ) : (∀ v, coord K x v = 0) ↔ x ∈ Mu K := by
  constructor
  · intro h
    have hfin (v : FinitePlace K) : ordAt v x = 0 := by
      have hv := h (.inl v)
      rw [(finite_coord v).2.2 x, mul_eq_zero, neg_eq_zero,
        or_iff_left (finite_coord v).2.1.ne', Int.cast_eq_zero] at hv
      exact hv
    obtain ⟨t, rfl⟩ := (unit_kernel x).mp hfin
    have ht : NumberField.Units.logEmbedding K (.ofMul t) = 0 := by
      ext w
      have hw := h (.inr w.val)
      have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
      exact (div_eq_zero_iff.mp hw).resolve_right hd
    have ht' := NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff.mp ht
    exact CommGroup.le_comap_torsion _ ht'
  · intro hx v
    obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion x).mp hx)
    have hpow : (x : K) ^ n = 1 := congrArg (fun t : Kˣ ↦ (t : K)) hp
    have hlog (a : AbsoluteValue K ℝ) : Real.log (a (x : K)) = 0 := by
      have he : (n : ℝ) * Real.log (a (x : K)) = 0 := by
        rw [← Real.log_pow, ← map_pow, hpow, map_one, Real.log_one]
      exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    cases v with
    | inl v =>
      have hv : Real.log (v (x : K)) = 0 := hlog v.val
      simp only [coord, hv, zero_div]
    | inr w =>
      have hw : Real.log (w (x : K)) = 0 := hlog w.val
      simp only [coord, hw, mul_zero, zero_div]

/-- The additive logarithmic homomorphism on `G K`. The product formula puts its finitely
supported coordinates in the zero-sum space, and the roots of unity map to zero. Used in “The
logarithmic embedding” in `notes/heights.md`. -/
def logVector : Additive (G K) →+ X (Places K) := by
  let logs (x : Kˣ) : X (Places K) := by
    have hs := (coord_support_sum K x).1
    have hz := (coord_support_sum K x).2
    refine ⟨Finsupp.ofSupportFinite (coord K x) hs, ?_⟩
    rw [LinearMap.mem_ker, Finsupp.linearCombination_apply]
    simpa only [smul_eq_mul, mul_one, Finsupp.sum, Finsupp.ofSupportFinite_support,
      Finsupp.ofSupportFinite_coe, ← finsum_eq_sum _ hs] using hz
  have coord_mul (x y : Kˣ) (v : Places K) : coord K (x * y) v = coord K x v + coord K y v := by
    cases v with
    | inl v =>
      simp only [coord, Units.val_mul, map_mul, Real.log_mul ((map_ne_zero v).mpr x.ne_zero)
        ((map_ne_zero v).mpr y.ne_zero), add_div]
    | inr v =>
      simp only [coord, Units.val_mul, map_mul, Real.log_mul ((map_ne_zero v).mpr x.ne_zero)
        ((map_ne_zero v).mpr y.ne_zero), mul_add, add_div]
  let f : Kˣ →* Multiplicative (X (Places K)) :=
    MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd (logs x)) fun x y ↦ by
      apply Subtype.ext
      ext v
      exact coord_mul x y v
  refine (QuotientGroup.lift (Mu K) f ?_).toAdditiveLeft
  intro x hx
  change logs x = 0
  apply Subtype.ext
  ext v
  exact (coord_kernel K x).mpr hx v

/-- The logarithm of the quotient class of a field unit evaluates to its normalized local
coordinate. Part of Lemma 1 of `notes/heights.md` (package W2). W0 proves this by reduction of
the definition. -/
theorem logVector_mk (x : Kˣ) (v : Places K) :
    (logVector K (.ofMul (x : G K))).val v = coord K x v := rfl

/-- The mass of a logarithmic vector is the absolute logarithmic height of the corresponding
quotient class. Part of Lemma 1 of `notes/heights.md` (package W2). -/
theorem log_mass (x : G K) :
    mass (logVector K (.ofMul x)) = height K le_rfl x := by
  classical
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  have hval : (logVector K (.ofMul (x : G K))).val = coord K x := funext (logVector_mk K x)
  have hs := (coord_support_sum K x).1
  have hp : Function.HasFiniteSupport (fun v ↦ max 0 (coord K x v)) :=
    hs.subset fun v hv he ↦ hv (by simp [he])
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hsum : (∑ᶠ v, max 0 (coord K x v)) = Height.logHeight₁ (x : K) / d := by
    rw [Coordinates.finsum_places K (fun v ↦ max 0 (coord K x v))
      (hp.preimage Sum.inl_injective.injOn),
      NumberField.logHeight₁_eq]
    have hfin (v : FinitePlace K) :
        max 0 (coord K x (.inl v)) = Real.posLog (v (x : K)) / d := by
      simp only [coord, Real.posLog_apply, div_eq_mul_inv]
      rw [max_mul_of_nonneg _ _ (inv_nonneg.mpr hd.le), zero_mul]
    have hinf (w : InfinitePlace K) :
        max 0 (coord K x (.inr w)) = (w.mult * Real.posLog (w (x : K))) / d := by
      simp only [coord, Real.posLog_apply, div_eq_mul_inv]
      rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg w.mult), mul_zero,
        max_mul_of_nonneg _ _ (inv_nonneg.mpr hd.le), zero_mul]
    simp_rw [hfin, hinf, div_eq_mul_inv]
    have hfinite : Function.HasFiniteSupport (fun v : FinitePlace K ↦ Real.posLog (v (x : K))) :=
      (FinitePlace.hasFiniteMulSupport x.ne_zero).subset fun v hv he ↦ hv (by simp [he])
    rw [← finsum_mul' _ _ hfinite, ← Finset.sum_mul, add_comm, add_mul]
  have hz : ∑ v ∈ hs.toFinset, coord K x v = 0 :=
    (finsum_eq_sum _ hs).symm.trans (coord_support_sum K x).2
  have hsub : (fun v ↦ max 0 (coord K x v)).support ⊆ ↑hs.toFinset :=
    fun v hv ↦ hs.mem_toFinset.mpr (fun he ↦ hv (by simp [he]))
  rw [height_mk, abs_height_eq, ← hsum, finsum_eq_sum_of_support_subset _ hsub]
  have hsupport : (logVector K (.ofMul (x : G K))).val.support = hs.toFinset := by
    ext v
    simp [Finsupp.mem_support_iff, hval]
  rw [mass, Finsupp.sum, hsupport]
  calc
    _ = (∑ v ∈ hs.toFinset, (|coord K x v| + coord K x v)) / 2 := by
      rw [Finset.sum_add_distrib, hz, add_zero]
      rfl
    _ = ∑ v ∈ hs.toFinset, max 0 (coord K x v) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rcases le_total 0 (coord K x v) with h | h
      · simp [abs_of_nonneg h, max_eq_right h]
      · simp [abs_of_nonpos h, max_eq_left h]

namespace Realification

variable {K}

open NumberField.Units.dirichletUnitTheorem
open TensorProduct

/-- The tensor with scalar one of the class of a field unit. -/
private def pure : Kˣ →* Multiplicative (RealGroup K) :=
  ((TensorProduct.mk ℤ ℝ (Additive (G K)) 1).toAddMonoidHom.toMultiplicative).comp
    (QuotientGroup.mk' (Mu K))

/-- The integer order as a multiplicative homomorphism into a tagged additive group. -/
private def orderHom (v : FinitePlace K) : Kˣ →* Multiplicative ℤ :=
  MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd (ordAt v x)) fun x y ↦ by
    change ordAt v (x * y) = ordAt v x + ordAt v y
    simp only [ordAt, Units.val_mul, map_mul, WithZero.log_mul
      ((map_ne_zero (valAt v)).mpr x.ne_zero) ((map_ne_zero (valAt v)).mpr y.ne_zero), neg_add]

/-- The finite coordinates restrict to a finitely supported family. -/
private def finitePart : X (Places K) →ₗ[ℝ] (FinitePlace K →₀ ℝ) :=
  (Finsupp.lcomapDomain Sum.inl Sum.inl_injective).comp (Submodule.subtype _)

/-- The infinite coordinates with the distinguished place omitted. -/
private def infinitePart : X (Places K) →ₗ[ℝ] logSpace K :=
  LinearMap.pi fun w ↦ (Finsupp.lapply (.inr w.val)).comp (Submodule.subtype _)

/-- The omitted coordinate is determined by the sum-zero condition. -/
private theorem coordinates_determine (x : X (Places K))
    (hf : finitePart x = 0) (hi : infinitePart x = 0) : x = 0 := by
  classical
  have hfin (v : FinitePlace K) : x.val (.inl v) = 0 := DFunLike.congr_fun hf v
  have hinf (w : InfinitePlace K) (hw : w ≠ w₀) : x.val (.inr w) = 0 :=
    congrFun hi ⟨w, hw⟩
  have hz := x.property
  rw [LinearMap.mem_ker, Finsupp.linearCombination_apply] at hz
  have hsum : (∑ᶠ v, x.val v) = 0 := by
    rw [finsum_eq_sum_of_support_subset (s := x.val.support) _
      x.val.fun_support_eq.le]
    simpa only [Finsupp.sum, smul_eq_mul, mul_one] using hz
  rw [Coordinates.finsum_places K (fun v ↦ x.val v)
    (x.val.hasFiniteSupport.preimage Sum.inl_injective.injOn),
    finsum_eq_zero_of_forall_eq_zero hfin, zero_add,
    Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hsum
  have hsum' : (∑ w : {w : InfinitePlace K // w ≠ w₀}, x.val (.inr w.val)) = 0 :=
    Finset.sum_eq_zero fun w _ ↦ hinf w.val w.property
  rw [hsum', add_zero] at hsum
  apply Subtype.ext
  ext v
  cases v with
  | inl v => exact hfin v
  | inr w =>
    change x.val (.inr w) = 0
    by_cases hw : w = w₀
    · simpa only [hw] using hsum
    · exact hinf w hw

open Classical in
/-- Tensors of the fundamental units and generators of prime powers span the realification. -/
private theorem span_pure (S : Submodule ℝ (RealGroup K))
    (C : ℕ) (hC : 0 < C) (t : FinitePlace K → Kˣ)
    (ht : ∀ v w, ordAt w (t v) = if w = v then (C : ℤ) else 0)
    (hprime : ∀ v, (pure (t v)).toAdd ∈ S)
    (hunit : ∀ j, (pure (Units.map (algebraMap (𝓞 K) K).toMonoidHom
      (NumberField.Units.fundSystem K j))).toAdd ∈ S) : S = ⊤ := by
  classical
  let H : Subgroup Kˣ := S.toAddSubgroup.toSubgroup.comap pure
  have hunits (u : (𝓞 K)ˣ) : Units.map (algebraMap (𝓞 K) K).toMonoidHom u ∈ H := by
    obtain ⟨⟨ζ, e⟩, he, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
    rw [he, map_mul, map_prod]
    refine H.mul_mem ?_ (H.prod_mem fun j _ ↦ ?_)
    · have hz : Units.map (algebraMap (𝓞 K) K).toMonoidHom ζ.val ∈ Mu K :=
        CommGroup.le_comap_torsion _ ζ.property
      change (1 ⊗ₜ[ℤ] Additive.ofMul
        ((Units.map (algebraMap (𝓞 K) K).toMonoidHom ζ.val : Kˣ) : G K)) ∈ S
      rw [(QuotientGroup.eq_one_iff _).mpr hz]
      change (1 ⊗ₜ[ℤ] (0 : Additive (G K))) ∈ S
      rw [TensorProduct.tmul_zero]
      exact S.zero_mem
    · rw [map_zpow]
      exact H.zpow_mem (hunit j) (e j)
  have hpure (x : Kˣ) : (pure x).toAdd ∈ S := by
    let f (v : FinitePlace K) := ordAt v x
    have hf : Function.HasFiniteSupport f := by
      refine (FinitePlace.hasFiniteMulSupport x.ne_zero).subset fun v hv h ↦ hv ?_
      have hc := (finite_coord v).2.2 x
      rw [coord] at hc
      change v (x : K) = 1 at h
      rw [h, Real.log_one, zero_div] at hc
      exact Int.cast_eq_zero.mp (neg_eq_zero.mp
        ((mul_eq_zero.mp hc.symm).resolve_right (finite_coord v).2.1.ne'))
    let p := ∏ v ∈ hf.toFinset, t v ^ f v
    have horder (w : FinitePlace K) : ordAt w p = (C : ℤ) * f w := by
      have hp := map_prod (orderHom w) (fun v ↦ t v ^ f v) hf.toFinset
      apply_fun Multiplicative.toAdd at hp
      change ordAt w p =
        ∑ v ∈ hf.toFinset, (orderHom w (t v ^ f v)).toAdd at hp
      rw [hp]
      have hv (v : FinitePlace K) :
          (orderHom w (t v ^ f v)).toAdd = if w = v then (C : ℤ) * f w else 0 := by
        rw [map_zpow]
        change f v * ordAt w (t v) = _
        rw [ht v w]
        split_ifs with h
        · rw [h, mul_comm]
        · rw [mul_zero]
      simp_rw [hv]
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · have hw : f w = 0 := not_ne_iff.mp (fun hne ↦ h (hf.mem_toFinset.mpr hne))
        rw [hw, mul_zero]
    have hy (v : FinitePlace K) : ordAt v (x ^ C / p) = 0 := by
      have h := map_div (orderHom v) (x ^ C) p
      rw [map_pow] at h
      change ordAt v (x ^ C / p) = (C : ℤ) * f v - ordAt v p at h
      rw [h, horder, sub_self]
    obtain ⟨u, hu⟩ := (unit_kernel _).mp hy
    have hxp : x ^ C ∈ H := by
      have hp : p ∈ H := H.prod_mem fun v _ ↦ H.zpow_mem (hprime v) _
      have h := H.mul_mem (hu ▸ hunits u) hp
      rwa [div_mul_cancel] at h
    change (pure (x ^ C)).toAdd ∈ S at hxp
    rw [map_pow] at hxp
    change C • (pure x).toAdd ∈ S at hxp
    rw [← Nat.cast_smul_eq_nsmul ℝ] at hxp
    have h := S.smul_mem (C : ℝ)⁻¹ hxp
    rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hC.ne')] at h
  apply top_unique
  intro z _
  refine TensorProduct.inductionOn z ?_ (fun _ _ hx hy ↦ S.add_mem hx hy)
  intro r x
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.toMul
  have h : r ⊗ₜ[ℤ] x = r • (pure u).toAdd := by
    calc
      _ = r ⊗ₜ[ℤ] Additive.ofMul (u : G K) :=
        congrArg (fun y : G K ↦ r ⊗ₜ[ℤ] Additive.ofMul y) hu.symm
      _ = _ := by
        change _ = r • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (u : G K))
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact h ▸ S.smul_mem r (hpure u)

/-- The unique linear extension of the logarithm before proving bijectivity. -/
private def tensorLog : RealGroup K →ₗ[ℝ] X (Places K) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun r ↦ r • (logVector K).toIntLinearMap
      map_add' := fun r s ↦ add_smul r s _
      map_smul' := fun r s ↦ mul_smul r s _ }

/-- Evaluation of the linear extension on pure tensors. -/
private theorem tensorLog_tmul (r : ℝ) (x : Additive (G K)) :
    tensorLog (r ⊗ₜ[ℤ] x) = r • logVector K x := rfl

/-- The logarithm on a tensor with scalar one recovers the group logarithm. -/
private theorem tensorLog_pure (x : Kˣ) :
    tensorLog (pure x).toAdd = logVector K (.ofMul (x : G K)) := by
  change tensorLog (1 ⊗ₜ[ℤ] Additive.ofMul (x : G K)) = _
  rw [tensorLog_tmul, one_smul]

/-- Splittings of the finite projection and the remaining infinite coordinates give bijectivity. -/
private theorem tensorLog_bijective : Function.Bijective (tensorLog (K := K)) := by
  classical
  obtain ⟨C, hC, ht⟩ := principal_powers (K := K)
  choose t ht using ht
  let d : ℝ := Module.finrank ℚ K
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let scale (v : FinitePlace K) := -(C : ℝ) * weight v
  have hscale (v : FinitePlace K) : scale v ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hC.ne')) (finite_coord v).2.1.ne'
  -- Scale each prime-power generator to give a single finite coordinate of value one.
  let A : (FinitePlace K →₀ ℝ) →ₗ[ℝ] RealGroup K :=
    Finsupp.linearCombination ℝ fun v ↦ (scale v)⁻¹ • (pure (t v)).toAdd
  -- The unit lattice provides a real basis in the archimedean coordinates that remain.
  let b := (NumberField.Units.basisUnitLattice K).ofZLatticeBasis ℝ
    (NumberField.Units.unitLattice K)
  let u j := Units.map (algebraMap (𝓞 K) K).toMonoidHom (NumberField.Units.fundSystem K j)
  let B : logSpace K →ₗ[ℝ] RealGroup K := b.constr ℝ (fun j ↦ d • (pure (u j)).toAdd)
  let Q := finitePart.comp (tensorLog (K := K))
  let P := infinitePart.comp (tensorLog (K := K))
  have hQ : Q.comp A = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    ext w
    change (finitePart (tensorLog (A (Finsupp.single v a)))) w = Finsupp.single v a w
    rw [show A (Finsupp.single v a) = a • ((scale v)⁻¹ • (pure (t v)).toAdd) from
      Finsupp.linearCombination_single _ _ _]
    rw [map_smul, map_smul, map_smul, map_smul, tensorLog_pure]
    change a * ((scale v)⁻¹ * (logVector K (.ofMul (t v : G K))).val (.inl w)) = _
    rw [logVector_mk, (finite_coord w).2.2, ht v w]
    by_cases h : w = v
    · subst w
      simp only [↓reduceIte, Int.cast_natCast, Finsupp.single_eq_same]
      change a * ((scale v)⁻¹ * scale v) = a
      rw [inv_mul_cancel₀ (hscale v), mul_one]
    · simp [h]
  have hBP : P.comp B = LinearMap.id := by
    apply b.ext
    intro j
    change infinitePart (tensorLog (B (b j))) = b j
    rw [show B (b j) = d • (pure (u j)).toAdd from b.constr_basis ℝ _ _,
      map_smul, map_smul, tensorLog_pure]
    ext w
    change d * (logVector K (.ofMul (u j : G K))).val (.inr w.val) = b j w
    rw [logVector_mk, coord, Module.Basis.ofZLatticeBasis_apply,
      ← NumberField.Units.logEmbedding_fundSystem]
    change d * ((w.val.mult : ℝ) * Real.log (w.val (u j : K)) / d) =
      (w.val.mult : ℝ) * Real.log (w.val (u j : K))
    rw [mul_comm, div_mul_cancel₀ _ hd]
  have hBQ : Q.comp B = 0 := by
    apply b.ext
    intro j
    change finitePart (tensorLog (B (b j))) = 0
    rw [show B (b j) = d • (pure (u j)).toAdd from b.constr_basis ℝ _ _,
      map_smul, map_smul, tensorLog_pure]
    ext w
    change d * (logVector K (.ofMul (u j : G K))).val (.inl w) = 0
    rw [logVector_mk, (finite_coord w).2.2,
      (unit_kernel (u j)).mpr ⟨NumberField.Units.fundSystem K j, rfl⟩ w]
    simp
  have hspan : A.range ⊔ B.range = ⊤ := by
    apply span_pure _ C hC t ht
    · intro v
      apply Submodule.mem_sup_left
      refine ⟨Finsupp.single v (scale v), ?_⟩
      rw [show A (Finsupp.single v (scale v)) = scale v • ((scale v)⁻¹ • (pure (t v)).toAdd)
        from Finsupp.linearCombination_single _ _ _, smul_inv_smul₀ (hscale v)]
    · intro j
      apply Submodule.mem_sup_right
      refine ⟨d⁻¹ • b j, ?_⟩
      rw [map_smul, show B (b j) = d • (pure (u j)).toAdd from b.constr_basis ℝ _ _,
        inv_smul_smul₀ hd]
  have hA a : Q (A a) = a := LinearMap.congr_fun hQ a
  have hB b' : P (B b') = b' := LinearMap.congr_fun hBP b'
  have hB' b' : Q (B b') = 0 := LinearMap.congr_fun hBQ b'
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have hz' : z ∈ A.range ⊔ B.range := hspan.symm ▸ Submodule.mem_top
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b', rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz'
    have ha := congrArg finitePart hz
    change Q (A a + B b') = finitePart 0 at ha
    rw [map_add, hA, hB', add_zero, map_zero] at ha
    subst a
    rw [map_zero, zero_add] at hz ⊢
    have hb := congrArg infinitePart hz
    change P (B b') = infinitePart 0 at hb
    rw [hB, map_zero] at hb
    rw [hb, map_zero]
  · intro x
    -- Match the finite coordinates first, then correct the remaining coordinates by units.
    let a := finitePart x
    let b' := infinitePart (x - tensorLog (A a))
    refine ⟨A a + B b', sub_eq_zero.mp (coordinates_determine _ ?_ ?_)⟩
    · change finitePart (tensorLog (A a + B b') - x) = 0
      rw [map_sub, ← LinearMap.comp_apply, map_add, hA, hB', add_zero, sub_self]
    · change infinitePart (tensorLog (A a + B b') - x) = 0
      rw [map_sub, ← LinearMap.comp_apply, map_add, hB]
      change infinitePart (tensorLog (A a)) + infinitePart (x - tensorLog (A a)) -
        infinitePart x = 0
      rw [map_sub]
      abel

end Realification

/-- There is a unique real-linear equivalence extending the logarithm from pure tensors with
scalar one. Part of Lemma 2 of `notes/heights.md` (package W2). -/
theorem log_realification :
    ∃! E : RealGroup K ≃ₗ[ℝ] X (Places K),
      ∀ x : Additive (G K), E (1 ⊗ₜ[ℤ] x) = logVector K x := by
  let E : RealGroup K ≃ₗ[ℝ] X (Places K) :=
    LinearEquiv.ofBijective Realification.tensorLog (Realification.tensorLog_bijective (K := K))
  have hE (x : Additive (G K)) : E (1 ⊗ₜ[ℤ] x) = logVector K x := by
    change Realification.tensorLog (1 ⊗ₜ[ℤ] x) = logVector K x
    rw [Realification.tensorLog_tmul, one_smul]
  refine ⟨E, hE, fun F hF ↦ ?_⟩
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro r x
  have hr : r ⊗ₜ[ℤ] x = r • ((1 : ℝ) ⊗ₜ[ℤ] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change F (r ⊗ₜ[ℤ] x) = E (r ⊗ₜ[ℤ] x)
  rw [hr, map_smul, map_smul, hF, hE]

end MilnorAlgDep.Heights
