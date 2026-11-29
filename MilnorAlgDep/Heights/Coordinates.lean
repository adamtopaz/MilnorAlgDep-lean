module

public import MilnorAlgDep.Heights.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Number-field coordinates

Product formula, height normalization and recognition of coordinate images, from Lemmas 1 and 6 of
`notes/heights.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField IsDedekindDomain
open scoped NumberField IntermediateField

variable (K : Type*) [Field K] [NumberField K]

namespace Coordinates

open Real Finset
open scoped Real

section Extension

variable {K} {L : Type*} [Field L] [NumberField L] [Algebra K L]

/-- Contract a nonzero prime of the larger ring of integers. -/
private def under (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 K) :=
  ⟨w.asIdeal.under (𝓞 K), inferInstance, Ideal.under_ne_bot _ w.ne_bot⟩

/-- Primes of the larger ring lying above a given prime, as height-one primes. -/
private def overEmbedding (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.primesOver (𝓞 L) ↪ HeightOneSpectrum (𝓞 L) where
  toFun w := ⟨w.val, inferInstance, Ideal.ne_bot_of_mem_primesOver v.ne_bot w.property⟩
  inj' _ _ h := Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)

/-- The finite extensions of a prime are exactly the fiber of contraction. -/
private theorem mem_over (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) :
    w ∈ (univ.map (overEmbedding v)) ↔ under w = v := by
  rw [mem_map]
  constructor
  · rintro ⟨q, _, rfl⟩
    exact HeightOneSpectrum.ext ((Ideal.liesOver_iff q.val v.asIdeal).mp inferInstance).symm
  · intro h
    have h' : w.asIdeal.LiesOver v.asIdeal :=
      (Ideal.liesOver_iff _ _).mpr (congrArg HeightOneSpectrum.asIdeal h).symm
    exact ⟨⟨w.asIdeal, w.isPrime, h'⟩, mem_univ _, HeightOneSpectrum.ext rfl⟩

/-- Total contribution of the finite places scales by the extension degree. -/
private theorem finite_extension (x : K) (hx : x ≠ 0) :
    (∑ᶠ w : FinitePlace L, log⁺ (w (algebraMap K L x))) =
      (Module.finrank K L : ℝ) * ∑ᶠ v : FinitePlace K, log⁺ (v x) := by
  classical
  let f (v : HeightOneSpectrum (𝓞 K)) := log⁺ (FinitePlace.equivHeightOneSpectrum.symm v x)
  let g (w : HeightOneSpectrum (𝓞 L)) :=
    log⁺ (FinitePlace.equivHeightOneSpectrum.symm w (algebraMap K L x))
  let e (v : HeightOneSpectrum (𝓞 K)) := univ.map (overEmbedding (L := L) v)
  have hf : Function.HasFiniteSupport f := by
    refine ((FinitePlace.hasFiniteMulSupport hx).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset ?_
    intro v hv
    exact fun h ↦ hv (by simp [f, h])
  have hlocal (w : HeightOneSpectrum (𝓞 L)) :
      g w = (w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) : ℕ) * f (under w) := by
    let : w.asIdeal.LiesOver (under w : HeightOneSpectrum (𝓞 K)).asIdeal := ⟨rfl⟩
    simp only [g, f, FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (under w) w,
      posLog_pow]
  have hs : g.support ⊆ ↑(hf.toFinset.biUnion e) := by
    intro w hw
    refine mem_biUnion.mpr ⟨under w, hf.mem_toFinset.mpr ?_, (mem_over _ _).mpr rfl⟩
    exact fun he ↦ hw (by rw [hlocal, he, mul_zero])
  have he : (↑hf.toFinset : Set (HeightOneSpectrum (𝓞 K))).PairwiseDisjoint e := by
    intro v _ v' _ hne
    refine disjoint_left.mpr fun w hw hw' ↦ hne ?_
    exact ((mem_over v w).mp hw).symm.trans ((mem_over v' w).mp hw')
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun v : FinitePlace K ↦ log⁺ (v x))]
  change (∑ᶠ w, g w) = _ * ∑ᶠ v, f v
  rw [finsum_eq_sum_of_support_subset _ hs, sum_biUnion he, finsum_eq_sum _ hf, mul_sum]
  apply sum_congr rfl
  intro v _
  change (∑ w ∈ univ.map (overEmbedding (L := L) v), g w) = _
  rw [sum_map]
  have hsum := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at hsum
  have hsum' := congrArg (fun n : ℕ ↦ (n : ℝ)) hsum
  push_cast at hsum'
  rw [← hsum', sum_mul]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [hlocal, (mem_over v _).mp (mem_map.mpr ⟨w, mem_univ _, rfl⟩)]
  push_cast
  rfl

open Classical in
/-- The sum of multiplicities above an infinite place is its multiplicity times the degree. -/
private theorem infinite_fiber_mult (v : InfinitePlace K) :
    (∑ w : {w : InfinitePlace L // w.comap (algebraMap K L) = v}, w.val.mult) =
      Module.finrank K L * v.mult := by
  classical
  let U := InfinitePlace.unramifiedPlacesOver L v
  let R := InfinitePlace.ramifiedPlacesOver L v
  let W := {w : InfinitePlace L // w.comap (algebraMap K L) = v}
  let P (w : W) := w.val.IsUnramified K
  let eu : {w : W // P w} ≃ U :=
    { toFun := fun w ↦ ⟨w.val.val, ⟨⟨congrArg Subtype.val w.val.property⟩, w.property⟩⟩
      invFun := fun w ↦ ⟨⟨w.val, w.property.1.comap_eq⟩, w.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let er : {w : W // ¬ P w} ≃ R :=
    { toFun := fun w ↦ ⟨w.val.val, ⟨⟨congrArg Subtype.val w.val.property⟩, w.property⟩⟩
      invFun := fun w ↦ ⟨⟨w.val, w.property.1.comap_eq⟩, w.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hu (w : U) : w.val.mult = v.mult := w.property.2.eq.symm.trans
    (congrArg InfinitePlace.mult w.property.1.comap_eq)
  have hr (w : R) : w.val.mult = 2 * v.mult := by
    rw [w.property.2.isComplex.mult_eq_two,
      ← w.property.1.comap_eq, w.property.2.isReal.mult_eq_one, mul_one]
  have hd := InfinitePlace.unramifiedPlacesOver_ncard_add_eq_finrank L v
  change U.ncard + 2 * R.ncard = _ at hd
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun w : W ↦ w.val.mult)]
  have hU : (∑ w : {w : W // P w}, w.val.val.mult) = ∑ w : U, w.val.mult :=
    eu.sum_comp (fun w : U ↦ w.val.mult)
  have hR : (∑ w : {w : W // ¬P w}, w.val.val.mult) = ∑ w : R, w.val.mult :=
    er.sum_comp (fun w : R ↦ w.val.mult)
  rw [hU, hR]
  simp_rw [hu, hr, sum_const, card_univ, smul_eq_mul]
  have hcard (S : Set (InfinitePlace L)) [Fintype S] : Fintype.card S = S.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [hcard U, hcard R, ← hd]
  ring

/-- The infinite places contribute the same local logarithm throughout each fiber. -/
private theorem infinite_extension (x : K) :
    (∑ w : InfinitePlace L, w.mult * log⁺ (w (algebraMap K L x))) =
      (Module.finrank K L : ℝ) * ∑ v : InfinitePlace K, v.mult * log⁺ (v x) := by
  classical
  rw [← Fintype.sum_fiberwise (fun w : InfinitePlace L ↦ w.comap (algebraMap K L)), mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  have hw (w : {w : InfinitePlace L // w.comap (algebraMap K L) = v}) :
      w.val (algebraMap K L x) = v x := InfinitePlace.comp_of_comap_eq w.property x
  simp_rw [hw]
  rw [← sum_mul, ← Nat.cast_sum, infinite_fiber_mult, Nat.cast_mul, mul_assoc]

/-- The ambient logarithmic height scales by the degree in a field extension. -/
private theorem logHeight_extension (x : K) :
    Height.logHeight₁ (algebraMap K L x) = (Module.finrank K L : ℝ) * Height.logHeight₁ x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [NumberField.logHeight₁_eq, NumberField.logHeight₁_eq, infinite_extension x,
    finite_extension x hx, mul_add]

end Extension

end Coordinates

/-- The absolute logarithmic height equals the ambient logarithmic sum divided by the degree of
the number field. Part of Lemma 1 of `notes/heights.md` (package W2). -/
theorem abs_height_eq (x : K) :
    NumberField.absLogHeight₁ x = Height.logHeight₁ x / Module.finrank ℚ K := by
  classical
  let F := ℚ⟮x⟯
  let y : F := IntermediateField.AdjoinSimple.gen ℚ x
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hx
  let : NumberField F := {}
  rw [NumberField.absLogHeight₁, NumberField.absMulHeight₁, dite_eq_left hx,
    Real.log_rpow (Height.mulHeight₁_pos y)]
  change (Module.finrank ℚ F : ℝ)⁻¹ * Height.logHeight₁ y = _
  have hy : algebraMap F K y = x := rfl
  rw [← hy, Coordinates.logHeight_extension y]
  have hd := Module.finrank_mul_finrank ℚ F K
  rw [← hd, Nat.cast_mul]
  have hF : (Module.finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hK : (Module.finrank F K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp

/-- The height of a quotient class is the absolute logarithmic height of any representative.
Part of Lemma 1 of `notes/heights.md` (package W2). -/
theorem height_mk {H : Subgroup Kˣ} (hH : H ≤ Mu K) (x : Kˣ) :
    height K hH (x : Kˣ ⧸ H) = NumberField.absLogHeight₁ (x : K) := by
  let y : Kˣ := (x : Kˣ ⧸ H).out
  have hy : (y : Kˣ ⧸ H) = (x : Kˣ ⧸ H) := Quotient.out_eq _
  have h : y / x ∈ Mu K := hH (QuotientGroup.eq_iff_div_mem.mp hy)
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp h)
  have hp : (y : K) ^ n = (x : K) ^ n := by
    have hu : y ^ n = x ^ n := by rwa [div_pow, div_eq_one] at he
    exact congrArg (fun u : Kˣ ↦ (u : K)) hu
  change NumberField.absLogHeight₁ (y : K) = _
  rw [abs_height_eq, abs_height_eq]
  have hh := congrArg Height.logHeight₁ hp
  rw [Height.logHeight₁_pow, Height.logHeight₁_pow] at hh
  exact congrArg (· / (Module.finrank ℚ K : ℝ))
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') hh)

namespace Coordinates

/-- The finite local logarithms have finite support because the finite absolute values
equal one outside a finite set. -/
private theorem finiteSupport_log (x : Kˣ) :
    Function.HasFiniteSupport (fun v : FinitePlace K ↦ Real.log (v (x : K))) :=
  (FinitePlace.hasFiniteMulSupport x.ne_zero).subset fun v hv ↦
    fun he ↦ hv (by simp [he])

/-- A finite-support sum on a sum type splits over its two components. -/
theorem finsum_places (f : Places K → ℝ)
    (hf : Function.HasFiniteSupport (f ∘ Sum.inl)) :
    (∑ᶠ v, f v) = (∑ᶠ v : FinitePlace K, f (.inl v)) + ∑ w : InfinitePlace K, f (.inr w) := by
  classical
  let s := hf.toFinset
  have hsub : f.support ⊆ ↑(s.disjSum (Finset.univ : Finset (InfinitePlace K))) := by
    intro v hv
    cases v with
    | inl v => simpa [s, Function.support] using hv
    | inr w => simp
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_disjSum]
  exact congrArg (· + _) (finsum_eq_sum (f ∘ Sum.inl) hf).symm

/-- The local logarithms vanish except at finitely many finite places. -/
private theorem finiteSupport_coord (x : Kˣ) :
    Function.HasFiniteSupport (coord K x ∘ Sum.inl) :=
  (finiteSupport_log K x).subset fun v hv ↦
    fun he ↦ hv (by simp [coord, he])

end Coordinates

/-- The logarithmic coordinates have finite support and sum to zero by the product formula. Part
of Lemma 1 of `notes/heights.md` (package W2). -/
theorem coord_support_sum (x : Kˣ) :
    (Function.support (coord K x)).Finite ∧ ∑ᶠ v, coord K x v = 0 := by
  classical
  have hf := Coordinates.finiteSupport_coord K x
  refine ⟨?_, ?_⟩
  · refine ((hf.image Sum.inl).union ((Set.finite_univ (α := InfinitePlace K)).image
      Sum.inr)).subset ?_
    intro v hv
    cases v with
    | inl v => exact Or.inl ⟨v, hv, rfl⟩
    | inr w => exact Or.inr ⟨w, Set.mem_univ _, rfl⟩
  have h := congrArg Real.log (prod_abs_eq_one x.ne_zero)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ ↦
      pow_ne_zero _ ((map_ne_zero w).mpr x.ne_zero))
    (finprod_ne_zero fun v ↦ (map_ne_zero v).mpr x.ne_zero),
    Real.log_prod (fun w _ ↦ pow_ne_zero _ ((map_ne_zero w).mpr x.ne_zero)),
    Real.log_finprod (f := fun v : FinitePlace K ↦ v (x : K))
      (fun v ↦ v.val.pos_iff.mpr x.ne_zero), Real.log_one] at h
  simp_rw [Real.log_pow] at h
  rw [Coordinates.finsum_places K _ hf]
  simp only [coord, div_eq_mul_inv]
  rw [← finsum_mul' _ _ (Coordinates.finiteSupport_log K x), ← Finset.sum_mul, ← add_mul,
    add_comm, h, zero_mul]

variable {K}

/-- The primitive finite order is surjective and its negative times the positive local weight
gives the normalized logarithm. Part of Lemma 6 of `notes/heights.md` (package W2). -/
theorem finite_coord (v : FinitePlace K) :
    Function.Surjective (ordAt v) ∧ 0 < weight v ∧
    ∀ x, coord K x (.inl v) = -(ordAt v x : ℝ) * weight v := by
  have hN : (1 : ℝ) < normAt v := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  refine ⟨?_, div_pos (Real.log_pos hN) (by exact_mod_cast Module.finrank_pos), ?_⟩
  · intro n
    obtain ⟨a, ha⟩ := v.maximalIdeal.valuation_surjective K (WithZero.exp (-n))
    have ha₀ : a ≠ 0 := by
      intro he
      rw [he, map_zero] at ha
      exact WithZero.exp_ne_zero ha.symm
    exact ⟨Units.mk0 a ha₀, by simp [ordAt, ha]⟩
  · intro x
    rw [coord, ← FinitePlace.norm_embedding_eq v, FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ ((map_ne_zero (valAt v)).mpr x.ne_zero)]
    simp only [NNReal.coe_zpow, NNReal.coe_natCast, Real.log_zpow, ordAt, Int.cast_neg,
      neg_neg, weight]
    exact mul_div_assoc ..

/-- At each infinite place the logarithmic coordinate has dense image. Part of Lemma 6 of
`notes/heights.md` (package W2). -/
theorem infinite_coord (w : InfinitePlace K) :
    DenseRange (fun x : Kˣ ↦ coord K x (.inr w)) := by
  intro y
  let a : ℝ := w.mult / (Module.finrank ℚ K : ℝ)
  have ha : a ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr w.mult_ne_zero) (by exact_mod_cast Module.finrank_pos.ne')
  let f (r : ℝ) := a * Real.log r
  let z := Real.exp (y / a)
  have hz : z ∈ Set.Ioi (0 : ℝ) := Real.exp_pos _
  have hd' := (Rat.denseRange_cast.subset_closure_image_preimage_of_isOpen isOpen_Ioi) hz
  have hc : ContinuousAt f z := continuousAt_const.mul (Real.continuousAt_log hz.ne')
  have hf : f z = y := by rw [show f z = a * Real.log (Real.exp (y / a)) from rfl, Real.log_exp,
    mul_comm, div_mul_cancel₀ _ ha]
  rw [← hf]
  refine closure_mono ?_ (mem_closure_image hc hd')
  rintro _ ⟨r, ⟨q, hq, rfl⟩, rfl⟩
  have hq' : (0 : ℚ) < q := by
    change (0 : ℝ) < (q : ℝ) at hq
    exact_mod_cast hq
  let x := Units.mk0 ((q : ℚ) : K) (Rat.cast_ne_zero.mpr hq'.ne')
  refine ⟨x, ?_⟩
  have hq₀ : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq'
  simp only [x, Units.val_mk0, coord, w.map_ratCast, ← Rat.norm_cast_real, Real.norm_eq_abs,
    abs_of_pos hq₀, f, a]
  ring

/-- The set of all places of a number field is infinite. Part of Lemma 6 of `notes/heights.md`
(package W2). -/
theorem places_infinite : Infinite (Places K) := by
  classical
  let P := {n : ℕ // n.Prime}
  let p (n : P) : Ideal ℤ := Ideal.span {(n.val : ℤ)}
  have hprime (n : P) : (p n).IsPrime := (Ideal.span_singleton_prime (by
    exact_mod_cast n.property.ne_zero)).mpr (Nat.prime_iff_prime_int.mp n.property)
  have hbot (n : P) : p n ≠ ⊥ := by
    simpa [p] using n.property.ne_zero
  let q (n : P) : (p n).primesOver (𝓞 K) := Classical.ofNonempty
  let Q (n : P) : HeightOneSpectrum (𝓞 K) :=
    ⟨(q n).val, inferInstance, Ideal.ne_bot_of_mem_primesOver (hbot n) (q n).property⟩
  have hQ : Function.Injective Q := by
    intro m n he
    have hmn : p m = p n := by
      rw [(Ideal.liesOver_iff (q m).val (p m)).mp inferInstance,
        (Ideal.liesOver_iff (q n).val (p n)).mp inferInstance]
      exact congrArg (fun v : HeightOneSpectrum (𝓞 K) ↦ v.asIdeal.under ℤ) he
    exact Subtype.ext (by
      simpa [p, Ideal.absNorm_span_natCast] using congrArg Ideal.absNorm hmn)
  let : Infinite P := Nat.infinite_setOfPred_prime.to_subtype
  exact Infinite.of_injective (Sum.inl ∘ FinitePlace.equivHeightOneSpectrum.symm ∘ Q)
    (Sum.inl_injective.comp (FinitePlace.equivHeightOneSpectrum.symm.injective.comp hQ))

end MilnorAlgDep.Heights
