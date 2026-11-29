module

public import MilnorAlgDep.Heights.FunctionField.Lattice
public import MilnorAlgDep.Heights.Geometry
public import MilnorAlgDep.Heights.SpanMass

/-!
# Places from height similarities

Stage I, Lemma 4 of `notes/heights-function-fields.md`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti
open scoped TensorProduct

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

namespace Places

set_option maxSynthPendingDepth 10 in
/-- The pure-tensor formula of the realification gives a spanning set of logarithm vectors. -/
private theorem log_span (hK : IsFunctionField k K)
    (E : (ℝ ⊗[ℤ] Additive (PG k K)) ≃ₗ[ℝ] X (Place k K))
    (hE : ∀ x, E (1 ⊗ₜ[ℤ] x) = logVector hK x) :
    Submodule.span ℝ (Set.range (logVector hK)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun z ↦ ?_
  obtain ⟨t, rfl⟩ := E.surjective z
  induction t using TensorProduct.inductionOn with
  | tmul r x =>
    rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, hE]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))
  | add a b ha hb => exact map_add E a b ▸ Submodule.add_mem _ ha hb

end Places

set_option maxSynthPendingDepth 10 in
/-- For one-variable function fields over exact constants, assume every degree-zero divisor on
either side has a positive principal multiple. A multiplicative equivalence of the unit quotients
modulo all base-field units that scales pole height extends in weighted divisor coordinates to a
real-linear equivalence of the zero-sum spaces scaling mass by the same factor.
Stage I, Lemma 4 of `notes/heights-function-fields.md`. -/
theorem extend_mass (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (hM : PrincipalMultiples hK) (hN : PrincipalMultiples hL)
    (u : PG k K ≃* PG l L) {c : ℝ} (h : Scales hK hL le_rfl le_rfl u c) :
    ∃ E : X (Place k K) ≃ₗ[ℝ] X (Place l L),
      (∀ x, E (logVector hK (.ofMul x)) = logVector hL (.ofMul (u x))) ∧
      ∀ z, mass (E z) = c * mass z := by
  obtain ⟨E, hE⟩ := realification hK exK hM
  obtain ⟨F, hF⟩ := realification hL exL hN
  let U : (ℝ ⊗[ℤ] Additive (PG k K)) ≃ₗ[ℝ] (ℝ ⊗[ℤ] Additive (PG l L)) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℝ ℝ) u.toAdditive.toIntLinearEquiv
  let A := E.symm.trans (U.trans F)
  have hA (x : PG k K) : A (logVector hK (.ofMul x)) = logVector hL (.ofMul (u x)) := by
    rw [← hE, ← hF]
    simp [A, U]
  refine ⟨A, hA, mass_on_span (logVector hK) (Places.log_span hK E hE) A (fun x ↦ ?_)⟩
  change mass (A (logVector hK (.ofMul x.toMul))) = c * mass (logVector hK (.ofMul x.toMul))
  rw [hA, mass_logVector, mass_logVector, h]

namespace Places

/-- A place order attains every integer on the quotient by constants. -/
private theorem ordClass_surjective (P : Place k K) : Function.Surjective (ordClass P) := by
  intro n
  obtain ⟨t, ht₀, ht⟩ := P.exists_ne_zero_ord_eq n
  exact ⟨(Units.mk0 t ht₀ : Kˣ), (ordClass_mk P _).trans ht⟩

/-- A positive weighted absolute integer is at least its nonnegative weight. -/
private theorem le_weighted_abs (d : ℝ) (hd : 0 ≤ d) (n : ℤ)
    (h : 0 < d * |(n : ℝ)|) : d ≤ d * |(n : ℝ)| := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at h
  have hle : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hd

/-- Let `u` be a multiplicative equivalence of the full base-unit quotients of two one-variable
function fields. If the weighted coordinate at `Q` of every image is `s * c` times the source
coordinate at `P`, with sign `s` and `c > 0`, then the degree of `Q` is `c` times the degree
of `P` and the normalized orders match with sign `s`. -/
private theorem orders_of_coordinates (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (u : PG k K ≃* PG l L) {c : ℝ} (hc : 0 < c) (s : ℤˣ) (P : Place k K) (Q : Place l L)
    (hcoord : ∀ x : PG k K, (logVector hL (.ofMul (u x))).val Q =
      (s : ℤ) * c * (logVector hK (.ofMul x)).val P) :
    (Q.degree : ℝ) = c * P.degree ∧ ∀ x, ordClass Q (u x) = (s : ℤ) * ordClass P x := by
  have hP : (0 : ℝ) < P.degree := by
    exact_mod_cast Nat.succ_le_iff.mp (P.one_le_degree_of_isFunctionField hK)
  have hQ : (0 : ℝ) < Q.degree := by
    exact_mod_cast Nat.succ_le_iff.mp (Q.one_le_degree_of_isFunctionField hL)
  simp only [logVector_apply] at hcoord
  have habs (x : PG k K) : (Q.degree : ℝ) * |(ordClass Q (u x) : ℝ)| =
      (c * P.degree) * |(ordClass P x : ℝ)| := by
    simpa only [abs_mul, abs_neg, abs_unit_intCast, one_mul, abs_of_pos hc, abs_of_pos hP,
      abs_of_pos hQ, mul_assoc] using congrArg abs (hcoord x)
  have hdegree : (Q.degree : ℝ) = c * P.degree := by
    apply le_antisymm
    · obtain ⟨x, hx⟩ := ordClass_surjective P 1
      have he := habs x
      rw [hx, Int.cast_one, abs_one, mul_one] at he
      exact (le_weighted_abs _ hQ.le _ (he ▸ mul_pos hc hP)).trans_eq he
    · obtain ⟨y, hy⟩ := ordClass_surjective Q 1
      have he := habs (u.symm y)
      rw [u.apply_symm_apply, hy, Int.cast_one, abs_one, mul_one] at he
      exact (le_weighted_abs _ (mul_pos hc hP).le _ (he ▸ hQ)).trans_eq he.symm
  refine ⟨hdegree, fun x ↦ ?_⟩
  have he := hcoord x
  rw [hdegree] at he
  have hcancel : -(c * P.degree) * (ordClass Q (u x) : ℝ) =
      -(c * P.degree) * (((s : ℤ) : ℝ) * (ordClass P x : ℝ)) := by
    rw [he]
    ring
  exact_mod_cast mul_left_cancel₀ (neg_ne_zero.mpr (mul_pos hc hP).ne') hcancel

/-- If the source has a place, two signed order matches for the same quotient equivalence
coincide. -/
private theorem orders_unique [Nonempty (Place k K)] (u : PG k K ≃* PG l L)
    {a b : Action k K l L} (ha : Orders u a) (hb : Orders u b) : b = a := by
  have hplace (P : Place k K) : b.1 P = a.1 P := by
    classical
    by_contra hne
    obtain ⟨t, ht, ht'⟩ :=
      (b.1 P).exists_ord_eq_one_and_forall_mem_ord_eq_zero {a.1 P}
    have ht₀ : t ≠ 0 := by
      rintro rfl
      simp at ht
    let y : PG l L := (Units.mk0 t ht₀ : Lˣ)
    have hone : ordClass (b.1 P) y = 1 := (ordClass_mk _ _).trans ht
    have hzero : ordClass (a.1 P) y = 0 :=
      (ordClass_mk _ _).trans (ht' _ (Finset.mem_singleton_self _) (Ne.symm hne))
    obtain ⟨x, hx⟩ := u.surjective y
    have he : (ordClass (b.1 P) (u x)).natAbs = (ordClass (a.1 P) (u x)).natAbs := by
      simp only [hb P x, ha P x, Int.natAbs_mul, Int.units_natAbs, one_mul]
    rw [hx, hone, hzero] at he
    exact Nat.one_ne_zero he
  refine Prod.ext (Equiv.ext hplace) ?_
  obtain ⟨P⟩ := (inferInstance : Nonempty (Place k K))
  obtain ⟨x, hx⟩ := ordClass_surjective P 1
  have hb' := hb P x
  rw [hplace P] at hb'
  apply Units.ext
  simpa only [hx, mul_one] using hb'.symm.trans (ha P x)

end Places

/-- For one-variable function fields over exact constants, assume every degree-zero divisor on
either side has a positive principal multiple. A positive pole-height similarity of the full
constant unit quotients determines a unique signed order match. The height factor also
scales the matched place degrees.
Stage I, Lemma 4 of `notes/heights-function-fields.md`. -/
theorem scaled_places (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (hM : PrincipalMultiples hK) (hN : PrincipalMultiples hL)
    (u : PG k K ≃* PG l L) {c : ℝ} (hc : 0 < c) (h : Scales hK hL le_rfl le_rfl u c) :
    ∃ a : Action k K l L, (∀ b, Orders u b ↔ b = a) ∧
      ∀ P, ((a.1 P).degree : ℝ) = c * P.degree := by
  let _ := Place.infinite hK
  let _ := Place.infinite hL
  obtain ⟨E, hE, hmass⟩ := extend_mass hK hL exK exL hM hN u h
  obtain ⟨a, ha, _⟩ := additive_similarity E.toAddEquiv hc hmass
  have hm (P : Place k K) : ((a.1 P).degree : ℝ) = c * P.degree ∧
      ∀ x, ordClass (a.1 P) (u x) = (a.2 : ℤ) * ordClass P x := by
    refine Places.orders_of_coordinates hK hL u hc a.2 P (a.1 P) (fun x ↦ ?_)
    have he := ha (logVector hK (.ofMul x)) P
    change (E (logVector hK (.ofMul x))).val (a.1 P) = _ at he
    rwa [hE] at he
  have ho : Orders u a := fun P ↦ (hm P).2
  exact ⟨a, fun b ↦ ⟨Places.orders_unique u ho, fun hb ↦ hb.symm ▸ ho⟩, fun P ↦ (hm P).1⟩

end MilnorAlgDep.Heights.FunctionField
