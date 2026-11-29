module

public import Mathlib.Data.Nat.Factorization.Induction
public import MilnorAlgDep.Heights.Conjugacy
public import MilnorAlgDep.Heights.Interpolation
public import MilnorAlgDep.Heights.PowerMap
public import MilnorAlgDep.Heights.RationalInputs
public import MilnorAlgDep.Heights.TameUnits

/-!
# Full-root reconstruction

Reconstruction modulo all roots of unity in a common Galois field (Lemmas 7–11 of
`notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField MilnorKRel WithZero

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable {N : Type*} [Field N] [NumberField N]

namespace FullRoots

/-- Inversion negates each logarithmic coordinate. -/
private theorem coord_inv (x : Lˣ) (v : Places L) :
    coord L x⁻¹ v = -coord L x v := by
  cases v with
  | inl v =>
    change Real.log (v.val (↑(x⁻¹) : L)) / _ = -(Real.log (v.val (x : L)) / _)
    rw [Units.val_inv_eq_inv_val, map_inv₀, Real.log_inv, neg_div]
  | inr v =>
    change (v.mult : ℝ) * Real.log (v.val (↑(x⁻¹) : L)) / _ =
      -((v.mult : ℝ) * Real.log (v.val (x : L)) / _)
    rw [Units.val_inv_eq_inv_val, map_inv₀, Real.log_inv, mul_neg, neg_div]

/-- Torsion field units belong to the unit group of a discretely valued field's valuation ring.
-/
private theorem torsion_le_unitGroup {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) :
    CommGroup.torsion Fˣ ≤ v.valuationSubring.unitGroup := by
  intro x hx
  obtain ⟨n, hn, hpow⟩ := (CommGroup.mem_torsion x).mp hx |>.exists_pow_eq_one
  apply (Valuation.mem_unitGroup_iff F v x).mpr
  apply (pow_eq_one_iff_of_nonneg zero_le hn.ne').mp
  simpa only [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one] using
    congrArg (fun y : Fˣ ↦ v (y : F)) hpow

/-- The field unit corresponding to the natural number one is the group identity. -/
private theorem natUnit_one (F : Type*) [Field F] [NumberField F] :
    natUnit F 1 Nat.one_ne_zero = 1 :=
  Units.ext (by simp [natUnit])

/-- The field units corresponding to nonzero natural numbers respect multiplication. -/
private theorem natUnit_mul (F : Type*) [Field F] [NumberField F] (a b : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    natUnit F (a * b) (mul_ne_zero ha hb) = natUnit F a ha * natUnit F b hb :=
  Units.ext (Nat.cast_mul a b)

/-- Fixing the classes of rational primes coprime to both discriminants fixes the class of every
positive integer coprime to both. -/
private theorem map_natUnit {u : G K ≃* G L}
    (hp : ∀ (p : ℕ) (h : p.Prime), p.Coprime (badModulus K * badModulus L) →
      u (natUnit K p h.ne_zero : G K) = (natUnit L p h.ne_zero : G L)) :
    ∀ (n : ℕ) (h : n ≠ 0), n.Coprime (badModulus K * badModulus L) →
      u (natUnit K n h : G K) = (natUnit L n h : G L) := by
  intro n
  induction n using Nat.recOnMul with
  | zero => exact fun h ↦ (h rfl).elim
  | one => simp only [natUnit_one, QuotientGroup.mk_one, map_one, implies_true]
  | prime p h => exact fun _ ↦ hp p h
  | mul a b iha ihb =>
    intro hab hc
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hab
    obtain ⟨hca, hcb⟩ := Nat.coprime_mul_iff_left.mp hc
    rw [natUnit_mul K a b ha hb, natUnit_mul L a b ha hb,
      QuotientGroup.mk_mul, QuotientGroup.mk_mul, map_mul, iha ha hca, ihb hb hcb]

/-- Equal degrees and descent of a fixed positive power of each nonzero input identify the two
field images. -/
private theorem descend_embedding (f : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N)
    (hd : Module.finrank ℚ K = Module.finrank ℚ L) {m : ℕ} (hm : 0 < m)
    (hpow : ∀ x : Kˣ, f (x : K) ^ m ∈ j.fieldRange) :
    ∃ τ : K ≃+* L, ∀ x : K, j (τ x) = f x := by
  have hle : f.fieldRange ≤ j.fieldRange := by
    rintro _ ⟨x, rfl⟩
    apply translates_descend j.fieldRange.toSubfield hm
    intro k
    change (f x + (k.val : N)) ^ m ∈ j.fieldRange
    rw [← map_natCast f, ← map_add]
    by_cases h : x + (k.val : K) = 0
    · rw [h, map_zero, zero_pow hm.ne']
      exact j.fieldRange.zero_mem
    · exact hpow (Units.mk0 _ h)
  have heq : f.fieldRange = j.fieldRange := by
    apply IntermediateField.eq_of_le_of_finrank_eq hle
    rw [← f.equivFieldRange.toLinearEquiv.finrank_eq,
      ← j.equivFieldRange.toLinearEquiv.finrank_eq, hd]
  let e := f.equivFieldRange.trans
    ((IntermediateField.equivOfEq heq).trans j.equivFieldRange.symm)
  refine ⟨e.toRingEquiv, fun x ↦ ?_⟩
  change j (j.equivFieldRange.symm (IntermediateField.equivOfEq heq (f.equivFieldRange x))) =
    f x
  rw [← j.equivFieldRange_apply_coe, AlgEquiv.apply_symm_apply]
  rfl

/-- In a common Galois field with infinitely many split primes, a graded full-root isomorphism
matching all coordinates at unit scale and positive sign is induced by a field isomorphism. -/
private theorem reconstruct_positive [IsGalois ℚ N] (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N)
    (hS : {p : ℕ | Split N p}.Infinite) (φ : MilnorKRel (Mu K) ≃+* MilnorKRel (Mu L))
    (hφ : IsGraded φ.toRingHom) {a : PlaceAction K L}
    (ha : Matches (degOneEquiv φ hφ) 1 a) (hs : a.sign = 1) :
    ∃ (τ : K ≃+* L) (h : (Mu L).comap (Units.map (τ : K →* L)) = Mu K),
      φ = mapEquiv τ h := by
  obtain ⟨p, hp⟩ := hS.nonempty
  obtain ⟨hd, hnorm⟩ := degree_norms i j ⟨p, hp⟩ ha
  have hover (v : FinitePlace K) (q : ℕ) : q.Prime → (Over (a.fin v) q ↔ Over v q) :=
    fun _ ↦ (hnorm v).2 q
  have hprime := (rational_primes ha hs hd hover).2
  let m := NumberField.Units.torsionOrder L
  let D := badModulus K * badModulus L
  have hm : 0 < m := NumberField.Units.torsionOrder_pos L
  have hD : D ≠ 0 := mul_ne_zero
    (Int.natAbs_ne_zero.mpr (discr_ne_zero K)) (Int.natAbs_ne_zero.mpr (discr_ne_zero L))
  obtain ⟨T, hT⟩ := power_lift (degOneEquiv φ hφ)
  have hn (n : ℕ) (h : n ≠ 0) (hc : n.Coprime D) :
      T (natUnit K n h) = natUnit L n h ^ m := by
    apply hT
    refine map_natUnit (fun q hq hcq ↦ hprime q hq ?_ ?_) n h hc
    · exact prime_good hq (hq.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hcq).1)
    · exact prime_good hq (hq.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hcq).2)
  have hU (v : FinitePlace K) (x : Kˣ) (hx : x ∈ MilnorK.principalUnits (valAt v)) :
      T x ∈ MilnorK.principalUnits (valAt (a.fin v)) := by
    let w := a.fin v
    have hmap := tame_first_units (valAt v) (valAt w)
      (v.maximalIdeal.valuation_surjective K) (w.maximalIdeal.valuation_surjective L)
      (torsion_le_unitGroup (valAt v)) (torsion_le_unitGroup (valAt w)) φ hφ a.sign
      (by simpa only [Valuation.ord_def] using (matched_orders zero_lt_one ha v).2)
    have hmem : degOneEquiv φ hφ (x : G K) ∈
        (U1image (valAt v) (Mu K)).map (degOneEquiv φ hφ).toMonoidHom :=
      ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hmap] at hmem
    -- Take the power of the principal-unit representative in the target.
    obtain ⟨y, hy, hxy⟩ := hmem
    rw [hT x y hxy.symm]
    exact (MilnorK.principalUnits (valAt w)).pow_mem hy m
  obtain ⟨σ, hσ⟩ := fixed_conjugate i j hS a.fin hover T hD hn hU
  -- The one automorphism supplies the powers for all translates.
  let f := σ.toAlgHom.comp i
  obtain ⟨τ, hτ⟩ := descend_embedding f j hd hm fun x ↦ ⟨(T x : L), hσ x⟩
  let τUnits := Units.map (τ : K →* L)
  have hcomap : (Mu L).comap τUnits = Mu K :=
    CommGroup.comap_torsion_of_injective (Units.map_injective τ.injective)
  refine ⟨τ, hcomap, eq_mapEquiv_of_apply_ι hcomap fun x ↦ ?_⟩
  rw [apply_ι_ofMul φ hφ]
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (degOneEquiv φ hφ (x : G K))
  have heq : (y : G L) = (τUnits x : G L) := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    apply (CommGroup.mem_torsion _).mpr
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
    rw [div_pow]
    apply div_eq_one.mpr
    apply Units.ext
    change (y : L) ^ m = (τ (x : K)) ^ m
    apply j.injective
    change j ((y : L) ^ m) = j (τ (x : K) ^ m)
    simp only [map_pow, hτ]
    have h := hσ x
    change j (T x : L) = f (x : K) ^ m at h
    simpa only [hT x y hy.symm, Units.val_pow_eq_pow_val, map_pow] using h
  exact congrArg (fun q : G L ↦ ι (Mu L) (.ofMul q)) (hy.symm.trans heq)

end FullRoots

/-- Given infinitely many split primes in a common Galois field, a height-preserving graded
isomorphism modulo all roots comes from a signed field isomorphism. Part of Lemma 11 of
`notes/heights.md` (package W7). -/
theorem full_roots_in_normal [IsGalois ℚ N] (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N)
    (hS : {p : ℕ | Split N p}.Infinite) (φ : MilnorKRel (Mu K) ≃+* MilnorKRel (Mu L))
    (hφ : IsGraded φ.toRingHom) (hh : HeightPreserving φ hφ le_rfl le_rfl) :
    ∃ g : (K ≃+* L) × ℤˣ, Induces g φ := by
  obtain ⟨a, ha, _⟩ := places_of_height_preserving (degOneEquiv φ hφ) hh
  rcases Int.units_eq_one_or a.sign with hs | hs
  · obtain ⟨τ, h, hτ⟩ := FullRoots.reconstruct_positive i j hS φ hφ ha hs
    exact ⟨(τ, 1), h, by simpa [Induces] using hτ⟩
  · let ψ := φ.trans (negDeg (Mu L))
    have hψ := isGraded_trans_negDeg hφ
    have hinv (x : G K) : degOneEquiv ψ hψ x = (degOneEquiv φ hφ x)⁻¹ := by
      apply degOneEquiv_eq_of_apply_ι ψ hψ
      rw [RingEquiv.trans_apply, apply_ι_ofMul φ hφ, negDeg_ι, ofMul_inv, map_neg]
    let b : PlaceAction K L := {a with sign := 1}
    have hb : Matches (degOneEquiv ψ hψ) 1 b := by
      intro x y hy v
      have hxy : degOneEquiv φ hφ (x : G K) = ((y⁻¹ : Lˣ) : G L) := by
        rw [QuotientGroup.mk_inv]
        simpa only [inv_inv] using congrArg Inv.inv ((hinv _).symm.trans hy)
      simpa [b, hs, FullRoots.coord_inv] using ha x y⁻¹ hxy v
    obtain ⟨τ, h, hτ⟩ := FullRoots.reconstruct_positive i j hS ψ hψ hb rfl
    refine ⟨(τ, -1), h, ?_⟩
    change φ = if (-1 : ℤˣ) = 1 then mapEquiv τ h else (mapEquiv τ h).trans (negDeg (Mu L))
    rw [ite_eq_right (by decide), ← hτ]
    exact RingEquiv.ext fun x ↦
      (RingHom.congr_fun (negDegHom_comp_negDegHom (H := Mu L)) (φ x)).symm

end MilnorAlgDep.Heights
