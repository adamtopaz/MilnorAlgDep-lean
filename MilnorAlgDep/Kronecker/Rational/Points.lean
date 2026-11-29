module

public import MilnorAlgDep.Kronecker.Rational.Local

/-!
# Residues at points and the symmetric correspondence

Generic complements to the rational local correspondence (`Kronecker/Rational/Local.lean`), over
abstract curve data, used in steps 4 and 5 of the proof of the theorem for rational function
fields in the working notes.

* `Kronecker.CurveData.unitQ_cls_eq_of_v_sub_lt_one`: two units which are congruent at `Q` have
  the same rational unit part at `Q` (evaluation).
* `Kronecker.RatLocalCorrespondence.symm`: the correspondence of `ψ⁻¹`, for a `ℚ`-linear
  isomorphism `ψ`, with `π⁻¹` and weights `r_{π⁻¹ Q}⁻¹`.
* `Kronecker.CurveData.HasConstResidues`, `Kronecker.CurveData.HasConstPowResidues`: every unit at
  `Q` is congruent to a constant (that is, the residue field is the field of constants: `Q` has
  degree one), resp. has a power congruent to a constant.
* `Kronecker.RatLocalCorrespondence.hasConstPowResidues_π` (step 4 of the notes, generic half): if
  `P` has constant residues, then every unit at `π P` has a power congruent to a constant. With
  Kaplansky's theorem this gives `deg π P = 1` for `deg P = 1` (`Kronecker/Rational/RatFunc.lean`).
-/

@[expose] public section

namespace MilnorAlgDep

namespace Kronecker

open WithZero Function VOf CurveData

variable {K L : Type*} [Field K] [Field L] {k : Subfield K} {l : Subfield L} {X Y : Type*}

namespace CurveData

variable {D : CurveData K k X} {Q : X}

/-- If `v_Q (x - x') < 1` and `v_Q x' = 1`, then `x / x'` is a principal unit at `Q`. -/
theorem div_mem_oneUnits_of_v_sub_lt_one {x x' : Kˣ} (hx' : D.v Q x' = 1)
    (h : D.v Q ((x : K) - x') < 1) : x / x' ∈ D.oneUnits Q := by
  rw [mem_oneUnits, Units.val_div_eq_div_val,
    show (x : K) / x' - 1 = ((x : K) - x') / x' by field_simp, map_div₀, hx', div_one]
  exact h

/-- Evaluation: two units congruent at `Q` have the same rational unit part at `Q`. -/
theorem unitQ_cls_eq_of_v_sub_lt_one {x x' : Kˣ} (hx' : D.v Q x' = 1)
    (h : D.v Q ((x : K) - x') < 1) :
    D.unitQ Q (cls ⊥ (.ofMul x)) = D.unitQ Q (cls ⊥ (.ofMul x')) := by
  rw [← sub_eq_zero, ← map_sub, ← cls_div, unitQ_cls]
  exact cls_eq_zero_of_mem (div_mem_oneUnits_of_v_sub_lt_one hx' h)

/-- Evaluation, for elements: if `v_Q x' = 1` and `v_Q (x - x') < 1`, then `u_Q [x] = u_Q [x']`. -/
theorem unitQ_ratCls_eq_of_v_sub_lt_one {x x' : K} (hx' : D.v Q x' = 1)
    (h : D.v Q (x - x') < 1) : D.unitQ Q (ratCls x) = D.unitQ Q (ratCls x') := by
  have hx'0 : x' ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hx'; exact zero_ne_one hx'
  have hx0 : x ≠ 0 := fun h0 ↦ by
    rw [h0, zero_sub, Valuation.map_neg, hx'] at h
    exact lt_irrefl 1 h
  rw [ratCls_of_ne_zero hx0, ratCls_of_ne_zero hx'0]
  exact unitQ_cls_eq_of_v_sub_lt_one (x := Units.mk0 x hx0) (x' := Units.mk0 x' hx'0) hx' h

variable (D) in
/-- Every unit at `Q` is congruent to a constant. -/
def HasConstResidues (Q : X) : Prop :=
  ∀ w : Kˣ, D.v Q w = 1 → ∃ c : Kˣ, (c : K) ∈ k ∧ D.v Q ((w : K) - c) < 1

variable (D) in
/-- Every unit at `Q` has a positive power which is congruent to a constant. -/
def HasConstPowResidues (Q : X) : Prop :=
  ∀ w : Kˣ, D.v Q w = 1 → ∃ n : ℕ, 0 < n ∧ ∃ c : Kˣ, (c : K) ∈ k ∧ D.v Q ((w : K) ^ n - c) < 1

theorem HasConstResidues.hasConstPowResidues (h : D.HasConstResidues Q) :
    D.HasConstPowResidues Q := fun w hw ↦ by
  obtain ⟨c, hc, h'⟩ := h w hw
  exact ⟨1, one_pos, c, hc, by rwa [pow_one]⟩

end CurveData

namespace RatLocalCorrespondence

variable {DK : CurveData K k X} {DL : CurveData L l Y}

/-- **The correspondence of `ψ⁻¹`**: for a `ℚ`-linear isomorphism `ψ`, the inverse bijection
`π⁻¹` with weights `r_{π⁻¹ Q}⁻¹`. -/
noncomputable def symm {ψ : VOf (⊥ : Subgroup Kˣ) ≃ₗ[ℚ] VOf (⊥ : Subgroup Lˣ)}
    (C : RatLocalCorrespondence DK DL ψ.toLinearMap) :
    RatLocalCorrespondence DL DK ψ.symm.toLinearMap where
  π := C.equiv.symm
  r Q := (C.r (C.equiv.symm Q))⁻¹
  bijective := C.equiv.symm.bijective
  r_ne_zero Q := inv_ne_zero (C.r_ne_zero _)
  ordQ_map Q w := by
    have h := C.ordQ_map (C.equiv.symm Q) (ψ.symm w)
    rw [π_equiv_symm] at h
    change DL.ordQ (C.equiv.symm Q) (ψ (ψ.symm w)) = _ at h
    rw [LinearEquiv.apply_symm_apply] at h
    change DK.ordQ Q (ψ.symm w) = _
    rw [h, ← mul_assoc, inv_mul_cancel₀ (C.r_ne_zero _), one_mul]
  unitQ_map_eq_zero_iff Q w := by
    have h := C.unitQ_map_eq_zero_iff (C.equiv.symm Q) (ψ.symm w)
    rw [π_equiv_symm] at h
    change DL.unitQ (C.equiv.symm Q) (ψ (ψ.symm w)) = 0 ↔ _ at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm

/-- Evaluation through `ψ`: if `v_{π P} x' = 1` and `v_{π P} (x - x') < 1`, then
`u_P (ψ [x]) = u_P (ψ [x'])`. -/
theorem unitQ_map_ratCls_eq {ψ : VOf (⊥ : Subgroup Kˣ) →ₗ[ℚ] VOf (⊥ : Subgroup Lˣ)}
    (C : RatLocalCorrespondence DK DL ψ) (P : Y) {x x' : K} (hx' : DK.v (C.π P) x' = 1)
    (h : DK.v (C.π P) (x - x') < 1) :
    DL.unitQ P (ψ (ratCls x)) = DL.unitQ P (ψ (ratCls x')) :=
  (C.unitQ_map_eq_iff P _ _).2 (unitQ_ratCls_eq_of_v_sub_lt_one hx' h)

@[simp]
theorem symm_π {ψ : VOf (⊥ : Subgroup Kˣ) ≃ₗ[ℚ] VOf (⊥ : Subgroup Lˣ)}
    (C : RatLocalCorrespondence DK DL ψ.toLinearMap) (Q : X) : C.symm.π Q = C.equiv.symm Q :=
  rfl

/-- **Step 4 of the notes, generic half.** Let `ψ` be a `ℚ`-linear isomorphism with
`ψ (C_K) = C_L` and a correspondence `C`. If every unit at the point `P` of `L` is congruent to a
constant, then every unit at `π P` has a power which is congruent to a constant: the unit part
`ρ_P` induced by `u_P ∘ ψ` on the units at `π P` is injective (`unitQ_map_eq_zero_iff`), and its
image consists of classes of constants, which come from constants of `K`. -/
theorem hasConstPowResidues_π {ψ : VOf (⊥ : Subgroup Kˣ) ≃ₗ[ℚ] VOf (⊥ : Subgroup Lˣ)}
    (C : RatLocalCorrespondence DK DL ψ.toLinearMap)
    (hconst : ∀ v, ψ v ∈ constSubmodule l ↔ v ∈ constSubmodule k) {P : Y}
    (hP : DL.HasConstResidues P) : DK.HasConstPowResidues (C.π P) := by
  intro w hw
  obtain ⟨N, y, hN, hy⟩ := exists_nsmul_eq_cls (ψ (cls ⊥ (.ofMul w)))
  -- `y` is a unit at `P`
  have hyP : DL.v P y = 1 := by
    rw [← ord_eq_zero_iff y.ne_zero]
    have := congrArg (DL.ordQ P) hy
    rw [map_nsmul, ordQ_cls] at this
    have h0 : DL.ordQ P (ψ (cls ⊥ (.ofMul w))) = 0 := by
      have := C.ordQ_map_cls P w
      rw [LinearEquiv.coe_toLinearMap] at this
      rw [this, (ord_eq_zero_iff w.ne_zero).2 hw, Int.cast_zero, mul_zero]
    rw [h0, nsmul_zero, eq_comm, Int.cast_eq_zero] at this
    exact this
  obtain ⟨c', hc', hyc'⟩ := hP y hyP
  -- the class of `c'` comes from a constant `c` of `K`
  have hvc : ψ.symm (cls ⊥ (.ofMul c')) ∈ constSubmodule k := by
    rw [← hconst, LinearEquiv.apply_symm_apply]
    exact cls_mem_constSubmodule hc'
  obtain ⟨M, hM, c, hc, hMc⟩ := hvc
  have hc'P : DL.v P c' = 1 := DL.v_eq_one_of_mem P hc' c'.ne_zero
  have hker : DL.unitQ P (ψ (N • cls ⊥ (.ofMul w) - ψ.symm (cls ⊥ (.ofMul c')))) = 0 := by
    rw [map_sub, map_nsmul, LinearEquiv.apply_symm_apply, hy, map_sub, sub_eq_zero]
    exact unitQ_cls_eq_of_v_sub_lt_one hc'P hyc'
  rw [← LinearEquiv.coe_toLinearMap, C.unitQ_map_eq_zero_iff] at hker
  have hker' : DK.unitQ (C.π P) (cls ⊥ (.ofMul (w ^ (M * N) / c))) = 0 := by
    have e : cls (⊥ : Subgroup Kˣ) (.ofMul (w ^ (M * N) / c)) =
        M • (N • cls ⊥ (.ofMul w) - ψ.symm (cls ⊥ (.ofMul c'))) := by
      rw [cls_div, cls_pow, smul_sub, ← hMc, mul_smul]
    rw [e, map_nsmul, hker, smul_zero]
  rw [unitQ_cls, cls_eq_zero_iff] at hker'
  obtain ⟨j, hj, hmem⟩ := hker'
  refine ⟨M * N * j, Nat.mul_pos (Nat.mul_pos hM hN) hj, c ^ j, ?_, ?_⟩
  · rw [Units.val_pow_eq_pow_val]
    exact pow_mem hc j
  · have hcj : DK.v (C.π P) ((c ^ j : Kˣ) : K) = 1 := by
      rw [Units.val_pow_eq_pow_val, map_pow, DK.v_eq_one_of_mem _ hc c.ne_zero, one_pow]
    rw [mem_oneUnits, div_pow, ← pow_mul, Units.val_div_eq_div_val,
      show ((w ^ (M * N * j) : Kˣ) : K) / ((c ^ j : Kˣ) : K) - 1 =
        (((w ^ (M * N * j) : Kˣ) : K) - ((c ^ j : Kˣ) : K)) / ((c ^ j : Kˣ) : K) by field_simp,
      map_div₀, hcj, div_one, Units.val_pow_eq_pow_val] at hmem
    exact hmem

end RatLocalCorrespondence

end Kronecker

end MilnorAlgDep
