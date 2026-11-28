module

public import MilnorAlgDep.Kronecker.Integral.Global
public import MilnorAlgDep.Kronecker.Integral.Constants

/-!
# The integral Kronecker theorem for curves

Blueprint Theorem 9.4 for group isomorphisms. This file proves the abstract theorem for constants
algebraic over `ℚ` (`Kronecker.exists_ringEquiv_of_isAlgebraic`), and for arbitrary constant fields
of characteristic `0` under the hypothesis (T1) that constants are mapped to constants
(`Kronecker.exists_ringEquiv_of_map_mem_iff`). The case of algebraically closed constants
without (T1) is not formalized.

## Main statements

* `Kronecker.exists_ringEquiv_of_map_mem_iff`: **the abstract theorem with hypothesis (T1)**. Let
  `(K, k)`, `(L, l)` carry curve data, in characteristic `0`, with (C5) on `K`, and let
  `ψ : Kˣ ≃* Lˣ` be a group isomorphism such that `ψ` and `ψ⁻¹` are tame-compatible and
  `ψ (kˣ) = lˣ`. Then there is a field isomorphism `τ : K ≃+* L` with `ψ x = τ x` for all `x`, or
  `ψ x = (τ x)⁻¹` for all `x`.
* `Kronecker.exists_ringEquiv_of_isAlgebraic`: **the abstract theorem for constants algebraic
  over `ℚ`**: the same conclusion without (T1), if every element of `k` is algebraic over `ℚ`.

## Remarks

* Only (C5) on `K` is used (for the signs, Blueprint Proposition 9.21), and only `k` needs to be
  algebraic over `ℚ` (for (T1), Blueprint Proposition 9.14 (d) applied to `ψ`).
* The proof: Blueprint Proposition 9.19 (`Kronecker.exists_localCorrespondence`), Blueprint
  Proposition 9.21 (`Kronecker.LocalCorrespondence.r_eq_r`), and Blueprint Proposition 9.25,
  which has no separate declaration: it is the proof of `Kronecker.exists_ringEquiv_of_map_mem_iff`
  (`Kronecker.LocalCorrespondence.exists_ringEquiv`, applied to `ψ` or to `x ↦ (ψ x)⁻¹`).
  Blueprint Corollary 9.15 has no separate declaration either: it is the first half of the proof
  of `Kronecker.exists_ringEquiv_of_isAlgebraic`.
-/

@[expose] public section

namespace MilnorAlgDep

namespace Kronecker

open WithZero Function CurveData

variable {K L : Type*} [Field K] [Field L] {k : Subfield K} {l : Subfield L} {X Y : Type*}
  {DK : CurveData K k X} {DL : CurveData L l Y}

/-- The local correspondence for `x ↦ (ψ x)⁻¹`: the same points, opposite signs. -/
def LocalCorrespondence.inv {ψ : Kˣ →* Lˣ} (C : LocalCorrespondence DK DL ψ) :
    LocalCorrespondence DK DL ((invMonoidHom : Lˣ →* Lˣ).comp ψ) where
  π := C.π
  r P := -C.r P
  bijective := C.bijective
  r_eq P := (C.r_eq P).elim (fun h ↦ Or.inr (by rw [h])) fun h ↦ Or.inl (by rw [h, neg_neg])
  ord_map P x := by
    simp only [MonoidHom.coe_comp, comp_apply, invMonoidHom_apply, Units.val_inv_eq_inv_val,
      ord_inv, C.ord_map, neg_mul]
  map_mem_oneUnits_iff P x := by
    simp only [MonoidHom.coe_comp, comp_apply, invMonoidHom_apply, inv_mem_iff,
      C.map_mem_oneUnits_iff]

/-- **Blueprint Theorem 9.4** for group isomorphisms, with the hypothesis (T1) `ψ (kˣ) = lˣ`; its
proof is the proof of Blueprint Proposition 9.25 (with Proposition 9.19 and Proposition 9.21).
Let `(K, k)` and `(L, l)` carry curve data, in characteristic `0`, with (C5) on `K`, and let
`ψ : Kˣ ≃* Lˣ` be a group isomorphism such that `ψ` and `ψ⁻¹` are tame-compatible and `ψ (kˣ) = lˣ`.
Then there is a field isomorphism `τ : K ≃+* L` with `ψ x = τ x` for all `x`, or `ψ x = (τ x)⁻¹` for
all `x`. -/
theorem exists_ringEquiv_of_map_mem_iff [CharZero K] [CharZero L] (DK : CurveData K k X)
    (DL : CurveData L l Y) (hC5 : DK.C5) (ψ : Kˣ ≃* Lˣ)
    (hψ : IsTameCompatible DL ψ.toMonoidHom) (hψ' : IsTameCompatible DK ψ.symm.toMonoidHom)
    (hT1 : ∀ c : Kˣ, (c : K) ∈ k ↔ (ψ c : L) ∈ l) :
    ∃ τ : K ≃+* L, (∀ x : Kˣ, (ψ x : L) = τ x) ∨ (∀ x : Kˣ, (ψ x : L) = (τ x)⁻¹) := by
  obtain ⟨C⟩ := exists_localCorrespondence DK DL ψ hψ hψ' hT1
  obtain ⟨P₀⟩ := DL.nonempty
  have hall (P : Y) : C.r P = C.r P₀ := C.r_eq_r hC5 P P₀
  have hT1' : ∀ c : Kˣ, (c : K) ∈ k → (ψ.toMonoidHom c : L) ∈ l := fun c hc ↦ (hT1 c).1 hc
  rcases C.r_eq P₀ with h | h
  · obtain ⟨τ, hτ⟩ := C.exists_ringEquiv (fun P ↦ (hall P).trans h) hT1' ψ.bijective
    exact ⟨τ, Or.inl fun x ↦ (hτ x).symm⟩
  · have hT1'' : ∀ c : Kˣ, (c : K) ∈ k →
        (((invMonoidHom : Lˣ →* Lˣ).comp ψ.toMonoidHom) c : L) ∈ l := fun c hc ↦ by
      simpa using inv_mem (hT1' c hc)
    have hbij : Bijective ((invMonoidHom : Lˣ →* Lˣ).comp ψ.toMonoidHom) :=
      (inv_involutive.bijective).comp ψ.bijective
    obtain ⟨τ, hτ⟩ := C.inv.exists_ringEquiv
      (fun P ↦ by simp only [LocalCorrespondence.inv, hall P, h, neg_neg]) hT1'' hbij
    refine ⟨τ, Or.inr fun x ↦ ?_⟩
    rw [hτ]
    simp

/-- **Blueprint Theorem 9.4** for group isomorphisms, for constants algebraic over `ℚ`. Let
`(K, k)` and `(L, l)` carry curve data, in characteristic `0`, with (C5) on `K` and every
element of `k` algebraic over `ℚ`, and let `ψ : Kˣ ≃* Lˣ` be a group isomorphism such that `ψ` and
`ψ⁻¹` are tame-compatible. Then there is a field isomorphism `τ : K ≃+* L` with `ψ x = τ x` for
all `x`, or `ψ x = (τ x)⁻¹` for all `x`. Hypothesis (T1) is a consequence: this is Blueprint
Corollary 9.15, proved here (with `Kronecker.map_mem_iff_mem` applied to `ψ⁻¹ 2`). -/
theorem exists_ringEquiv_of_isAlgebraic [CharZero K] [CharZero L] (DK : CurveData K k X)
    (DL : CurveData L l Y) (hkQ : ∀ c ∈ k, IsAlgebraic ℚ c) (hC5 : DK.C5) (ψ : Kˣ ≃* Lˣ)
    (hψ : IsTameCompatible DL ψ.toMonoidHom) (hψ' : IsTameCompatible DK ψ.symm.toMonoidHom) :
    ∃ τ : K ≃+* L, (∀ x : Kˣ, (ψ x : L) = τ x) ∨ (∀ x : Kˣ, (ψ x : L) = (τ x)⁻¹) := by
  refine exists_ringEquiv_of_map_mem_iff DK DL hC5 ψ hψ hψ' fun c ↦ ?_
  have hinj : ∀ c : Kˣ, ψ.toMonoidHom c = 1 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1 := fun c hc ↦
    ⟨1, one_ne_zero, by rw [pow_one]; exact ψ.injective (by rw [map_one]; exact hc)⟩
  have hsurj : ∃ x : Kˣ, (ψ.toMonoidHom x : L) ∉ l := by
    obtain ⟨P⟩ := DL.nonempty
    obtain ⟨ϖ, hϖ0, hϖ⟩ := exists_ord_eq_one (D := DL) P
    refine ⟨ψ.symm (Units.mk0 ϖ hϖ0), ?_⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulEquiv.apply_symm_apply,
      Units.val_mk0]
    refine notMem_of_v_ne_one (D := DL) (Q := P) hϖ0 fun h ↦ ?_
    rw [← ord_eq_zero_iff hϖ0, hϖ] at h
    exact one_ne_zero h
  have h2 : (2 : L) ≠ 0 := two_ne_zero
  set z := ψ.symm (Units.mk0 2 h2)
  have hz : (ψ.toMonoidHom z : L) ∈ l := by
    simp only [z, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulEquiv.apply_symm_apply,
      Units.val_mk0]
    exact ofNat_mem l 2
  have hnt : NotTorsion (z : K) := by
    intro n hn h
    have hzn : z ^ n = 1 := Units.ext (by simpa using h)
    have := congrArg (fun u ↦ (ψ u : L)) hzn
    simp only [map_pow, z, MulEquiv.apply_symm_apply, Units.val_pow_eq_pow_val, Units.val_mk0,
      map_one, Units.val_one] at this
    have : ((2 ^ n : ℕ) : L) = 1 := by exact_mod_cast this
    rw [Nat.cast_eq_one, Nat.pow_eq_one] at this
    omega
  exact (map_mem_iff_mem DK hψ hinj hkQ hsurj hz hnt c).symm

end Kronecker

end MilnorAlgDep
