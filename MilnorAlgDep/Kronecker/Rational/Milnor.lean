module

public import MilnorAlgDep.Kronecker.Rational.Defs
public import MilnorAlgDep.Milnor.Tame

/-!
# Rational tame symbols at points and rational tame compatibility

Rational form of Blueprint Lemma 9.6 (the integral form is `Kronecker/Integral/Milnor.lean`): the
degree-one part of a graded homomorphism of rational Milnor rings `𝒦_*(K) → 𝒦_*(L)`
(`𝒦_*(L) = MilnorKQ (⊥ : Subgroup Lˣ) = ℚ ⊗ K^M_*(L)`) is rationally tame-compatible with
respect to every curve data on `L`.

For curve data `D` on `L` and a point `P`, the bilinear form
`B_P(α, β) = m_P β • u_P α - m_P α • u_P β` on `L^×_ℚ`, with values in `VOf (1 + 𝔪_P)`
(`Kronecker.CurveData.ratTameForm`), vanishes on the Steinberg pairs `([a], [1 - a])`: if `a` is in
the maximal ideal, `1 - a` is a principal unit; if `a` is a unit and `1 - a` too, both orders
vanish; if `a` has a pole, `1 - a = -a (1 - a⁻¹)` with `1 - a⁻¹` a principal unit and `-1` torsion. It
therefore induces a `ℚ`-linear map `𝒦_*(L) → VOf (1 + 𝔪_P)` (`Kronecker.CurveData.tameSymbolQ`,
through `MilnorAlgDep.MilnorKQ.ofBilin`) with `ι α * ι β ↦ B_P(α, β)`: the rational tame symbol.
(It is the tame symbol of Blueprint Lemma 7.1 written without residue field and uniformizer.)

## Main statements

* `Kronecker.CurveData.ratTameForm_cls_cls_eq_zero`: `B_P` vanishes on Steinberg pairs.
* `Kronecker.CurveData.tameSymbolQ_ι_mul_ι`: the rational tame symbol on products.
* `MilnorAlgDep.MilnorKQ.isRatTameCompatible_degOne`: rational form of Blueprint Lemma 9.6 (b).
-/

@[expose] public section

namespace MilnorAlgDep

open WithZero Function VOf

namespace Kronecker

namespace CurveData

variable {L : Type*} [Field L] {l : Subfield L} {Y : Type*} (D : CurveData L l Y)

/-- The rational tame form `B_P(α, β) = m_P β • u_P α - m_P α • u_P β` at a point `P`. -/
noncomputable def ratTameForm (P : Y) :
    VOf (⊥ : Subgroup Lˣ) →ₗ[ℚ] VOf (⊥ : Subgroup Lˣ) →ₗ[ℚ] VOf (D.oneUnits P) :=
  LinearMap.mk₂ ℚ (fun α β ↦ D.ordQ P β • D.unitQ P α - D.ordQ P α • D.unitQ P β)
    (fun α₁ α₂ β ↦ by simp only [map_add, smul_add, add_smul]; abel)
    (fun c α β ↦ by simp only [map_smul, smul_eq_mul, smul_sub, smul_smul, mul_comm])
    (fun α β₁ β₂ ↦ by simp only [map_add, smul_add, add_smul]; abel)
    (fun c α β ↦ by simp only [map_smul, smul_eq_mul, smul_sub, smul_smul, mul_comm])

theorem ratTameForm_apply (P : Y) (α β : VOf (⊥ : Subgroup Lˣ)) :
    D.ratTameForm P α β = D.ordQ P β • D.unitQ P α - D.ordQ P α • D.unitQ P β :=
  rfl

variable {D}

theorem ordQ_cls_eq_zero_of_mem_oneUnits {P : Y} {y : Lˣ} (hy : y ∈ D.oneUnits P) :
    D.ordQ P (cls ⊥ (.ofMul y)) = 0 := by
  rw [ordQ_cls, (ord_eq_zero_iff y.ne_zero).2 (v_eq_one_of_mem_oneUnits hy), Int.cast_zero]

theorem unitQ_cls_eq_zero_of_mem_oneUnits {P : Y} {y : Lˣ} (hy : y ∈ D.oneUnits P) :
    D.unitQ P (cls ⊥ (.ofMul y)) = 0 := by
  rw [unitQ_cls]
  exact cls_eq_zero_of_mem hy

theorem cls_neg_one_eq_zero {H : Subgroup Lˣ} : cls H (.ofMul (-1 : Lˣ)) = 0 :=
  (cls_eq_zero_iff _).2 ⟨2, two_pos, by rw [neg_one_sq]; exact H.one_mem⟩

/-- The rational tame form vanishes on Steinberg pairs: `B_P([a], [b]) = 0` if `a + b = 1`. -/
theorem ratTameForm_cls_cls_eq_zero (P : Y) {a b : Lˣ} (hab : (a : L) + b = 1) :
    D.ratTameForm P (cls ⊥ (.ofMul a)) (cls ⊥ (.ofMul b)) = 0 := by
  rw [ratTameForm_apply]
  have hb : (b : L) = 1 - a := by rw [← hab]; ring
  have ha : (a : L) = 1 - b := by rw [← hab]; ring
  rcases lt_trichotomy (D.v P a) 1 with h | h | h
  · -- `b = 1 - a` is a principal unit
    have hmem : b ∈ D.oneUnits P := by
      rw [mem_oneUnits, hb, sub_sub_cancel_left, Valuation.map_neg]
      exact h
    rw [ordQ_cls_eq_zero_of_mem_oneUnits hmem, unitQ_cls_eq_zero_of_mem_oneUnits hmem, zero_smul,
      smul_zero, sub_zero]
  · rcases lt_trichotomy (D.v P b) 1 with h' | h' | h'
    · have hmem : a ∈ D.oneUnits P := by
        rw [mem_oneUnits, ha, sub_sub_cancel_left, Valuation.map_neg]
        exact h'
      rw [ordQ_cls_eq_zero_of_mem_oneUnits hmem, unitQ_cls_eq_zero_of_mem_oneUnits hmem,
        zero_smul, smul_zero, sub_zero]
    · rw [ordQ_cls, ordQ_cls, (ord_eq_zero_iff a.ne_zero).2 h, (ord_eq_zero_iff b.ne_zero).2 h',
        Int.cast_zero, zero_smul, zero_smul, sub_zero]
    · exfalso
      have : D.v P (b : L) ≤ 1 := by
        rw [hb]
        refine (Valuation.map_sub _ _ _).trans (max_le ?_ h.le)
        rw [map_one]
      exact absurd h' (not_lt.2 this)
  · -- `b = -a (1 - a⁻¹)` with `1 - a⁻¹` a principal unit
    have hinv : D.v P ((a : L)⁻¹) < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    have hu0 : (1 : L) - (a : L)⁻¹ ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      rw [← h0, map_one] at hinv
      exact lt_irrefl 1 hinv
    set u := Units.mk0 _ hu0
    have hmem : u ∈ D.oneUnits P := by
      rw [mem_oneUnits, Units.val_mk0, sub_sub_cancel_left, Valuation.map_neg]
      exact hinv
    have hbu : b = -1 * a * u := Units.ext (by
      simp only [u, Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]
      rw [mul_sub, mul_one, mul_assoc, mul_inv_cancel₀ a.ne_zero, hb]
      ring)
    have hord : D.ordQ P (cls ⊥ (.ofMul b)) = D.ordQ P (cls ⊥ (.ofMul a)) := by
      rw [hbu, cls_mul, cls_mul, cls_neg_one_eq_zero, zero_add, map_add,
        ordQ_cls_eq_zero_of_mem_oneUnits hmem, add_zero]
    have hunit : D.unitQ P (cls ⊥ (.ofMul b)) = D.unitQ P (cls ⊥ (.ofMul a)) := by
      rw [hbu, cls_mul, cls_mul, cls_neg_one_eq_zero, zero_add, map_add,
        unitQ_cls_eq_zero_of_mem_oneUnits hmem, add_zero]
    rw [hord, hunit, sub_self]

variable (D) in
/-- The rational tame symbol at a point `P`: the `ℚ`-linear map `𝒦_*(L) → VOf (1 + 𝔪_P)` with
`ι α * ι β ↦ m_P β • u_P α - m_P α • u_P β` (`tameSymbolQ_ι_mul_ι`). Only its values in degree two
matter (it vanishes in degrees `0` and `1`). -/
noncomputable def tameSymbolQ (P : Y) : MilnorKQ (⊥ : Subgroup Lˣ) →ₗ[ℚ] VOf (D.oneUnits P) :=
  MilnorKQ.ofBilin (D.ratTameForm P) fun _ _ hab ↦ ratTameForm_cls_cls_eq_zero P hab

theorem tameSymbolQ_ι_mul_ι (P : Y) (α β : VOf (⊥ : Subgroup Lˣ)) :
    D.tameSymbolQ P (MilnorKQ.ι ⊥ α * MilnorKQ.ι ⊥ β) =
      D.ordQ P β • D.unitQ P α - D.ordQ P α • D.unitQ P β :=
  MilnorKQ.ofBilin_ι_mul_ι _ _ α β

end CurveData

end Kronecker

namespace MilnorKQ

open MilnorAlgDep.Kronecker

variable {K L : Type*} [Field K] [Field L]

/-- **Rational form of Blueprint Lemma 9.6 (b)**: the degree-one part `ψ = φ₁ : K^×_ℚ → L^×_ℚ` of a
graded homomorphism of rational Milnor rings `φ : 𝒦_*(K) → 𝒦_*(L)` is rationally tame-compatible
with respect to every curve data on `L`: `{z, 1 - z} = 0` in `𝒦_*(K)`, hence
`ι (ψ [z]) * ι (ψ [1 - z]) = 0` in `𝒦_*(L)`, hence so is its rational tame symbol at every point. -/
theorem isRatTameCompatible_degOne
    {φ : MilnorKQ (⊥ : Subgroup Kˣ) →ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ)} (hφ : IsGraded φ)
    {l : Subfield L} {Y : Type*} (D : CurveData L l Y) :
    IsRatTameCompatible D (degOne φ) := by
  intro P z hz
  have h0 : ι ⊥ (degOne φ (cls ⊥ (.ofMul z))) *
      ι ⊥ (degOne φ (cls ⊥ (.ofMul (Units.mk0 _ hz)))) = 0 := by
    rw [← hφ.apply_ι, ← hφ.apply_ι, ← map_mul, ι_mul_ι_eq_zero _ (by simp), map_zero]
  have := congrArg (D.tameSymbolQ P) h0
  rw [CurveData.tameSymbolQ_ι_mul_ι, map_zero, sub_eq_zero] at this
  exact this

end MilnorKQ

end MilnorAlgDep
