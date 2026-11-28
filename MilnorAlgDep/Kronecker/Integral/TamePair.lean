module

public import MilnorAlgDep.Kronecker.Integral.Basic
public import MilnorAlgDep.Kronecker.Places
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# The tame pair attached to a point

Kronecker programme, integral theorem for function fields of curves (issue #35), item E3 of R5
§9 (used in R5 Proposition 4.1 (b) and Lemma 2.2 (1)).

Let `ψ : Kˣ →* Lˣ` be tame-compatible for curve data `D` on `(L, l)`, `P` a point of `L`, and
`F ⊆ K` a subfield with `ψ (Fˣ) ⊆ lˣ` on which `ψ` is torsion-injective. Then
`m = ord_P ∘ ψ` and `u = [ψ (·)] ∈ VOf (1 + 𝔪_P) = ℚ ⊗ (Lˣ ⧸ (1 + 𝔪_P))` form a
`MilnorAlgDep.TamePair K F _` (`Kronecker.tamePair`).

R5 uses `u = [res (ψ (·) ϖ^(-m))] ∈ κ(P)ˣ ⊗ ℚ`; the class of `ψ (·)` itself in
`(Lˣ ⧸ (1 + 𝔪_P)) ⊗ ℚ ≅ (κ(P)ˣ × ℤ) ⊗ ℚ` works equally well (the `ℤ`-component is `m`), and needs
no uniformizer.

## Main statements

* `Kronecker.tamePair`: R5 E3.
* `Kronecker.tamePair_m`: `m x = ord_P (ψ x)`.
* `Kronecker.ord_map_eq_zero_of_isAlgebraic`: R5 Proposition 4.1 (b), local form: if `x ≠ 0` is
  algebraic over `F`, then `ord_P (ψ x) = 0`.
-/

@[expose] public section

namespace MilnorAlgDep

namespace Kronecker

open WithZero Function

variable {K L : Type*} [Field K] [Field L] {l : Subfield L} {Y : Type*}

namespace CurveData

/-- The order at `P` as an additive homomorphism `Additive Lˣ →+ ℤ`. -/
def ordHom (D : CurveData L l Y) (P : Y) : Additive Lˣ →+ ℤ where
  toFun y := D.ord P (y.toMul : L)
  map_zero' := by simp [ord_one]
  map_add' y z := by
    simp only [toMul_add, Units.val_mul]
    exact ord_mul y.toMul.ne_zero z.toMul.ne_zero

theorem ordHom_apply (D : CurveData L l Y) (P : Y) (y : Lˣ) :
    D.ordHom P (.ofMul y) = D.ord P (y : L) := rfl

end CurveData

open CurveData

/-- **R5 E3** (Kronecker programme, integral theorem; issue #35): for `ψ` tame-compatible, a
point `P` of `L` and a subfield `F ⊆ K` with `ψ (Fˣ) ⊆ lˣ` on which `ψ` is torsion-injective,
`m = ord_P ∘ ψ` and `u = [ψ (·)] ∈ ℚ ⊗ (Lˣ ⧸ (1 + 𝔪_P))` form a `TamePair` for `F ⊆ K`. -/
noncomputable def tamePair (D : CurveData L l Y) {ψ : Kˣ →* Lˣ} (hψ : IsTameCompatible D ψ)
    (P : Y) (F : Subfield K) (hF : ∀ c : Kˣ, (c : K) ∈ F → (ψ c : L) ∈ l)
    (hinj : ∀ c : Kˣ, (c : K) ∈ F → ψ c = 1 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1) :
    TamePair K F (VOf (D.oneUnits P)) :=
  TamePair.ofAddMonoidHom ((Int.castAddHom ℚ).comp ((D.ordHom P).comp ψ.toAdditive))
    ((VOf.cls (D.oneUnits P)).comp ψ.toAdditive)
    (fun c hc ↦ by
      simp only [AddMonoidHom.coe_comp, comp_apply, MonoidHom.toAdditive_apply_apply,
        toMul_ofMul, ordHom_apply, Int.coe_castAddHom, Int.cast_eq_zero]
      exact ord_eq_zero_of_mem (hF c hc))
    (fun c hc hu ↦ by
      simp only [AddMonoidHom.coe_comp, comp_apply, MonoidHom.toAdditive_apply_apply,
        toMul_ofMul] at hu
      obtain ⟨n, hn, hmem⟩ := (VOf.cls_eq_zero_iff _).1 hu
      have hcn : (c ^ n : K) ∈ F := pow_mem hc n
      have h1 : ψ (c ^ n) = 1 := by
        rw [map_pow]
        refine eq_one_of_mem_oneUnits hmem ?_
        rw [Units.val_pow_eq_pow_val]
        exact pow_mem (hF c hc) n
      obtain ⟨N, hN, hcN⟩ := hinj (c ^ n) (by rwa [Units.val_pow_eq_pow_val]) h1
      exact ⟨n * N, Nat.mul_ne_zero hn.ne' hN, by rw [pow_mul, hcN]⟩)
    (fun z hz ↦ by
      have := hψ.smul_cls_eq P 1 z hz
      simp only [one_zpow, mul_one] at this
      simpa only [AddMonoidHom.coe_comp, comp_apply, MonoidHom.toAdditive_apply_apply,
        toMul_ofMul, ordHom_apply, Int.coe_castAddHom] using this)

variable {D : CurveData L l Y} {ψ : Kˣ →* Lˣ} (hψ : IsTameCompatible D ψ) {P : Y}
  {F : Subfield K}
include hψ

theorem tamePair_m {hF : ∀ c : Kˣ, (c : K) ∈ F → (ψ c : L) ∈ l}
    {hinj : ∀ c : Kˣ, (c : K) ∈ F → ψ c = 1 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1} {x : K} (hx : x ≠ 0) :
    (tamePair D hψ P F hF hinj).m x = D.ord P (ψ (Units.mk0 x hx) : L) := by
  simp [tamePair, TamePair.ofAddMonoidHom, hx, ordHom_apply]

theorem tamePair_m_units {hF : ∀ c : Kˣ, (c : K) ∈ F → (ψ c : L) ∈ l}
    {hinj : ∀ c : Kˣ, (c : K) ∈ F → ψ c = 1 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1} (x : Kˣ) :
    (tamePair D hψ P F hF hinj).m x = D.ord P (ψ x : L) := by
  rw [tamePair_m hψ x.ne_zero, Units.mk0_val]

/-- **R5 Proposition 4.1 (b)**, local form (Kronecker programme, integral theorem; issue #35):
if `x ≠ 0` is algebraic over `F`, then `ord_P (ψ x) = 0`. The valuation ring of the tame pair
contains `F` and is integrally closed, so it contains `x` and `x⁻¹`. -/
theorem ord_map_eq_zero_of_isAlgebraic [CharZero K] (hF : ∀ c : Kˣ, (c : K) ∈ F → (ψ c : L) ∈ l)
    (hinj : ∀ c : Kˣ, (c : K) ∈ F → ψ c = 1 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1)
    {x : Kˣ} (hx : IsAlgebraic F (x : K)) :
    D.ord P (ψ x : L) = 0 := by
  set T := tamePair D hψ P F hF hinj
  have hint (y : K) (hy : IsAlgebraic F y) : y ∈ T.valuationSubring := by
    have hyF : IsIntegral F y := hy.isIntegral
    have hyO : IsIntegral T.valuationSubring y := by
      obtain ⟨p, hp, hpy⟩ := hyF
      refine ⟨p.map (Subring.inclusion (TamePair.subring_le_valuationSubring (P := T))),
        hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hpy
    exact IsIntegrallyClosed.isIntegral_iff.1 hyO |>.elim fun r hr ↦ hr ▸ r.property
  have hv : T.valuationSubring.valuation (x : K) = 1 :=
    TamePair.valuation_eq_one_of_mem_of_inv_mem x.ne_zero (hint _ hx)
      (hint _ (by simpa using hx.inv))
  have := TamePair.m_eq_zero_of_valuation_eq_one hv
  rw [tamePair_m_units] at this
  exact_mod_cast this

end Kronecker

end MilnorAlgDep
