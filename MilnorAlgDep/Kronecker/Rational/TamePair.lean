module

public import MilnorAlgDep.Kronecker.Rational.Defs
public import MilnorAlgDep.Kronecker.Integral.Constants

/-!
# The rational tame pair attached to a point

Rational form of Blueprint Lemma 9.9 (step 1 of the proof of the theorem for rational function
fields in the working notes).

Let `ψ : K^×_ℚ → L^×_ℚ` be rationally tame-compatible for curve data `D` on `(L, l)`, `P` a point
of `L`, and `F ⊆ K` a subfield with `ψ [Fˣ] ⊆ C_L` on which `ψ` is torsion-injective
(`ψ [c] = 0` only for roots of unity `c ∈ F`). Then `m = m_P ∘ ψ ∘ [·]` and
`u = u_P ∘ ψ ∘ [·] ∈ VOf (1 + 𝔪_P)` form a `MilnorAlgDep.TamePair K F _`
(`Kronecker.ratTamePair`).

## Main statements

* `Kronecker.ratTamePair`: rational form of Blueprint Lemma 9.9.
* `Kronecker.ratTamePair_m`, `Kronecker.ratTamePair_u`: the values.
* `Kronecker.ordQ_map_eq_zero_of_isAlgebraic`: rational form of Blueprint Proposition 9.14 (b),
  local form: if `x ≠ 0` is algebraic over `F`, then `m_P (ψ [x]) = 0`.
-/

@[expose] public section

namespace MilnorAlgDep

namespace Kronecker

open WithZero Function VOf CurveData

variable {K L : Type*} [Field K] [Field L] {l : Subfield L} {Y : Type*}

/-- **Rational form of Blueprint Lemma 9.9** (the tame pair at a point): for `ψ` rationally
tame-compatible, a point `P` of `L` and a subfield `F ⊆ K` with `ψ [Fˣ] ⊆ C_L` on which `ψ` is
torsion-injective, `m = m_P ∘ ψ ∘ [·]` and `u = u_P ∘ ψ ∘ [·] ∈ ℚ ⊗ (Lˣ ⧸ (1 + 𝔪_P))` form a
`TamePair` for `F ⊆ K`. -/
noncomputable def ratTamePair (D : CurveData L l Y)
    {ψ : VOf (⊥ : Subgroup Kˣ) →ₗ[ℚ] VOf (⊥ : Subgroup Lˣ)} (hψ : IsRatTameCompatible D ψ)
    (P : Y) (F : Subfield K) (hF : ∀ c : Kˣ, (c : K) ∈ F → ψ (cls ⊥ (.ofMul c)) ∈ constSubmodule l)
    (hinj : ∀ c : Kˣ, (c : K) ∈ F → ψ (cls ⊥ (.ofMul c)) = 0 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1) :
    TamePair K F (VOf (D.oneUnits P)) :=
  TamePair.ofAddMonoidHom ((D.ordQ P ∘ₗ ψ).toAddMonoidHom.comp (cls ⊥))
    ((D.unitQ P ∘ₗ ψ).toAddMonoidHom.comp (cls ⊥))
    (fun c hc ↦ ordQ_eq_zero_of_mem (hF c hc))
    (fun c hc hu ↦ hinj c hc (eq_zero_of_unitQ_eq_zero (hF c hc) hu))
    (fun z hz ↦ hψ P z hz)

variable {D : CurveData L l Y} {ψ : VOf (⊥ : Subgroup Kˣ) →ₗ[ℚ] VOf (⊥ : Subgroup Lˣ)}
  (hψ : IsRatTameCompatible D ψ) {P : Y} {F : Subfield K}
  {hF : ∀ c : Kˣ, (c : K) ∈ F → ψ (cls ⊥ (.ofMul c)) ∈ constSubmodule l}
  {hinj : ∀ c : Kˣ, (c : K) ∈ F → ψ (cls ⊥ (.ofMul c)) = 0 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1}

theorem ratTamePair_m {x : K} (hx : x ≠ 0) :
    (ratTamePair D hψ P F hF hinj).m x = D.ordQ P (ψ (cls ⊥ (.ofMul (Units.mk0 x hx)))) := by
  simp [ratTamePair, TamePair.ofAddMonoidHom, hx]

theorem ratTamePair_m_units (x : Kˣ) :
    (ratTamePair D hψ P F hF hinj).m x = D.ordQ P (ψ (cls ⊥ (.ofMul x))) := by
  rw [ratTamePair_m hψ x.ne_zero, Units.mk0_val]

theorem ratTamePair_u {x : K} (hx : x ≠ 0) :
    (ratTamePair D hψ P F hF hinj).u x = D.unitQ P (ψ (cls ⊥ (.ofMul (Units.mk0 x hx)))) := by
  simp [ratTamePair, TamePair.ofAddMonoidHom, hx]

theorem ratTamePair_u_units (x : Kˣ) :
    (ratTamePair D hψ P F hF hinj).u x = D.unitQ P (ψ (cls ⊥ (.ofMul x))) := by
  rw [ratTamePair_u hψ x.ne_zero, Units.mk0_val]

include hψ in
/-- **Rational form of Blueprint Proposition 9.14 (b)**, local form: if `x ≠ 0` is algebraic over
`F`, then `m_P (ψ [x]) = 0`. The valuation ring of the tame pair contains `F` and is integrally
closed, so it contains `x` and `x⁻¹`. -/
theorem ordQ_map_eq_zero_of_isAlgebraic [CharZero K]
    (hF : ∀ c : Kˣ, (c : K) ∈ F → ψ (cls ⊥ (.ofMul c)) ∈ constSubmodule l)
    (hinj : ∀ c : Kˣ, (c : K) ∈ F → ψ (cls ⊥ (.ofMul c)) = 0 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1)
    {x : Kˣ} (hx : IsAlgebraic F (x : K)) :
    D.ordQ P (ψ (cls ⊥ (.ofMul x))) = 0 := by
  set T := ratTamePair D hψ P F hF hinj
  have hO : ∀ c ∈ F, c ∈ T.valuationSubring := fun c hc ↦ TamePair.mem_valuationSubring_of_mem hc
  have hv : T.valuationSubring.valuation (x : K) = 1 :=
    TamePair.valuation_eq_one_of_mem_of_inv_mem x.ne_zero
      (mem_valuationSubring_of_isAlgebraic hO hx)
      (mem_valuationSubring_of_isAlgebraic hO (by simpa using hx.inv))
  have := TamePair.m_eq_zero_of_valuation_eq_one hv
  rwa [ratTamePair_m_units] at this

end Kronecker

end MilnorAlgDep
