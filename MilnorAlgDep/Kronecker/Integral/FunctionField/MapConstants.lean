module

public import MilnorAlgDep.Kronecker.Integral.FunctionField.Main

/-!
# Function fields over arbitrary constant fields, with constants preserved

Blueprint Theorem 9.4 (the abstract theorem, with hypothesis (T1)) applied to the curve data of
function fields of one variable (Blueprint Proposition 9.26): the case of Blueprint Theorem 9.3
over arbitrary constant fields of characteristic `0` (not necessarily algebraic over `ℚ`, for
instance `ℂ`), under the hypothesis that the degree-one part of `φ` maps the constants onto the
constants.

**Theorem.** Let `F / k` and `F' / k'` be algebraic function fields of one variable over fields of
characteristic `0`, and `φ : K^M_*(F) ≃ K^M_*(F')` an isomorphism of graded rings whose degree-one
part `ψ : Fˣ ≃ F'ˣ` maps the constants onto the constants: `c` is algebraic over `k` if and only
if `ψ c` is algebraic over `k'`. Then `φ = τ_*` or `φ = (-1)^deg ∘ τ_*` for a unique field
isomorphism `τ : F ≃ F'`.

This is `MilnorK.exists_eq_mapEquiv_of_map_mem_iff` for `functionFieldCurveData`; the theorem
`MilnorK.exists_eq_mapEquiv_functionField'` is the case where `k` is algebraic over `ℚ`, in which
the hypothesis on the constants is automatic (Blueprint Proposition 9.14).

## Main statements

* `MilnorK.exists_eq_mapEquiv_functionField_of_map_mem_iff`: when `k`, `k'` are algebraically
  closed in `F`, `F'`, with the constants the images of `k` and `k'`.
* `MilnorK.exists_eq_mapEquiv_functionField_of_isAlgebraic_iff`,
  `MilnorK.existsUnique_eq_mapEquiv_functionField_of_isAlgebraic_iff`: in general, with the
  constants the elements algebraic over `k` resp. `k'`.
-/

@[expose] public section

open MilnorAlgDep.Kronecker TauCeti

namespace MilnorAlgDep

namespace Kronecker.FunctionFieldCurve

/-- The constants of `F` over the algebraic closure of `k` in `F` are the elements of `F` algebraic
over `k`. -/
theorem mem_constants_algebraicClosure_iff {k F : Type*} [Field k] [Field F] [Algebra k F]
    {f : F} : f ∈ constants (algebraicClosure k F) F ↔ IsAlgebraic k f := by
  rw [← mem_algebraicClosure_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.property, fun h ↦ ⟨⟨f, h⟩, rfl⟩⟩

end Kronecker.FunctionFieldCurve

namespace MilnorK

variable {k F k' F' : Type*} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] [CharZero k] [CharZero k']

/-- **Blueprint Theorem 9.3 over arbitrary constant fields, with constants preserved**, when `k`
and `k'` are algebraically closed in `F` and `F'`. Let `F / k` and `F' / k'` be algebraic function
fields of one variable over fields of characteristic `0` that are algebraically closed in `F`
resp. `F'`, and `φ : K^M_*(F) ≃+* K^M_*(F')` an isomorphism of graded rings whose degree-one part
maps the constants onto the constants (`c ∈ k ↔ ψ c ∈ k'`, the hypothesis (T1) of
`MilnorK.exists_eq_mapEquiv_of_map_mem_iff`). Then `φ = τ_*` or `φ = (-1)^deg ∘ τ_*` for a field
isomorphism `τ : F ≃+* F'`. No algebraicity of `k` over `ℚ` is assumed. -/
theorem exists_eq_mapEquiv_functionField_of_map_mem_iff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hF' : IsFunctionField k' F')
    (hex' : IsIntegrallyClosedIn k' F') (φ : MilnorK F ≃+* MilnorK F')
    (hφ : IsGraded (φ : MilnorK F →+* MilnorK F'))
    (hT1 : ∀ c : Fˣ, (c : F) ∈ FunctionFieldCurve.constants k F ↔
      (degOneEquiv φ hφ c : F') ∈ FunctionFieldCurve.constants k' F') :
    ∃ τ : F ≃+* F', φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg F') := by
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have := charZero_of_injective_algebraMap (algebraMap k' F').injective
  exact exists_eq_mapEquiv_of_map_mem_iff (functionFieldCurveData k F hF hex)
    (functionFieldCurveData k' F' hF' hex') (functionFieldCurveData_c5 k F hF hex) φ hφ hT1

/-- **Blueprint Theorem 9.3 over arbitrary constant fields, with constants preserved.** Let
`F / k` and `F' / k'` be algebraic function fields of one variable over fields of characteristic
`0` (no algebraicity over `ℚ`), and `φ : K^M_*(F) ≃+* K^M_*(F')` an isomorphism of graded rings
whose degree-one part `ψ` maps the constants onto the constants: for `c ∈ Fˣ`, `c` is algebraic
over `k` if and only if `ψ c` is algebraic over `k'`. Then `φ = τ_*` or `φ = (-1)^deg ∘ τ_*` for a
field isomorphism `τ : F ≃+* F'`. This is `exists_eq_mapEquiv_functionField_of_map_mem_iff` over
the algebraic closures of `k` in `F` and of `k'` in `F'`. -/
theorem exists_eq_mapEquiv_functionField_of_isAlgebraic_iff (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (φ : MilnorK F ≃+* MilnorK F')
    (hφ : IsGraded (φ : MilnorK F →+* MilnorK F'))
    (hT1 : ∀ c : Fˣ, IsAlgebraic k (c : F) ↔ IsAlgebraic k' (degOneEquiv φ hφ c : F')) :
    ∃ τ : F ≃+* F', φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg F') := by
  have : CharZero (algebraicClosure k F) :=
    charZero_of_injective_algebraMap (algebraMap k (algebraicClosure k F)).injective
  have : CharZero (algebraicClosure k' F') :=
    charZero_of_injective_algebraMap (algebraMap k' (algebraicClosure k' F')).injective
  refine exists_eq_mapEquiv_functionField_of_map_mem_iff hF.algebraicClosure inferInstance
    hF'.algebraicClosure inferInstance φ hφ fun c ↦ ?_
  rw [FunctionFieldCurve.mem_constants_algebraicClosure_iff,
    FunctionFieldCurve.mem_constants_algebraicClosure_iff]
  exact hT1 c

/-- **Uniqueness**: under the hypotheses of
`MilnorK.exists_eq_mapEquiv_functionField_of_isAlgebraic_iff`, the field isomorphism `τ` with
`φ = τ_*` or `φ = (-1)^deg ∘ τ_*` is unique (and only one of the two cases occurs,
`MilnorK.mapEquiv_ne_trans_negDeg`). -/
theorem existsUnique_eq_mapEquiv_functionField_of_isAlgebraic_iff (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (φ : MilnorK F ≃+* MilnorK F')
    (hφ : IsGraded (φ : MilnorK F →+* MilnorK F'))
    (hT1 : ∀ c : Fˣ, IsAlgebraic k (c : F) ↔ IsAlgebraic k' (degOneEquiv φ hφ c : F')) :
    ∃! τ : F ≃+* F', φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg F') := by
  have := charZero_of_injective_algebraMap (algebraMap k' F').injective
  obtain ⟨τ, hτ⟩ := exists_eq_mapEquiv_functionField_of_isAlgebraic_iff hF hF' φ hφ hT1
  exact ⟨τ, hτ, fun τ' hτ' ↦ eq_of_eq_mapEquiv_or hτ' hτ⟩

end MilnorK

end MilnorAlgDep
