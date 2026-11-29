module

public import MilnorAlgDep.Kronecker.Integral.FunctionField.LemmaR
public import MilnorAlgDep.Kronecker.Integral.Main

/-!
# The integral Kronecker theorem for function fields of one variable

Blueprint Theorem 9.3, for curves of arbitrary genus: the abstract theorem
(`MilnorK.exists_eq_mapEquiv_of_isAlgebraic`, Blueprint Theorem 9.4) applied to the curve data
of function fields of one variable (`functionFieldCurveData`, Blueprint Proposition 9.26).

**Theorem.** Let `F / k` and `F' / k'` be algebraic function fields of one variable (Tau Ceti's
`TauCeti.IsFunctionField`) over fields of characteristic `0` that are algebraically closed in
`F` resp. `F'` (`IsIntegrallyClosedIn`), with `k` algebraic over `ℚ`. Every isomorphism of graded
rings `φ : K^M_*(F) ≃ K^M_*(F')` of integral Milnor rings is `τ_*` or `(-1)^deg ∘ τ_*` for a
unique field isomorphism `τ : F ≃ F'`.

The hypothesis that `k` is algebraically closed in `F` is no restriction: the algebraic closure
of `k` in `F` is again a field over which `F` is a function field of one variable
(`TauCeti.IsFunctionField.algebraicClosure`), it is algebraically closed in `F`, and it is
algebraic over `ℚ` when `k` is. The primed statements drop the hypothesis this way.

## Main statements

* `MilnorAlgDep.Kronecker.exists_ringEquiv_functionField`: the form with tame-compatible group
  isomorphisms `Fˣ ≃* F'ˣ` (`Kronecker.exists_ringEquiv_of_isAlgebraic`).
* `MilnorAlgDep.MilnorK.exists_eq_mapEquiv_functionField`,
  `MilnorAlgDep.MilnorK.existsUnique_eq_mapEquiv_functionField`: the theorem.
* `MilnorAlgDep.MilnorK.isGraded_iff_functionField`: a ring isomorphism
  `K^M_*(F) ≃+* K^M_*(F')` is graded if and only if it is `τ_*` or `(-1)^deg ∘ τ_*`.
* `MilnorAlgDep.MilnorK.nonempty_ringEquiv_functionField_iff`: `F ≅ F'` if and only if
  `K^M_*(F) ≅ K^M_*(F')` as graded rings.
* `MilnorAlgDep.MilnorK.exists_eq_mapEquiv_functionField'`,
  `MilnorAlgDep.MilnorK.nonempty_ringEquiv_functionField_iff'`: the same without the hypothesis
  that `k` and `k'` are algebraically closed in `F` and `F'`.

## Covered

Isomorphisms of graded rings `K^M_*(F) ≃+* K^M_*(F')` between integral Milnor rings (integer
coefficients), in characteristic `0`, where `F / k` and `F' / k'` are algebraic function fields
of one variable, of arbitrary genus, with or without a place of degree one. Only the constant
field `k` of the source is assumed algebraic over `ℚ`; `k'` is an arbitrary field of
characteristic `0` (a posteriori `F' ≅ F`).

## Not covered

* Rational coefficients (`ℚ ⊗ K^M_*`): the proof uses that the degree-one part of `φ` is a group
  isomorphism `Fˣ ≃* F'ˣ`.
* Homomorphisms that are not isomorphisms: the proof uses the inverse of the degree-one part.
* Fields that are not function fields of one variable, in particular fields that are not
  finitely generated over their constants (for instance the algebraic closure of `ℚ(t)`).
* Characteristic `p` (by this proof). When neither `k` nor `k'` is algebraic over `𝔽_p`, the
  theorem holds by another proof: `MilnorK.exists_eq_mapEquiv_functionField_of_not_isAlgebraic`
  in `Kronecker/Integral/FunctionField/General.lean`.
* Constant fields that are not algebraic over `ℚ`, for instance algebraically closed ones such
  as `ℂ`, without the hypothesis (T1) that the degree-one part of `φ` maps the constants onto the
  constants (by this proof). The theorem holds for arbitrary constant fields of characteristic
  `0` by another proof, which removes the twist of the sharp integral Theorem D with two places:
  `MilnorK.exists_eq_mapEquiv_functionField_of_charZero` in
  `Kronecker/Integral/FunctionField/General.lean`. With (T1), the abstract theorem
  `MilnorK.exists_eq_mapEquiv_of_map_mem_iff` applies to the curve data `functionFieldCurveData`
  over any constant field of characteristic `0`; this case is
  `MilnorK.exists_eq_mapEquiv_functionField_of_map_mem_iff`,
  `MilnorK.exists_eq_mapEquiv_functionField_of_isAlgebraic_iff` and
  `MilnorK.existsUnique_eq_mapEquiv_functionField_of_isAlgebraic_iff` in
  `Kronecker/Integral/FunctionField/MapConstants.lean`.
-/

@[expose] public section

open MilnorAlgDep.Kronecker TauCeti

namespace MilnorAlgDep

namespace Kronecker

namespace FunctionFieldCurve

/-- If `k` is algebraic over `ℚ`, so is every constant of `F`. -/
theorem isAlgebraic_of_mem_constants {k F : Type*} [Field k] [Field F] [Algebra k F] [CharZero k]
    [CharZero F] [Algebra.IsAlgebraic ℚ k] {c : F} (hc : c ∈ constants k F) :
    IsAlgebraic ℚ c := by
  obtain ⟨a, rfl⟩ := mem_constants.mp hc
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom (algebraMap k F).toRatAlgHom

/-- The algebraic closure of `k` in `F` is algebraic over `ℚ` if `k` is. -/
theorem isAlgebraic_algebraicClosure {k F : Type*} [Field k] [Field F] [Algebra k F] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] : Algebra.IsAlgebraic ℚ (algebraicClosure k F) :=
  Algebra.IsAlgebraic.trans ℚ k (algebraicClosure k F)

end FunctionFieldCurve

variable {k F k' F' : Type*} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] [CharZero k] [CharZero k']

/-- **Blueprint Theorem 9.3 for group isomorphisms** (Blueprint Theorem 9.4 with
Proposition 9.26). Let `F / k` and
`F' / k'` be algebraic function fields of one variable over fields of characteristic `0`
algebraically closed in `F` resp. `F'`, with `k` algebraic over `ℚ`, and let `ψ : Fˣ ≃* F'ˣ` be a
group isomorphism such that `ψ` and `ψ⁻¹` are tame-compatible (with respect to the places of
`F' / k'` resp. `F / k`). Then there is a field isomorphism `τ : F ≃+* F'` with `ψ x = τ x` for
all `x`, or `ψ x = (τ x)⁻¹` for all `x`. -/
theorem exists_ringEquiv_functionField [Algebra.IsAlgebraic ℚ k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hF' : IsFunctionField k' F')
    (hex' : IsIntegrallyClosedIn k' F') (ψ : Fˣ ≃* F'ˣ)
    (hψ : IsTameCompatible (functionFieldCurveData k' F' hF' hex') ψ.toMonoidHom)
    (hψ' : IsTameCompatible (functionFieldCurveData k F hF hex) ψ.symm.toMonoidHom) :
    ∃ τ : F ≃+* F', (∀ x : Fˣ, (ψ x : F') = τ x) ∨ (∀ x : Fˣ, (ψ x : F') = (τ x)⁻¹) := by
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have := charZero_of_injective_algebraMap (algebraMap k' F').injective
  exact exists_ringEquiv_of_isAlgebraic (functionFieldCurveData k F hF hex)
    (functionFieldCurveData k' F' hF' hex')
    (fun _ ↦ FunctionFieldCurve.isAlgebraic_of_mem_constants)
    (functionFieldCurveData_c5 k F hF hex) ψ hψ hψ'

end Kronecker

namespace MilnorK

variable {k F k' F' : Type*} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] [CharZero k] [CharZero k']

/-- **Blueprint Theorem 9.3**, when `k` and `k'` are algebraically closed in `F` and `F'`. Let
`F / k` and `F' / k'` be algebraic function fields of one variable (`TauCeti.IsFunctionField`) over
fields of characteristic `0` that are algebraically closed in `F` resp. `F'`, with `k` algebraic
over `ℚ`. Then every isomorphism of graded rings `φ : K^M_*(F) ≃+* K^M_*(F')` of integral Milnor
rings is `τ_*` or `(-1)^deg ∘ τ_*` (multiplication by `(-1)^n` in degree `n`, `MilnorK.negDeg`) for
a field isomorphism `τ : F ≃+* F'`. -/
theorem exists_eq_mapEquiv_functionField [Algebra.IsAlgebraic ℚ k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hF' : IsFunctionField k' F')
    (hex' : IsIntegrallyClosedIn k' F') (φ : MilnorK F ≃+* MilnorK F')
    (hφ : IsGraded (φ : MilnorK F →+* MilnorK F')) :
    ∃ τ : F ≃+* F', φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg F') := by
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have := charZero_of_injective_algebraMap (algebraMap k' F').injective
  exact exists_eq_mapEquiv_of_isAlgebraic (functionFieldCurveData k F hF hex)
    (functionFieldCurveData k' F' hF' hex')
    (fun _ ↦ FunctionFieldCurve.isAlgebraic_of_mem_constants)
    (functionFieldCurveData_c5 k F hF hex) φ hφ

/-- **Uniqueness in the integral Kronecker theorem for function fields**: the field isomorphism
`τ` of `MilnorK.exists_eq_mapEquiv_functionField` is determined by `φ` (and only one of the two
cases occurs, `MilnorK.mapEquiv_ne_trans_negDeg`). -/
theorem existsUnique_eq_mapEquiv_functionField [Algebra.IsAlgebraic ℚ k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hF' : IsFunctionField k' F')
    (hex' : IsIntegrallyClosedIn k' F') (φ : MilnorK F ≃+* MilnorK F')
    (hφ : IsGraded (φ : MilnorK F →+* MilnorK F')) :
    ∃! τ : F ≃+* F', φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg F') := by
  have := charZero_of_injective_algebraMap (algebraMap k' F').injective
  obtain ⟨τ, hτ⟩ := exists_eq_mapEquiv_functionField hF hex hF' hex' φ hφ
  exact ⟨τ, hτ, fun τ' hτ' ↦ eq_of_eq_mapEquiv_or hτ' hτ⟩

/-- **The graded ring isomorphisms of integral Milnor rings of function fields** (Blueprint
Theorem 9.3):
under the hypotheses of `MilnorK.exists_eq_mapEquiv_functionField`, a ring isomorphism
`φ : K^M_*(F) ≃+* K^M_*(F')` is graded if and only if it is `τ_*` or `(-1)^deg ∘ τ_*` for a field
isomorphism `τ : F ≃+* F'`. -/
theorem isGraded_iff_functionField [Algebra.IsAlgebraic ℚ k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hF' : IsFunctionField k' F')
    (hex' : IsIntegrallyClosedIn k' F') (φ : MilnorK F ≃+* MilnorK F') :
    IsGraded (φ : MilnorK F →+* MilnorK F') ↔
      ∃ τ : F ≃+* F', φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg F') :=
  ⟨exists_eq_mapEquiv_functionField hF hex hF' hex' φ,
    fun ⟨_, h⟩ ↦ isGraded_of_eq_mapEquiv_or h⟩

/-- **Function fields of one variable are determined by their integral Milnor rings** (Blueprint
Theorem 9.3, last statement): under the hypotheses of
`MilnorK.exists_eq_mapEquiv_functionField`, the integral Milnor rings `K^M_*(F)` and
`K^M_*(F')` are isomorphic as graded rings if and only if `F` and `F'` are isomorphic fields. -/
theorem nonempty_ringEquiv_functionField_iff [Algebra.IsAlgebraic ℚ k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hF' : IsFunctionField k' F')
    (hex' : IsIntegrallyClosedIn k' F') :
    (∃ φ : MilnorK F ≃+* MilnorK F', IsGraded (φ : MilnorK F →+* MilnorK F')) ↔
      Nonempty (F ≃+* F') := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨τ⟩ ↦ ⟨mapEquiv τ, isGraded_mapEquiv τ⟩⟩
  obtain ⟨τ, -⟩ := exists_eq_mapEquiv_functionField hF hex hF' hex' φ hφ
  exact ⟨τ⟩

/-! ### Without the exactness hypothesis -/

/-- **The integral Kronecker theorem for function fields of one variable**, without exactness of
the constant fields (**Blueprint Theorem 9.3**): for
algebraic function fields of one variable `F / k`, `F' / k'` over fields of characteristic `0`,
with `k` algebraic over `ℚ`, every isomorphism of graded rings `φ : K^M_*(F) ≃+* K^M_*(F')` is
`τ_*` or `(-1)^deg ∘ τ_*` for a field isomorphism `τ : F ≃+* F'`. This is
`MilnorK.exists_eq_mapEquiv_functionField` over the algebraic closures of `k` in `F` and of `k'`
in `F'` (Tau Ceti's `TauCeti.IsFunctionField.algebraicClosure`). -/
theorem exists_eq_mapEquiv_functionField' [Algebra.IsAlgebraic ℚ k] (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (φ : MilnorK F ≃+* MilnorK F')
    (hφ : IsGraded (φ : MilnorK F →+* MilnorK F')) :
    ∃ τ : F ≃+* F', φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg F') := by
  have : CharZero (algebraicClosure k F) :=
    charZero_of_injective_algebraMap (algebraMap k (algebraicClosure k F)).injective
  have : CharZero (algebraicClosure k' F') :=
    charZero_of_injective_algebraMap (algebraMap k' (algebraicClosure k' F')).injective
  have := FunctionFieldCurve.isAlgebraic_algebraicClosure (k := k) (F := F)
  exact exists_eq_mapEquiv_functionField hF.algebraicClosure inferInstance hF'.algebraicClosure
    inferInstance φ hφ

/-- **Function fields of one variable are determined by their integral Milnor rings**, without
exactness of the constant fields: for algebraic function fields of one variable `F / k`,
`F' / k'` over fields of characteristic `0`, with `k` algebraic over `ℚ`, the integral Milnor
rings `K^M_*(F)` and `K^M_*(F')` are isomorphic as graded rings if and only if `F` and `F'` are
isomorphic fields. -/
theorem nonempty_ringEquiv_functionField_iff' [Algebra.IsAlgebraic ℚ k]
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') :
    (∃ φ : MilnorK F ≃+* MilnorK F', IsGraded (φ : MilnorK F →+* MilnorK F')) ↔
      Nonempty (F ≃+* F') := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨τ⟩ ↦ ⟨mapEquiv τ, isGraded_mapEquiv τ⟩⟩
  obtain ⟨τ, -⟩ := exists_eq_mapEquiv_functionField' hF hF' φ hφ
  exact ⟨τ⟩

end MilnorK

end MilnorAlgDep
