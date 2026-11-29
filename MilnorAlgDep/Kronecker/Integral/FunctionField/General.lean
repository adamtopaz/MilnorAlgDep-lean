module

public import MilnorAlgDep.Milnor.Integral.NoTwist
public import MilnorAlgDep.Kronecker.Integral.FunctionField.Main
public import Mathlib.FieldTheory.PrimeField

/-!
# The integral theorem for function fields of one variable over arbitrary constant fields

Not in the blueprint: it extends Blueprint Theorem 9.3 (function fields of one variable over
constant fields algebraic over `ℚ`) to arbitrary constant fields of characteristic `0`, and to
positive characteristic when the constant fields are not algebraic over `𝔽_p`, two cases left open
in Blueprint Remark 9.29 ((3) and (4)). See `notes/integral.md`, Section 5.

**Theorem (F).** Let `k`, `k'` be fields of characteristic `0` and `F / k`, `F' / k'` algebraic
function fields of one variable (Tau Ceti's `TauCeti.IsFunctionField`). Every isomorphism of graded
rings `φ : K^M_*(F) ≃+* K^M_*(F')` of integral Milnor rings is `τ_*` or `(-1)^deg ∘ τ_*` for a
unique field isomorphism `τ : F ≃+* F'`.

*Proof.* If `k` is algebraic over `ℚ`, this is Blueprint Theorem 9.3
(`MilnorK.exists_eq_mapEquiv_functionField'`); if `k'` is, the same theorem for `φ⁻¹`. Otherwise
`F` and `F'` contain two elements algebraically independent over `ℚ` (an element of `k`
transcendental over `ℚ` and an element of `F` transcendental over `k`), the zero and the pole of
an element of `F` transcendental over `k` are two places of `F / k`, at which no root of unity
`η ≠ 1` is a principal unit, and the no-twist theorem
(`MilnorAlgDep.Milnor.Integral.NoTwist`) applies.

**Theorem (P).** The last argument works in every characteristic: for function fields of one
variable `F / k`, `F' / k'` such that neither `k` nor `k'` is algebraic over its prime field, every
graded ring isomorphism `K^M_*(F) ≃+* K^M_*(F')` is `τ_*` or `(-1)^deg ∘ τ_*` for a unique `τ`.

## Main statements

* `MilnorK.eq_id_functionField`: a function field of one variable has no twist (any
  characteristic).
* `MilnorK.exists_eq_mapEquiv_functionField_of_not_isAlgebraic`, `existsUnique_…`,
  `MilnorK.nonempty_ringEquiv_functionField_iff_of_not_isAlgebraic`: Theorem (P) (any
  characteristic, constant fields not algebraic over the prime field).
* `MilnorK.exists_eq_mapEquiv_functionField_of_charZero`, `existsUnique_…`, `isGraded_iff_…`,
  `MilnorK.nonempty_ringEquiv_functionField_iff_of_charZero`: Theorem (F) (characteristic `0`,
  arbitrary constant fields).
* `Kronecker.FunctionFieldCurve.eq_one_of_isOfFinOrder`: at a place of `F / k`, no root of unity
  `η ≠ 1` is a principal unit; `Kronecker.FunctionFieldCurve.exists_algebraicIndependent_bot`: two
  elements algebraically independent over the prime field.
-/

@[expose] public section

open TauCeti

namespace MilnorAlgDep

namespace Kronecker

namespace FunctionFieldCurve

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- At a place of `F / k`, no root of unity `η ≠ 1` of `F` is a principal unit, in any
characteristic: an integer that is non-zero in `F` is a non-zero constant, of valuation `1`
(`MilnorK.eq_one_of_isOfFinOrder_of_valuation_sub_one_lt_one`). -/
theorem eq_one_of_isOfFinOrder (P : Place k F) {η : Fˣ} (hη : IsOfFinOrder η)
    (h : P.valuation ((η : F) - 1) < 1) : η = 1 :=
  MilnorK.eq_one_of_isOfFinOrder_of_valuation_sub_one_lt_one P.valuation (fun n hn ↦ by
    have hn' : (n : k) ≠ 0 := fun h0 ↦ hn (by rw [← map_natCast (algebraMap k F), h0, map_zero])
    rw [← map_natCast (algebraMap k F)]
    exact P.isTrivialOn.eq_one _ hn') hη h

/-- If `k` has an element `c` transcendental over its prime field and `F / k` is a function field
of one variable, then `F` contains two elements algebraically independent over its prime field:
the image of `c` and an element of `F` transcendental over `k`. -/
theorem exists_algebraicIndependent_bot (hF : IsFunctionField k F) {c : k}
    (hc : Transcendental (⊥ : Subfield k) c) :
    ∃ x : Fin 2 → F, AlgebraicIndependent (⊥ : Subfield F) x := by
  obtain ⟨s, hs⟩ := hF.exists_transcendental
  have h₁ : AlgebraicIndependent (⊥ : Subfield k) (fun _ : Unit ↦ c) :=
    algebraicIndependent_unique_type_iff.2 hc
  have h₂ : AlgebraicIndependent k (fun _ : Unit ↦ s) := algebraicIndependent_unique_type_iff.2 hs
  have h₃ := AlgebraicIndependent.sumElim_comp h₁ h₂
  have h₄ : AlgebraicIndependent (⊥ : Subfield F)
      (Sum.elim (fun _ : Unit ↦ s) (algebraMap k F ∘ fun _ : Unit ↦ c)) :=
    (algebraicIndependent_ringHom_iff_of_comp_eq (botEquiv (algebraMap k F)) (RingHom.id F)
      Function.injective_id rfl).2 h₃
  refine ⟨_, h₄.comp ![Sum.inl (), Sum.inr ()] ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

end FunctionFieldCurve

end Kronecker

namespace MilnorK

open MilnorAlgDep.Kronecker MilnorAlgDep.Kronecker.FunctionFieldCurve

section General

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Function fields of one variable have no twist**, in any characteristic (not in the
blueprint; `notes/integral.md`, §5): if `F / k` is a function field of one
variable, every Steinberg-compatible `ψ : Fˣ →* Fˣ` with `ψ x / x` of finite order for all `x` is
the identity. The zero and the pole of an element transcendental over `k` are two places, and
`MilnorK.eq_id_of_valuation_lt_one_lt` applies. -/
theorem eq_id_functionField (hF : IsFunctionField k F) {ψ : Fˣ →* Fˣ}
    (hψ : ∀ x, IsOfFinOrder (ψ x / x)) (hst : IsSteinberg ψ) : ψ = MonoidHom.id Fˣ := by
  obtain ⟨s, hs⟩ := hF.exists_transcendental
  have hs0 : s ≠ 0 := hs.ne_zero
  obtain ⟨P, hP⟩ := Place.exists_ord_pos hF hs
  obtain ⟨Q, hQ⟩ := Place.exists_ord_neg hF hs
  have h₁ : P.valuation s < 1 := (P.valuation_lt_one_iff_ord_pos hs0).2 hP
  have h₂ : 1 < Q.valuation s := by
    rw [Q.valuation_eq_exp_neg_ord hs0, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  exact eq_id_of_valuation_lt_one_lt P.valuation_surjective Q.valuation_surjective
    (fun _ hη h ↦ eq_one_of_isOfFinOrder P hη h) (fun _ hη h ↦ eq_one_of_isOfFinOrder Q hη h)
    h₁ h₂ hψ hst

variable {k' F' : Type*} [Field k'] [Field F'] [Algebra k' F']

/-- An element transcendental over the prime field, from "not algebraic over the prime field". -/
theorem exists_transcendental_of_not_isAlgebraic {K : Type*} [Field K]
    (hK : ¬ Algebra.IsAlgebraic (⊥ : Subfield K) K) :
    ∃ c : K, Transcendental (⊥ : Subfield K) c := by
  by_contra h
  simp only [not_exists, Transcendental, not_not] at h
  exact hK ⟨h⟩

/-- **The integral theorem for function fields of one variable whose constant fields are not
algebraic over the prime field**, in any characteristic (not in the blueprint: it extends Blueprint
Theorem 9.3 to constant fields that are not algebraic over `ℚ`, and to positive characteristic,
cases left open in Blueprint Remark 9.29; `notes/integral.md`, Theorem P). Let
`F / k` and `F' / k'` be algebraic function fields of one variable (`TauCeti.IsFunctionField`)
such that neither `k` nor `k'` is algebraic over its prime field (`ℚ` or `𝔽_p`). Then every
isomorphism of graded rings `φ : K^M_*(F) ≃+* K^M_*(F')` of integral Milnor rings is `τ_*` or
`(-1)^deg ∘ τ_*` for a field isomorphism `τ : F ≃+* F'`.

Proof: `F` and `F'` contain two elements algebraically independent over the prime field, a place
of `F / k` gives (ND), and `F` has no twist (`MilnorK.eq_id_functionField`); so the sharp integral
Theorem D (`MilnorK.integralTheoremD_sharp`) gives the result
(`MilnorK.exists_eq_mapEquiv_of_forall_eq_id`). -/
theorem exists_eq_mapEquiv_functionField_of_not_isAlgebraic (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (hk : ¬ Algebra.IsAlgebraic (⊥ : Subfield k) k)
    (hk' : ¬ Algebra.IsAlgebraic (⊥ : Subfield k') k') (φ : MilnorK F ≃+* MilnorK F')
    (hφ : IsGraded (φ : MilnorK F →+* MilnorK F')) :
    ∃ τ : F ≃+* F', φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg F') := by
  obtain ⟨c, hc⟩ := exists_transcendental_of_not_isAlgebraic hk
  obtain ⟨c', hc'⟩ := exists_transcendental_of_not_isAlgebraic hk'
  obtain ⟨P⟩ := Place.nonempty hF
  exact exists_eq_mapEquiv_of_forall_eq_id (exists_algebraicIndependent_bot hF hc)
    (exists_algebraicIndependent_bot hF' hc')
    (fun _ hℓ _ ↦ exists_forall_not_isOfFinOrder_div_pow_of_mulEquiv (degOneEquiv φ hφ)
      (exists_forall_not_isOfFinOrder_div_pow P.valuation_surjective hℓ.two_le))
    (fun _ hψ hst ↦ eq_id_functionField hF hψ hst) φ hφ

/-- **Uniqueness** in `MilnorK.exists_eq_mapEquiv_functionField_of_not_isAlgebraic` (not in the
blueprint): the field isomorphism `τ` is unique, and only one of the two cases occurs
(`MilnorK.mapEquiv_ne_trans_negDeg_of_transcendental`). -/
theorem existsUnique_eq_mapEquiv_functionField_of_not_isAlgebraic (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (hk : ¬ Algebra.IsAlgebraic (⊥ : Subfield k) k)
    (hk' : ¬ Algebra.IsAlgebraic (⊥ : Subfield k') k') (φ : MilnorK F ≃+* MilnorK F')
    (hφ : IsGraded (φ : MilnorK F →+* MilnorK F')) :
    ∃! τ : F ≃+* F', φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg F') := by
  obtain ⟨c, hc⟩ := exists_transcendental_of_not_isAlgebraic hk
  obtain ⟨x, hx⟩ := exists_algebraicIndependent_bot hF hc
  obtain ⟨τ, hτ⟩ := exists_eq_mapEquiv_functionField_of_not_isAlgebraic hF hF' hk hk' φ hφ
  exact ⟨τ, hτ, fun τ' hτ' ↦ eq_of_eq_mapEquiv_or_of_transcendental (hx.transcendental 0) hτ' hτ⟩

/-- **Function fields of one variable are determined by their integral Milnor rings**, when the
constant fields are not algebraic over the prime field, in any characteristic (not in the
blueprint): `K^M_*(F) ≅ K^M_*(F')` as graded rings if and only if `F ≅ F'`. -/
theorem nonempty_ringEquiv_functionField_iff_of_not_isAlgebraic (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (hk : ¬ Algebra.IsAlgebraic (⊥ : Subfield k) k)
    (hk' : ¬ Algebra.IsAlgebraic (⊥ : Subfield k') k') :
    (∃ φ : MilnorK F ≃+* MilnorK F', IsGraded (φ : MilnorK F →+* MilnorK F')) ↔
      Nonempty (F ≃+* F') := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨τ⟩ ↦ ⟨mapEquiv τ, isGraded_mapEquiv τ⟩⟩
  obtain ⟨τ, -⟩ := exists_eq_mapEquiv_functionField_of_not_isAlgebraic hF hF' hk hk' φ hφ
  exact ⟨τ⟩

end General

section Symm

variable {K L : Type*} [Field K] [Field L]

/-- If `φ⁻¹` is `τ_*` or `(-1)^deg ∘ τ_*`, then `φ` is `(τ⁻¹)_*` or `(-1)^deg ∘ (τ⁻¹)_*`. -/
theorem eq_mapEquiv_or_of_symm {φ : MilnorK K ≃+* MilnorK L} {τ : L ≃+* K}
    (h : φ.symm = mapEquiv τ ∨ φ.symm = (mapEquiv τ).trans (negDeg K)) :
    φ = mapEquiv τ.symm ∨ φ = (mapEquiv τ.symm).trans (negDeg L) := by
  rcases h with h | h
  · refine eq_mapEquiv_or_of_forall_apply_ι (ε := 1) fun x ↦ (RingEquiv.eq_symm_apply φ).1 ?_
    rw [h, Units.val_one, zpow_one, mapEquiv_ι]
    congr 2
    ext
    simp
  · refine eq_mapEquiv_or_of_forall_apply_ι (ε := -1) fun x ↦ (RingEquiv.eq_symm_apply φ).1 ?_
    rw [h, trans_negDeg_mapEquiv_ι]
    congr 2
    ext
    simp

end Symm

section CharZero

variable {k F k' F' : Type*} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] [CharZero k] [CharZero k']

/-- In characteristic `0`, a field is algebraic over its prime field if and only if it is
algebraic over `ℚ`. -/
theorem isAlgebraic_bot_iff_isAlgebraic_rat {K : Type*} [Field K] [CharZero K] :
    Algebra.IsAlgebraic (⊥ : Subfield K) K ↔ Algebra.IsAlgebraic ℚ K := by
  have h (x : K) : IsAlgebraic (⊥ : Subfield K) x ↔ IsAlgebraic ℚ x :=
    isAlgebraic_ringHom_iff_of_comp_eq (Subfield.botEquivRat (K := K)).symm (RingHom.id K)
      Function.injective_id (Subsingleton.elim _ _)
  simp only [Algebra.isAlgebraic_def, h]

/-- **The integral theorem for function fields of one variable in characteristic `0`, over
arbitrary constant fields** (not in the blueprint: it removes the hypothesis "`k` algebraic over
`ℚ`" from Blueprint Theorem 9.3, settling the case of constant fields not algebraic over `ℚ` left
open in Blueprint Remark 9.29; `notes/integral.md`, Theorem F). Let `k`, `k'` be fields
of characteristic `0` and `F / k`, `F' / k'` algebraic function fields of one variable
(`TauCeti.IsFunctionField`). Then every isomorphism of graded rings `φ : K^M_*(F) ≃+* K^M_*(F')` of
integral Milnor rings is `τ_*` or `(-1)^deg ∘ τ_*` (`MilnorK.negDeg`) for a field isomorphism
`τ : F ≃+* F'`.

Proof by cases: if `k` is algebraic over `ℚ`, this is `MilnorK.exists_eq_mapEquiv_functionField'`;
if `k'` is, the same theorem for `φ⁻¹`; otherwise
`MilnorK.exists_eq_mapEquiv_functionField_of_not_isAlgebraic` (two places kill the twists of the
sharp integral Theorem D). -/
theorem exists_eq_mapEquiv_functionField_of_charZero (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (φ : MilnorK F ≃+* MilnorK F')
    (hφ : IsGraded (φ : MilnorK F →+* MilnorK F')) :
    ∃ τ : F ≃+* F', φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg F') := by
  by_cases hk : Algebra.IsAlgebraic ℚ k
  · exact exists_eq_mapEquiv_functionField' hF hF' φ hφ
  by_cases hk' : Algebra.IsAlgebraic ℚ k'
  · obtain ⟨τ, hτ⟩ := exists_eq_mapEquiv_functionField' hF' hF φ.symm hφ.symm
    exact ⟨τ.symm, eq_mapEquiv_or_of_symm hτ⟩
  exact exists_eq_mapEquiv_functionField_of_not_isAlgebraic hF hF'
    (isAlgebraic_bot_iff_isAlgebraic_rat.not.2 hk) (isAlgebraic_bot_iff_isAlgebraic_rat.not.2 hk')
    φ hφ

/-- **Uniqueness** in `MilnorK.exists_eq_mapEquiv_functionField_of_charZero` (not in the
blueprint): the field isomorphism `τ` is determined by `φ`, and only one of the two cases occurs
(`MilnorK.mapEquiv_ne_trans_negDeg`). -/
theorem existsUnique_eq_mapEquiv_functionField_of_charZero (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (φ : MilnorK F ≃+* MilnorK F')
    (hφ : IsGraded (φ : MilnorK F →+* MilnorK F')) :
    ∃! τ : F ≃+* F', φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg F') := by
  have := charZero_of_injective_algebraMap (algebraMap k' F').injective
  obtain ⟨τ, hτ⟩ := exists_eq_mapEquiv_functionField_of_charZero hF hF' φ hφ
  exact ⟨τ, hτ, fun τ' hτ' ↦ eq_of_eq_mapEquiv_or hτ' hτ⟩

/-- **The graded ring isomorphisms of integral Milnor rings of function fields in characteristic
`0`** (not in the blueprint; Blueprint Theorem 9.3 without hypothesis on the constants): a ring
isomorphism `φ : K^M_*(F) ≃+* K^M_*(F')` is graded if and only if it is `τ_*` or
`(-1)^deg ∘ τ_*` for a field isomorphism `τ : F ≃+* F'`. -/
theorem isGraded_iff_functionField_of_charZero (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (φ : MilnorK F ≃+* MilnorK F') :
    IsGraded (φ : MilnorK F →+* MilnorK F') ↔
      ∃ τ : F ≃+* F', φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg F') :=
  ⟨exists_eq_mapEquiv_functionField_of_charZero hF hF' φ,
    fun ⟨_, h⟩ ↦ isGraded_of_eq_mapEquiv_or h⟩

/-- **Function fields of one variable in characteristic `0` are determined by their integral
Milnor rings**, over arbitrary constant fields (not in the blueprint; Blueprint Theorem 9.3
without hypothesis on the constants): `K^M_*(F) ≅ K^M_*(F')` as graded rings if and only if
`F ≅ F'` as fields. -/
theorem nonempty_ringEquiv_functionField_iff_of_charZero (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') :
    (∃ φ : MilnorK F ≃+* MilnorK F', IsGraded (φ : MilnorK F →+* MilnorK F')) ↔
      Nonempty (F ≃+* F') := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨τ⟩ ↦ ⟨mapEquiv τ, isGraded_mapEquiv τ⟩⟩
  obtain ⟨τ, -⟩ := exists_eq_mapEquiv_functionField_of_charZero hF hF' φ hφ
  exact ⟨τ⟩

end CharZero

end MilnorK

end MilnorAlgDep
