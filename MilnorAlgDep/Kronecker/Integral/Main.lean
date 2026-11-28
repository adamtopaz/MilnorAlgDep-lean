module

public import MilnorAlgDep.Kronecker.Integral.Theorem
public import MilnorAlgDep.Kronecker.Integral.Milnor
public import MilnorAlgDep.Kronecker.Integral.RatFunc
public import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# The integral Kronecker theorem for rational function fields

Theorems 1 and 2 of the proof of the integral theorem for curves (Kronecker programme,
issue #35): the assembly of items E2, E16 and E17 of §9.

**Theorem.** Let `k` and `l` be fields of characteristic `0`, with `k` algebraic over `ℚ`. Every
isomorphism of graded rings `φ : K^M_*(k(t)) ≃ K^M_*(l(t))` between the integral Milnor rings is
induced by a field isomorphism `τ : k(t) ≃ l(t)` up to the sign `(-1)^n` in degree `n`:
`φ = τ_*` or `φ = (-1)^deg ∘ τ_*`, and `τ` and the sign are determined by `φ`. In particular
`k(t) ≅ l(t)` as fields if and only if their integral Milnor rings are isomorphic as graded rings,
and the graded ring automorphisms of `K^M_*(ℚ(t))` are exactly the `τ_*` and `(-1)^deg ∘ τ_*`
for the field automorphisms `τ` of `ℚ(t)`.

This is the integral Kronecker theorem for curves in the case of rational function fields
(genus 0 with a rational point). It needs no arithmetic input: neither the vanishing of
`ℚ ⊗ K₂` of the constants (`Kronecker/Tate.lean`) nor finiteness of torsion points on curves
in `𝔾_m²` (`Kronecker/Lang/`), the two inputs of the approach with rational coefficients
(`notes/kronecker.tex`). The only use of "`k` algebraic over `ℚ`" is to show that the
degree-one part of `φ` maps the constants onto the constants (Proposition 4.1 (d)); for
arbitrary constant fields of characteristic `0` this is the hypothesis (T1) of
`MilnorK.exists_eq_mapEquiv_of_map_mem_iff`.

## Ingredients

* Degree one and tame symbols (§1.1, §1.2, E2), `Kronecker/Integral/Milnor.lean`: the degree-one
  part `ψ : Kˣ ≃* Lˣ` of `φ` (`MilnorK.degOneEquiv`), and `ψ`, `ψ⁻¹` are tame-compatible because
  `{ψ z, ψ (1 - z)} = 0` and the tame symbol (Tau Ceti's `Valuation.tameSymbol`) extends to
  `K^M_*`.
* The local theory (Lemma 2.2, E3, E8–E10): the partial places of a tame pair are places
  (`Kronecker/Places.lean`), applied to `(ord_P ∘ ψ, [ψ])` (`Kronecker/Integral/TamePair.lean`),
  gives a bijection of points with signs `r_P = ±1` (`Kronecker/Integral/Local.lean`).
* The constants (Proposition 4.1, E4–E6), `Kronecker/Integral/Constants.lean`: if `k` is
  algebraic over `ℚ`, `ψ⁻¹(lˣ) = kˣ`.
* The signs (Proposition 4.2, E12–E13), `Kronecker/Integral/Signs.lean`: all `r_P` are equal,
  by (C5) on `K`.
* Additivity (§3, E14–E15): `Kronecker/Additivity.lean` (additivity from zeros, poles and the
  fibre over one) and `Kronecker/Integral/Global.lean` (the field isomorphism); the abstract
  theorem is `Kronecker/Integral/Theorem.lean` (E16).
* Curve data for `k(t)` (E17), `Kronecker/Integral/RatFunc.lean`: the places of `k(t)` (Tau
  Ceti's `TauCeti.Place`, Mathlib's Ostrowski theorem), the product formula, finite ramification
  and (C5).

## Main statements

* `MilnorK.exists_eq_mapEquiv_of_isAlgebraic`: **the abstract main theorem**: for curve data with
  (C5) on `K`, characteristic `0` and constants `k` algebraic over `ℚ`, every graded ring
  isomorphism `φ : K^M_*(K) ≃+* K^M_*(L)` is `τ_*` or `(-1)^deg ∘ τ_*`;
  `MilnorK.existsUnique_eq_mapEquiv_of_isAlgebraic` (uniqueness) and
  `MilnorK.isGraded_iff_of_isAlgebraic` (a ring isomorphism is graded iff it is of this form).
* `MilnorK.exists_eq_mapEquiv_of_map_mem_iff`: the same for arbitrary constant fields of
  characteristic `0`, under (T1) for the degree-one part of `φ`.
* `MilnorK.exists_eq_mapEquiv_ratFunc`, `MilnorK.existsUnique_eq_mapEquiv_ratFunc`: **the theorem
  for rational function fields**, `k`, `l` of characteristic `0`, `k` algebraic over `ℚ`.
* `MilnorK.nonempty_ringEquiv_ratFunc_iff`: `k(t) ≅ l(t)` iff `K^M_*(k(t)) ≅ K^M_*(l(t))` as graded
  rings.
* `MilnorK.isGraded_iff_ratFunc_rat`: the graded ring automorphisms of `K^M_*(ℚ(t))`.

## Not covered

Curves of positive genus and function fields that are not rational, including genus-0 curves
without a rational point, are covered by `Kronecker/Integral/FunctionField/Main.lean`: it
constructs curve data with (C5) from Riemann–Roch for every function field of one variable in
characteristic `0` and applies the abstract theorem (`MilnorK.exists_eq_mapEquiv_functionField`,
and `MilnorK.exists_eq_mapEquiv_functionField'` without the hypothesis that `k` is algebraically
closed in `F`). Not covered:

* Rational coefficients (`ℚ ⊗ K^M_*`): the proof uses that the degree-one part of `φ` is a group
  isomorphism `Kˣ ≃* Lˣ` (not a map to `Lˣ ⊗ ℚ`), for instance to extend it by `0 ↦ 0` to a map
  `K → L`.
* Homomorphisms which are not isomorphisms: the proof uses the inverse `ψ⁻¹` of the degree-one
  part (its tame compatibility, and the bijection of points).
* Fields that are not function fields of one variable, in particular fields that are not
  finitely generated over their constants.
* Characteristic `p`.
* Constant fields that are not algebraic over `ℚ`, for instance algebraically closed ones such
  as `ℂ`, without the hypothesis (T1) of `MilnorK.exists_eq_mapEquiv_of_map_mem_iff`.
-/

@[expose] public section

open MilnorAlgDep.Kronecker

namespace MilnorAlgDep

namespace MilnorK

/-! ### Uniqueness -/

section Uniqueness

variable {K L : Type*} [Field K] [Field L]

/-- `(-1)^deg ∘ τ_*` maps `ι x` to `ι (τ x)⁻¹`. -/
theorem trans_negDeg_mapEquiv_ι (τ : K ≃+* L) (a : Kˣ) :
    (mapEquiv τ).trans (negDeg L) (ι K (.ofMul a)) =
      ι L (.ofMul (Units.map (τ : K →* L) a)⁻¹) := by
  rw [RingEquiv.trans_apply, mapEquiv_ι, negDeg_ι, ofMul_inv, map_neg]

/-- `τ_*` determines `τ`. -/
theorem mapEquiv_injective : Function.Injective (mapEquiv : (K ≃+* L) → _) := by
  intro τ τ' h
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, map_zero]
  · have h1 := RingEquiv.congr_fun h (ι K (.ofMul (Units.mk0 x hx)))
    rw [mapEquiv_ι, mapEquiv_ι, ι_inj, Additive.ofMul.injective.eq_iff] at h1
    exact congrArg Units.val h1

/-- `(-1)^deg ∘ τ_*` determines `τ`. -/
theorem trans_negDeg_mapEquiv_injective :
    Function.Injective fun τ : K ≃+* L ↦ (mapEquiv τ).trans (negDeg L) := by
  intro τ τ' h
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, map_zero]
  · have h1 := RingEquiv.congr_fun h (ι K (.ofMul (Units.mk0 x hx)))
    simp only at h1
    rw [trans_negDeg_mapEquiv_ι, trans_negDeg_mapEquiv_ι, ι_inj, Additive.ofMul.injective.eq_iff,
      inv_inj] at h1
    exact congrArg Units.val h1

/-- In characteristic `0`, `τ_*` is never `(-1)^deg ∘ τ'_*`: the two cases of the main theorem
exclude each other (`τ 2 = 2 ≠ 2⁻¹ = (τ' 2)⁻¹`). -/
theorem mapEquiv_ne_trans_negDeg [CharZero L] (τ τ' : K ≃+* L) :
    mapEquiv τ ≠ (mapEquiv τ').trans (negDeg L) := by
  intro h
  have h2K : (2 : K) ≠ 0 := by
    intro h2
    have := congrArg τ h2
    rw [map_ofNat, map_zero] at this
    exact two_ne_zero this
  have h1 := RingEquiv.congr_fun h (ι K (.ofMul (Units.mk0 2 h2K)))
  rw [mapEquiv_ι, trans_negDeg_mapEquiv_ι, ι_inj, Additive.ofMul.injective.eq_iff] at h1
  have h2 := congrArg Units.val h1
  simp only [Units.coe_map, Units.val_mk0, MonoidHom.coe_ofClass, map_ofNat,
    Units.val_inv_eq_inv_val] at h2
  have h4 : (4 : L) = 1 := by
    calc (4 : L) = 2 * 2 := by norm_num
      _ = 2⁻¹ * 2 := by rw [← h2]
      _ = 1 := inv_mul_cancel₀ two_ne_zero
  norm_num at h4

/-- In characteristic `0`, a ring isomorphism `K^M_*(K) ≃+* K^M_*(L)` is of the form `τ_*` or
`(-1)^deg ∘ τ_*` for at most one field isomorphism `τ`. -/
theorem eq_of_eq_mapEquiv_or [CharZero L] {φ : MilnorK K ≃+* MilnorK L} {τ τ' : K ≃+* L}
    (h : φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L))
    (h' : φ = mapEquiv τ' ∨ φ = (mapEquiv τ').trans (negDeg L)) : τ = τ' := by
  rcases h with rfl | rfl <;> rcases h' with h' | h'
  · exact mapEquiv_injective h'
  · exact absurd h' (mapEquiv_ne_trans_negDeg τ τ')
  · exact absurd h'.symm (mapEquiv_ne_trans_negDeg τ' τ)
  · exact trans_negDeg_mapEquiv_injective h'

/-- The ring isomorphisms of the form `τ_*` or `(-1)^deg ∘ τ_*` are graded. -/
theorem isGraded_of_eq_mapEquiv_or {φ : MilnorK K ≃+* MilnorK L} {τ : K ≃+* L}
    (h : φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L)) :
    IsGraded (φ : MilnorK K →+* MilnorK L) := by
  rcases h with rfl | rfl
  · exact isGraded_mapEquiv τ
  · exact isGraded_negDeg_mapEquiv τ

end Uniqueness

/-! ### The abstract main theorem -/

section Abstract

variable {K L : Type*} [Field K] [Field L] {k : Subfield K} {l : Subfield L} {X Y : Type*}

/-- **The integral Kronecker theorem for curves, Milnor form, with hypothesis (T1)** (Kronecker
programme, integral theorem, Proposition 3.5 with Lemma 2.2 and Proposition 4.2; items E2 and
E16 of §9; issue #35). Let `(K, k)` and `(L, l)` carry curve data, in characteristic `0`, with
(C5) on `K`. Let `φ : K^M_*(K) ≃+* K^M_*(L)` be an isomorphism of graded rings whose degree-one
part `ψ : Kˣ ≃* Lˣ` maps the constants onto the constants: `c ∈ k ↔ ψ c ∈ l` (T1). Then
`φ = τ_*` or `φ = (-1)^deg ∘ τ_*` for a field isomorphism `τ : K ≃+* L`. -/
theorem exists_eq_mapEquiv_of_map_mem_iff [CharZero K] [CharZero L]
    (DK : CurveData K k X) (DL : CurveData L l Y) (hC5 : DK.C5)
    (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded (φ : MilnorK K →+* MilnorK L))
    (hT1 : ∀ c : Kˣ, (c : K) ∈ k ↔ (degOneEquiv φ hφ c : L) ∈ l) :
    ∃ τ : K ≃+* L, φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L) := by
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_of_map_mem_iff DK DL hC5 (degOneEquiv φ hφ)
    (isTameCompatible_degOneEquiv φ hφ DL) (isTameCompatible_degOneEquiv_symm φ hφ DK) hT1
  exact ⟨τ, hτ.imp (eq_mapEquiv_of_degOneEquiv hφ) (eq_negDeg_mapEquiv_of_degOneEquiv hφ)⟩

/-- **The integral Kronecker theorem for curves over constants algebraic over `ℚ`, Milnor form**
(Kronecker programme, integral theorem, Theorem 2; items E2 and E16 of §9; issue #35). Let
`(K, k)` and `(L, l)` carry curve data, in characteristic `0`, with (C5) on `K` and every element
of `k` algebraic over `ℚ`. Then every isomorphism of graded rings `φ : K^M_*(K) ≃+* K^M_*(L)` is
`τ_*` or `(-1)^deg ∘ τ_*` (multiplication by `(-1)^n` in degree `n`, `MilnorK.negDeg`) for a field
isomorphism `τ : K ≃+* L`. -/
theorem exists_eq_mapEquiv_of_isAlgebraic [CharZero K] [CharZero L]
    (DK : CurveData K k X) (DL : CurveData L l Y) (hkQ : ∀ c ∈ k, IsAlgebraic ℚ c)
    (hC5 : DK.C5) (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded (φ : MilnorK K →+* MilnorK L)) :
    ∃ τ : K ≃+* L, φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L) :=
  exists_ringEquiv_eq_mapEquiv_of_isGraded DK DL
    (fun ψ hψ hψ' ↦ exists_ringEquiv_of_isAlgebraic DK DL hkQ hC5 ψ hψ hψ') φ hφ

/-- **Uniqueness in the integral Kronecker theorem for curves** (Theorem 2): under the
hypotheses of `MilnorK.exists_eq_mapEquiv_of_isAlgebraic`, the field isomorphism `τ` with
`φ = τ_*` or `φ = (-1)^deg ∘ τ_*` is unique (and only one of the two cases occurs,
`MilnorK.mapEquiv_ne_trans_negDeg`). -/
theorem existsUnique_eq_mapEquiv_of_isAlgebraic [CharZero K] [CharZero L]
    (DK : CurveData K k X) (DL : CurveData L l Y) (hkQ : ∀ c ∈ k, IsAlgebraic ℚ c)
    (hC5 : DK.C5) (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded (φ : MilnorK K →+* MilnorK L)) :
    ∃! τ : K ≃+* L, φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L) := by
  obtain ⟨τ, hτ⟩ := exists_eq_mapEquiv_of_isAlgebraic DK DL hkQ hC5 φ hφ
  exact ⟨τ, hτ, fun τ' hτ' ↦ eq_of_eq_mapEquiv_or hτ' hτ⟩

/-- **The graded ring isomorphisms of integral Milnor rings of curves** (Theorem 2): under the
hypotheses of `MilnorK.exists_eq_mapEquiv_of_isAlgebraic`, a ring isomorphism
`φ : K^M_*(K) ≃+* K^M_*(L)` is graded if and only if it is `τ_*` or `(-1)^deg ∘ τ_*` for a field
isomorphism `τ : K ≃+* L`. -/
theorem isGraded_iff_of_isAlgebraic [CharZero K] [CharZero L]
    (DK : CurveData K k X) (DL : CurveData L l Y) (hkQ : ∀ c ∈ k, IsAlgebraic ℚ c)
    (hC5 : DK.C5) (φ : MilnorK K ≃+* MilnorK L) :
    IsGraded (φ : MilnorK K →+* MilnorK L) ↔
      ∃ τ : K ≃+* L, φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L) :=
  ⟨exists_eq_mapEquiv_of_isAlgebraic DK DL hkQ hC5 φ, fun ⟨_, h⟩ ↦ isGraded_of_eq_mapEquiv_or h⟩

end Abstract

/-! ### Rational function fields -/

section RatFunc

-- TODO(move): this lemma belongs to `Kronecker/Integral/RatFunc.lean`.
/-- If `k` is algebraic over `ℚ`, so is every constant of `k(t)`: the encoding of "`k` algebraic
over `ℚ`" (`Algebra.IsAlgebraic ℚ k`, a property of the type `k`) as the hypothesis on the subfield
of constants of `MilnorAlgDep.Kronecker.exists_ringEquiv_of_isAlgebraic`. -/
theorem _root_.MilnorAlgDep.Kronecker.RatFuncCurve.isAlgebraic_of_mem_constants {k : Type*}
    [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] {c : RatFunc k}
    (hc : c ∈ RatFuncCurve.constants k) : IsAlgebraic ℚ c := by
  obtain ⟨a, rfl⟩ := RatFuncCurve.mem_constants.mp hc
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom
    (algebraMap k (RatFunc k)).toRatAlgHom

variable {k l : Type*} [Field k] [Field l] [CharZero k] [CharZero l]

/-- **The integral Kronecker theorem for rational function fields** (Kronecker programme,
integral theorem, Theorem 2 for rational function fields (genus 0 with a rational point); items
E2, E16, E17 of §9; issue #35). Let `k` and `l` be fields of characteristic `0`, with `k`
algebraic over `ℚ`. Then every isomorphism of graded rings `φ : K^M_*(k(t)) ≃+* K^M_*(l(t))` of
integral Milnor rings is `τ_*` or `(-1)^deg ∘ τ_*` (multiplication by `(-1)^n` in degree `n`)
for a field isomorphism `τ : k(t) ≃+* l(t)`. -/
theorem exists_eq_mapEquiv_ratFunc [Algebra.IsAlgebraic ℚ k]
    (φ : MilnorK (RatFunc k) ≃+* MilnorK (RatFunc l))
    (hφ : IsGraded (φ : MilnorK (RatFunc k) →+* MilnorK (RatFunc l))) :
    ∃ τ : RatFunc k ≃+* RatFunc l,
      φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg (RatFunc l)) :=
  exists_eq_mapEquiv_of_isAlgebraic (ratFuncCurveData k) (ratFuncCurveData l)
    (fun _ ↦ RatFuncCurve.isAlgebraic_of_mem_constants) (ratFuncCurveData_c5 k) φ hφ

/-- **Uniqueness in the integral Kronecker theorem for rational function fields**: the field
isomorphism `τ` of `MilnorK.exists_eq_mapEquiv_ratFunc` is determined by `φ` (and only one of the
two cases occurs, `MilnorK.mapEquiv_ne_trans_negDeg`). -/
theorem existsUnique_eq_mapEquiv_ratFunc [Algebra.IsAlgebraic ℚ k]
    (φ : MilnorK (RatFunc k) ≃+* MilnorK (RatFunc l))
    (hφ : IsGraded (φ : MilnorK (RatFunc k) →+* MilnorK (RatFunc l))) :
    ∃! τ : RatFunc k ≃+* RatFunc l,
      φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg (RatFunc l)) := by
  obtain ⟨τ, hτ⟩ := exists_eq_mapEquiv_ratFunc φ hφ
  exact ⟨τ, hτ, fun τ' hτ' ↦ eq_of_eq_mapEquiv_or hτ' hτ⟩

/-- **Rational function fields are determined by their integral Milnor rings** (Kronecker
programme, integral theorem; issue #35): for fields `k`, `l` of characteristic `0` with `k`
algebraic over `ℚ`, the integral Milnor rings `K^M_*(k(t))` and `K^M_*(l(t))` are isomorphic as
graded rings if and only if `k(t)` and `l(t)` are isomorphic fields. -/
theorem nonempty_ringEquiv_ratFunc_iff [Algebra.IsAlgebraic ℚ k] :
    (∃ φ : MilnorK (RatFunc k) ≃+* MilnorK (RatFunc l),
        IsGraded (φ : MilnorK (RatFunc k) →+* MilnorK (RatFunc l))) ↔
      Nonempty (RatFunc k ≃+* RatFunc l) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨τ⟩ ↦ ⟨mapEquiv τ, isGraded_mapEquiv τ⟩⟩
  obtain ⟨τ, -⟩ := exists_eq_mapEquiv_ratFunc φ hφ
  exact ⟨τ⟩

/-- **The graded automorphisms of `K^M_*(ℚ(t))`** (Kronecker programme, integral theorem;
issue #35): a ring automorphism `φ` of the integral Milnor ring of `ℚ(t)` is graded if and only if
it is `τ_*` or `(-1)^deg ∘ τ_*` for a field automorphism `τ` of `ℚ(t)` (and then `τ` is unique,
`MilnorK.existsUnique_eq_mapEquiv_ratFunc`). -/
theorem isGraded_iff_ratFunc_rat (φ : MilnorK (RatFunc ℚ) ≃+* MilnorK (RatFunc ℚ)) :
    IsGraded (φ : MilnorK (RatFunc ℚ) →+* MilnorK (RatFunc ℚ)) ↔
      ∃ τ : RatFunc ℚ ≃+* RatFunc ℚ,
        φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg (RatFunc ℚ)) :=
  ⟨exists_eq_mapEquiv_ratFunc φ, fun ⟨_, h⟩ ↦ isGraded_of_eq_mapEquiv_or h⟩

end RatFunc

end MilnorK

end MilnorAlgDep
