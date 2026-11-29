module

public import MilnorAlgDep.AlternatingPairs.KeyClaimAlgebraic
public import MilnorAlgDep.AlternatingPairs.ValDerExamples
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The Key Claim fails for coefficient fields with two independent transcendentals

This file belongs to the valuation-or-derivation theorem (generalizing Theorem 3.1 of
A. Topaz, *Algebraic dependence and Milnor K-theory*, arXiv:2211.14665, and Step B of Blueprint
Theorem A), **not** to the blueprint. It formalizes the counterexample of
`notes/valuation-derivation.md` §10: if `K` has characteristic `0` and contains two elements `s, t`
algebraically independent over `ℚ`, then `KeyClaim K K` is false. The universal derivation
`d : K → Ω[K⁄ℚ]` composed with a `K`-linear map `g : Ω[K⁄ℚ] → K²` with `g (d s) = (1, 0)`,
`g (d t) = (0, 1)` is a derivation of the trivial valuation (`ValDer.ofDerivation`) of residual
rank `≥ 2`, which contradicts the Key Claim by `keyClaim_iff_forall_not_residualRankTwo`. So the
alternating pair theorem in map form with coefficients `K` fails for `K = ℚ(X₀, X₁)`, and the
second alternative of the valuation-or-derivation theorem really occurs.

## Main results

* `not_keyClaim_of_algebraicIndependent`
* `not_keyClaim_fractionRing_mvPolynomial`: `¬ KeyClaim K K` for `K = ℚ(X₀, X₁)`.
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

open KaehlerDifferential

lemma mem_unitGroup_top {K : Type*} [Field K] (u : Kˣ) :
    u ∈ (⊤ : ValuationSubring K).unitGroup :=
  mem_unitGroup_of_mem_of_notMem_nonunits (ValuationSubring.mem_top _)
    (by rw [mem_nonunits_top_iff]; exact u.ne_zero)

/-- **The Key Claim fails for coefficients with two independent transcendentals**
(`notes/valuation-derivation.md` §10): if `K` has characteristic `0` and contains two elements
algebraically independent over `ℚ`, then `KeyClaim K K` is false. -/
theorem not_keyClaim_of_algebraicIndependent {K : Type*} [Field K] [Algebra ℚ K] {s t : K}
    (hst : AlgebraicIndependent ℚ ![s, t]) : ¬ KeyClaim K K := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  rw [keyClaim_iff_forall_not_residualRankTwo two_ne_zero]
  intro h
  have hs : s ≠ 0 := by simpa using hst.ne_zero 0
  have ht : t ≠ 0 := by simpa using hst.ne_zero 1
  have hli : LinearIndependent K ![D ℚ K s, D ℚ K t] := by
    convert linearIndependent_kaehler_D_of_algebraicIndependent hst using 1
    ext i
    fin_cases i <;> rfl
  -- a `K`-linear map `g : Ω[K⁄ℚ] → K²` with `g (d s) = (1, 0)`, `g (d t) = (0, 1)`
  set f : K × K →ₗ[K] Ω[K⁄ℚ] :=
    (LinearMap.toSpanSingleton K _ (D ℚ K s)).coprod (LinearMap.toSpanSingleton K _ (D ℚ K t))
    with hf
  have hf_apply (a b : K) : f (a, b) = a • D ℚ K s + b • D ℚ K t := by simp [hf]
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ hab
    rw [hf_apply] at hab
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 hli a b hab
    rw [ha, hb, Prod.mk_zero_zero]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
  have hgs : g (D ℚ K s) = (1, 0) := by simpa [hf_apply] using congrArg (· (1, 0)) hg
  have hgt : g (D ℚ K t) = (0, 1) := by simpa [hf_apply] using congrArg (· (0, 1)) hg
  -- the derivation `g ∘ d` along the identity
  set δ : K →+ K × K := ((g.restrictScalars ℚ).comp (D ℚ K).toLinearMap).toAddMonoidHom with hδ
  have hδ_apply (x : K) : δ x = g (D ℚ K x) := rfl
  have hleib (x y : K) : δ (x * y) = RingHom.id K x • δ y + RingHom.id K y • δ x := by
    rw [hδ_apply, hδ_apply, hδ_apply, Derivation.leibniz, map_add, map_smul, map_smul]
    rfl
  set Dv := ValDer.ofDerivation (RingHom.id K) δ hleib
  apply h Dv
  refine ⟨Units.mk0 s hs, mem_unitGroup_top _, Units.mk0 t ht, mem_unitGroup_top _, ?_⟩
  rw [ValDer.ofDerivation_dlog, ValDer.ofDerivation_dlog, Units.val_mk0, Units.val_mk0,
    RingHom.id_apply, RingHom.id_apply, hδ_apply, hδ_apply, hgs, hgt,
    linearIndependent_pair_prod_iff]
  simpa using mul_ne_zero (inv_ne_zero hs) (inv_ne_zero ht)

/-- **The Key Claim fails for `ℚ(X₀, X₁)`** (`notes/valuation-derivation.md` §10; the example in
the docstring of `KeyClaim`): `KeyClaim K K` is false for
`K = FractionRing (MvPolynomial (Fin 2) ℚ)`. -/
theorem not_keyClaim_fractionRing_mvPolynomial :
    ¬ KeyClaim (FractionRing (MvPolynomial (Fin 2) ℚ)) (FractionRing (MvPolynomial (Fin 2) ℚ)) := by
  set F := FractionRing (MvPolynomial (Fin 2) ℚ)
  let f : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] F :=
    { algebraMap (MvPolynomial (Fin 2) ℚ) F with
      commutes' := fun r ↦ RingHom.congr_fun (RingHom.ext_rat
        ((algebraMap (MvPolynomial (Fin 2) ℚ) F).comp (algebraMap ℚ _)) (algebraMap ℚ F)) r }
  have hX := (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map' (f := f)
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) F)
  refine not_keyClaim_of_algebraicIndependent (s := f (MvPolynomial.X 0))
    (t := f (MvPolynomial.X 1)) ?_
  convert hX using 1
  ext i
  fin_cases i <;> rfl

end MilnorAlgDep.AlternatingPairs
