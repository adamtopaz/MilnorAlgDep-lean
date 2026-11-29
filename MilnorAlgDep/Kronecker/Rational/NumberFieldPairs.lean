module

public import Mathlib.NumberTheory.NumberField.Basic
public import MilnorAlgDep.Kronecker.Rational.CurveInterfaces
public import TauCeti.FieldTheory.FunctionField.Basic

/-!
# The honest-character alternative over number fields

Optional interfaces for the number-field proof of Lemma 5 of `notes/rational-curves.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalCurve

open MvPolynomial TauCeti

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- Number-field alternative to Lemma 5 of `notes/rational-curves.md`
(optional work, outside WP1–WP5). The two residues generate fields of uniformly bounded
degree over the constants. The fibre hypotheses ensure both functions are units by
`Horizontal.residue`. -/
theorem finiteFiberDegree [NumberField k] [NumberField l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    {ψ : VQ K ≃ₗ[ℚ] VQ L} (C : Horizontal (k := k) (l := l) ψ)
    {f : K} (hf : f ∉ (algebraMap k K).fieldRange) {g h : Lˣ} {N : ℕ} (hN : 0 < N)
    (hg : ratCls (g : L) = N • ψ (ratCls f))
    (hh : ratCls (h : L) = N • ψ (ratCls (1 - f))) :
    ∃ d : ℕ, ∀ (P : Place l L) (e : k), e ≠ 0 → e ≠ 1 →
      (C.π P).valuation (f - algebraMap k K e) < 1 →
      Module.finrank l (IntermediateField.adjoin l
        ({value P (g : L), value P (h : L)} : Set P.ResidueField)) ≤ d := by
  sorry

/-- Number-field alternative to Lemma 5 of `notes/rational-curves.md`
(optional work, outside WP1–WP5). A positive multiple of the constant action lifts to a
character with finite kernel, bounded-exponent cokernel and an exact polynomial relation. -/
theorem honestCharacter [NumberField k] [NumberField l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    {ψ : VQ K ≃ₗ[ℚ] VQ L} (C : Horizontal (k := k) (l := l) ψ)
    (C' : Horizontal (k := l) (l := k) ψ.symm) :
    ∃ (n : ℕ) (β : kˣ →* lˣ) (F : MvPolynomial (Fin 2) l),
      0 < n ∧ (∀ x : kˣ, ratCls (β x : l) = n • C.α (ratCls (x : k))) ∧
      (β.ker : Set kˣ).Finite ∧ F ≠ 0 ∧
      (∀ x y : kˣ, (x : k) + y = 1 → eval ![(β x : l), (β y : l)] F = 0) ∧
      (∃ d : ℕ, 0 < d ∧ ∀ y : lˣ, ∃ x : kˣ, β x = y ^ d) := by
  sorry

end MilnorAlgDep.Kronecker.RationalCurve
