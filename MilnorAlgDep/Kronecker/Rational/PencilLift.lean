module

public import MilnorAlgDep.Kronecker.Rational.Fiber
public import MilnorAlgDep.Kronecker.Rational.PhaseScales
public import MilnorAlgDep.Kronecker.Rational.PowerPair
public import MilnorAlgDep.Kronecker.Rigidity

/-!
# Recovering functions and their translates

Lemmas 8 and 9 of `notes/rational-curves.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalCurve

open TauCeti

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- Lemma 8 of `notes/rational-curves.md` (WP4). The two representatives
are powers of a transcendental function and its complement, up to roots of unity. -/
theorem recover_powers [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    {ψ : VQ K ≃ₗ[ℚ] VQ L} (C : Horizontal (k := k) (l := l) ψ) (σ : k ≃+* l)
    {s : ℚ} (hc : ∀ x : k, C.α (ratCls x) = s • ratCls (σ x))
    {f : K} (hf : f ∉ (algebraMap k K).fieldRange) {g h : Lˣ} {N m : ℕ}
    (hN : 0 < N) (hm : 0 < m) (he : (m : ℚ) = N * s)
    (hg : ratCls (g : L) = N • ψ (ratCls f))
    (hh : ratCls (h : L) = N • ψ (ratCls (1 - f))) :
    ∃ (t : L) (u v : lˣ), Transcendental l t ∧ IsOfFinOrder u ∧ IsOfFinOrder v ∧
      (g : L) = algebraMap l L (u : l) * t ^ m ∧
      (h : L) = algebraMap l L (v : l) * (1 - t)^m := by
  sorry

/-- Lemma 8 of `notes/rational-curves.md` (WP4). A nonconstant function
admits a lift of its rational classes for the positive orientation. -/
theorem exists_pairLift [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    {ψ : VQ K ≃ₗ[ℚ] VQ L} (C : Horizontal (k := k) (l := l) ψ) (σ : k ≃+* l)
    {s : ℚ} (hs : 0 < s) (hc : ∀ x : k, C.α (ratCls x) = s • ratCls (σ x))
    {f : K} (hf : f ∉ (algebraMap k K).fieldRange) : ∃ t : L, PairLift ψ s f t := by
  sorry

/-- Lemma 9 of `notes/rational-curves.md` (WP4). Lifts are equivariant
for translations by constants. The translation by zero gives uniqueness. -/
theorem translate_pairLift [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    {ψ : VQ K ≃ₗ[ℚ] VQ L} (C : Horizontal (k := k) (l := l) ψ) (σ : k ≃+* l)
    {s : ℚ} (hs : 0 < s) (hc : ∀ x : k, C.α (ratCls x) = s • ratCls (σ x))
    {f : K} (hf : f ∉ (algebraMap k K).fieldRange) {t t' : L} (c : k)
    (ht : PairLift ψ s f t) (ht' : PairLift ψ s (f + algebraMap k K c) t') :
    t' = t + algebraMap l L (σ c) := by
  sorry

end MilnorAlgDep.Kronecker.RationalCurve
