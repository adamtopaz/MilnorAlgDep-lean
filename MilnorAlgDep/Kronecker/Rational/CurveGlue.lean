module

public import MilnorAlgDep.Kronecker.Rational.PhaseDefs
public import MilnorAlgDep.Kronecker.Kaplansky

/-!
# Gluing the lifts into a field isomorphism

Lemma 10 of `notes/rational-curves.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- Lemma 10 of `notes/rational-curves.md` (WP5). A lift respecting constant
translation and the rational class identities is a field isomorphism. -/
theorem glue [CharZero k] [CharZero l]
    (el : IsIntegrallyClosedIn l L) (σ : k ≃+* l) (s : ℚ) (hs : s ≠ 0)
    (ψ : VQ K ≃ₗ[ℚ] VQ L) (T : K → L)
    (hc : ∀ c, T (algebraMap k K c) = algebraMap l L (σ c))
    (ht : ∀ x c, T (x + algebraMap k K c) = T x + algebraMap l L (σ c))
    (hn : ∀ x, x ≠ 0 → T x ≠ 0)
    (hr : ∀ x, ψ (ratCls x) = s • ratCls (T x))
    (htr : ∀ x, x ∉ (algebraMap k K).fieldRange → Transcendental l (T x)) :
    ∃ τ : K ≃+* L, ∀ x, τ x = T x := by
  sorry

end MilnorAlgDep.Kronecker.RationalCurve
