module

public import MilnorAlgDep.Heights.PrimePlaces

/-!
# Rational primes below finite places

Lying-over facts used in the degree comparison and the common-field congruence argument
(Lemmas 7 and 10 of `notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.RationalInputsPlaces

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-- The absolute norm of the contracted prime ideal gives its rational prime. -/
theorem over_iff (v : FinitePlace K) (p : ℕ) :
    Over v p ↔ (v.maximalIdeal.asIdeal.under ℤ).absNorm = p := by
  rw [Over, Ideal.liesOver_iff]
  constructor
  · intro h
    simpa [Ideal.absNorm_span_natCast] using (congrArg Ideal.absNorm h).symm
  · intro h
    rw [← h, Int.ideal_span_absNorm_eq_self]

/-- Each rational prime has a finite place above it. -/
theorem exists_over {p : ℕ} (hp : p.Prime) : ∃ v : FinitePlace K, Over v p := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : P.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨⟨Q, hQ, hQP⟩⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 K)))
  have hne : Q ≠ ⊥ := by
    intro h
    have e := (Ideal.liesOver_iff _ _).mp hQP
    rw [h, Ideal.under_bot] at e
    exact hp.ne_zero (by simpa [P] using e)
  let V : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ, hne⟩
  exact ⟨FinitePlace.mk V, by simpa [Over, V, P, FinitePlace.maximalIdeal_mk] using hQP⟩

end MilnorAlgDep.Heights.RationalInputsPlaces
