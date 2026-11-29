module

public import MilnorAlgDep.Heights.PrimePlaces

/-!
# Completely split primes

The common Galois field and the supply of split primes (Lemma 7 of `notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField

/-- Infinitely many rational primes divide nonzero values of a nonconstant integer polynomial.
Part of Lemma 7 of `notes/heights.md` (package W4). -/
theorem prime_values (P : Polynomial ℤ) (hd : 0 < P.natDegree) :
    {p : ℕ | p.Prime ∧ ∃ n : ℤ, P.eval n ≠ 0 ∧ (p : ℤ) ∣ P.eval n}.Infinite := by sorry

/-- A finite Galois extension of the rationals has infinitely many completely split primes. Part
of Lemma 7 of `notes/heights.md` (package W4). -/
theorem infinite_split (N : Type*) [Field N] [NumberField N] [IsGalois ℚ N] :
    {p : ℕ | Split N p}.Infinite := by sorry

/-- Two number fields embed into a common finite Galois extension of the rationals, with a
carrier in `Type`. Part of Lemma 7 of `notes/heights.md` (package W4). -/
theorem common_normal (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N), IsGalois ℚ N ∧
      Nonempty (K →ₐ[ℚ] N) ∧ Nonempty (L →ₐ[ℚ] N) := by sorry

end MilnorAlgDep.Heights
