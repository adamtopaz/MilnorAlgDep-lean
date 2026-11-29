module

public import MilnorAlgDep.Heights.FullRoots
public import MilnorAlgDep.Heights.Relative
public import MilnorAlgDep.Heights.SplitPrimes
public import MilnorAlgDep.Heights.Uniqueness

/-!
# Number-field reconstruction from height

The number-field reconstruction theorem A2 and its converse (Lemmas 11–13 of `notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField
open MilnorKRel

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable {N : Type*} [Field N] [NumberField N]
variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

/-- A2 holds given infinitely many split primes in a specified common Galois field. Part of
Lemma 12 of `notes/heights.md` (package W8). -/
theorem reconstruction_in_normal [IsGalois ℚ N] (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N)
    (hs : {p : ℕ | Split N p}.Infinite) (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : IsGraded φ.toRingHom) (hH : H ≤ Mu K) (hH' : H' ≤ Mu L)
    (hh : HeightPreserving φ hφ hH hH') : ∃! g : (K ≃+* L) × ℤˣ, Induces g φ := by sorry

/-- A2 recovers a unique signed field isomorphism from a height-preserving graded isomorphism of
integral Milnor rings modulo root subgroups. Part of Lemma 13 of `notes/heights.md` (package
W8). -/
theorem numberField_reconstruction (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : IsGraded φ.toRingHom) (hH : H ≤ Mu K) (hH' : H' ≤ Mu L)
    (hh : HeightPreserving φ hφ hH hH') : ∃! g : (K ≃+* L) × ℤˣ, Induces g φ := by sorry

/-- Every signed field isomorphism of the pairs induces a graded isomorphism preserving the
height. Part of Lemma 13 of `notes/heights.md` (package W8). -/
theorem inducing_preserves {φ : MilnorKRel H ≃+* MilnorKRel H'} {g : (K ≃+* L) × ℤˣ}
    (hg : Induces g φ) (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) :
    ∃ hφ : IsGraded φ.toRingHom, HeightPreserving φ hφ hH hH' := by sorry

end MilnorAlgDep.Heights
