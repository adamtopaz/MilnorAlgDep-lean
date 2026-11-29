module

public import MilnorAlgDep.Heights.Conjugacy
public import MilnorAlgDep.Heights.Interpolation
public import MilnorAlgDep.Heights.PowerMap
public import MilnorAlgDep.Heights.RationalInputs
public import MilnorAlgDep.Heights.TameUnits

/-!
# Full-root reconstruction

Reconstruction modulo all roots of unity in a common Galois field (Lemmas 7–11 of
`notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField
open MilnorKRel

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable {N : Type*} [Field N] [NumberField N]

/-- Given infinitely many split primes in a common Galois field, a height-preserving graded
isomorphism modulo all roots comes from a signed field isomorphism. Part of Lemma 11 of
`notes/heights.md` (package W7). -/
theorem full_roots_in_normal [IsGalois ℚ N] (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N)
    (hS : {p : ℕ | Split N p}.Infinite) (φ : MilnorKRel (Mu K) ≃+* MilnorKRel (Mu L))
    (hφ : IsGraded φ.toRingHom) (hh : HeightPreserving φ hφ le_rfl le_rfl) :
    ∃ g : (K ≃+* L) × ℤˣ, Induces g φ := by sorry

end MilnorAlgDep.Heights
