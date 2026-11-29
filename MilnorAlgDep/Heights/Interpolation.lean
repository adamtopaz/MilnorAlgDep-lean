module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Interpolation in a subfield

Descent from powers of integer translates via interpolation (Lemma 11 of `notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField

variable {N : Type*} [Field N] [NumberField N]

/-- An element belongs to a subfield when the prescribed powers of its consecutive integer
translates belong to the subfield. Part of Lemma 11 of `notes/heights.md` (package W7). -/
theorem translates_descend (S : Subfield N) {z : N} {m : ℕ} (hm : 0 < m)
    (h : ∀ j : Fin (m + 1), (z + (j.val : N)) ^ m ∈ S) : z ∈ S := by sorry

end MilnorAlgDep.Heights
