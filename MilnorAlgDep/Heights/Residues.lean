module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import MilnorAlgDep.Heights.PrimePlaces
public import MilnorAlgDep.Milnor.Integral.NoTwist

/-!
# Local residues

Chinese remainder arguments and faithful reduction of roots of unity (Lemmas 10 and 12 of
`notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- At a prime of residue characteristic prime to the order of the root group, the only root
that is a principal unit is one. Part of Lemma 12 of `notes/heights.md` (package W5). -/
theorem faithful_roots (v : FinitePlace K) {p : ℕ} (hp : p.Prime) (hv : Over v p)
    (hm : ¬ p ∣ NumberField.Units.torsionOrder K) (x : Kˣ)
    (hx : x ∈ Mu K) (hU : x ∈ MilnorK.principalUnits (valAt v)) : x = 1 := by sorry

/-- At two distinct finite places a local unit at the second can be multiplied by a principal
unit at the first to become a principal unit at the second. Part of Lemma 12 of
`notes/heights.md` (package W5). -/
theorem two_prime_CRT (x : Kˣ) {v w : FinitePlace K} (hvw : v ≠ w)
    (hw : ordAt w x = 0) : ∃ a : Kˣ,
      a ∈ MilnorK.principalUnits (valAt v) ∧ a * x ∈ MilnorK.principalUnits (valAt w) := by sorry

/-- A unit at a split prime has the residue of a positive integer coprime to a prescribed
modulus away from that prime. Part of Lemma 10 of `notes/heights.md` (package W5). -/
theorem split_residue_CRT (v : FinitePlace K) {p D : ℕ} (hs : Split K p)
    (hv : Over v p) (hD : D ≠ 0) (hp : ¬ p ∣ D) (x : Kˣ) (hx : ordAt v x = 0) :
    ∃ (n : ℕ) (hn : n ≠ 0), n.Coprime D ∧
      x / natUnit K n hn ∈ MilnorK.principalUnits (valAt v) := by sorry

end MilnorAlgDep.Heights
