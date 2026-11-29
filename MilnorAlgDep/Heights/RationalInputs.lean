module

public import MilnorAlgDep.Heights.Places
public import MilnorAlgDep.Heights.PrimePlaces

/-!
# Degrees, norms and rational primes

Degree and norm matching and the action on rational primes (Lemmas 7–8 of `notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable {N : Type*} [Field N] [NumberField N]

/-- A match with height ratio one identifies the field degrees, finite place norms and residue
characteristics when a common split prime exists. Part of Lemma 7 of `notes/heights.md` (package
W7). -/
theorem degree_norms (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N) (hs : ∃ p, Split N p)
    {u : G K ≃* G L} {a : PlaceAction K L} (ha : Matches u 1 a) :
    Module.finrank ℚ K = Module.finrank ℚ L ∧
    ∀ v : FinitePlace K, normAt (a.fin v) = normAt v ∧
      ∀ p : ℕ, p.Prime → (Over (a.fin v) p ↔ Over v p) := by sorry

/-- A positive match identifies infinite-place multiplicities and fixes the classes of rational
primes unramified in both fields. Part of Lemma 8 of `notes/heights.md` (package W7). -/
theorem rational_primes {u : G K ≃* G L} {a : PlaceAction K L}
    (ha : Matches u 1 a) (hs : a.sign = 1) (hd : Module.finrank ℚ K = Module.finrank ℚ L)
    (hp : ∀ v p, p.Prime → (Over (a.fin v) p ↔ Over v p)) :
    (∀ w, (a.arch w).mult = w.mult) ∧ ∀ (q : ℕ) (hq : q.Prime),
      Good K q → Good L q → u (natUnit K q hq.ne_zero : G K) =
        (natUnit L q hq.ne_zero : G L) := by sorry

end MilnorAlgDep.Heights
