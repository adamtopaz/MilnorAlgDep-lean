module

public import MilnorAlgDep.Kronecker.Lang.Collinear
public import MilnorAlgDep.Kronecker.Lang.Coset
public import MilnorAlgDep.Kronecker.Lang.Descent

/-!
# Lang's theorem on torsion points of curves in `𝔾_m²`

Work package K6 of issue #35 (Kronecker dimension), see
`MilnorAlgDep/Kronecker/Lang/README.md`.

**Theorem (Lang; Ihara–Serre–Tate).** Let `Ω` be an algebraically closed field of
characteristic `0` and `P ∈ Ω[X, Y]` irreducible with infinitely many zeros whose coordinates
are roots of unity. Then there are integers `(a, b) ≠ (0, 0)` and a root of unity `ε` such that
`x^a y^b = ε` for all zeros `(x, y) ∈ (Ω^×)²` of `P`.

The proof combines the descent to rational coefficients (`exists_rat_multiple`), the
collinearity of the exponents of `P` (`supportCollinear_of_infinite`) and the end of the proof
(`exists_eq_of_supportCollinear`).
-/

@[expose] public section

namespace MilnorAlgDep.Lang

open MvPolynomial

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

/-- Lang's theorem, in terms of torus points `Fin 2 → Ωˣ`. -/
theorem exists_eq_of_infinite_torsionZeros {P : MvPolynomial (Fin 2) Ω} (hP : Irreducible P)
    (hT : (torsionZeros P).Infinite) :
    ∃ a b : ℤ, (a, b) ≠ (0, 0) ∧ ∃ ε : Ωˣ, IsOfFinOrder ε ∧
      ∀ t : Fin 2 → Ωˣ, ev t P = 0 → (t 0 : Ω) ^ a * (t 1 : Ω) ^ b = ε := by
  obtain ⟨Q, hQ, hPQ⟩ := exists_rat_multiple hP hT
  obtain ⟨t₀, ht₀⟩ := hT.nonempty
  exact exists_eq_of_supportCollinear hP (supportCollinear_of_infinite hP hQ hPQ hT) ht₀

/-- **Lang's theorem** (Lang; Ihara–Serre–Tate): an irreducible plane curve over an
algebraically closed field of characteristic `0` with infinitely many points whose coordinates
are roots of unity is a torsion coset of `𝔾_m²`: `x^a y^b = ε` on it, for some
`(a, b) ≠ (0, 0)` and a root of unity `ε`. -/
theorem lang_torsion_points (P : MvPolynomial (Fin 2) Ω) (hP : Irreducible P)
    (hinf : {p : Ω × Ω | (∃ n, 0 < n ∧ p.1 ^ n = 1) ∧ (∃ n, 0 < n ∧ p.2 ^ n = 1) ∧
      MvPolynomial.eval ![p.1, p.2] P = 0}.Infinite) :
    ∃ a b : ℤ, (a, b) ≠ (0, 0) ∧ ∃ ε : Ω, (∃ n, 0 < n ∧ ε ^ n = 1) ∧
      ∀ x y : Ω, x ≠ 0 → y ≠ 0 → MvPolynomial.eval ![x, y] P = 0 → x ^ a * y ^ b = ε := by
  sorry

end MilnorAlgDep.Lang
