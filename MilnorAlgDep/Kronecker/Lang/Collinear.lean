module

public import MilnorAlgDep.Kronecker.Lang.Conjugation
public import MilnorAlgDep.Kronecker.Lang.FiniteIntersection
public import MilnorAlgDep.Kronecker.Lang.Stabilizer

/-!
# Lang's theorem: the exponents of `P` are collinear

Work package K6, see `MilnorAlgDep/Kronecker/Lang/README.md` (steps 2–5 of the outline,
reorganized).

Let `P ∈ Ω[X, Y]` be irreducible with infinitely many torsion zeros and let `P ∣ Q` for some
non-zero `Q ∈ ℚ[X, Y]`. Suppose three exponents of `P` are not collinear, with
`D = |det3| ≠ 0`; then the stabilizer of `P` is killed by `D` (`pow_det3_eq_one`). Two cases:

* *Bounded case*: for some `s` infinitely many torsion zeros `t` of `P` have order not divisible
  by `2 ^ (s + 1)`. For each `j` these `t` are zeros of
  `R_j = ∏_{h ∈ μ_{2^s}²} expand (2 ^ j) (scale h Q)` (`exists_translate_two_pow`), so
  `P ∣ R_j` (`dvd_of_infinite`). `R_j` is invariant under `μ_{2^j}²` and has degree at most
  `4^s 2^j deg Q`, so `4^j deg P ≤ D² 4^s 2^j deg Q` (`sq_mul_totalDegree_le`): impossible for
  large `j`.
* *Unbounded case*: for every `r` infinitely many torsion zeros have order divisible by
  `2 ^ (r + 2)`; each gives `h` of exact order `2 ^ (r + 1)` with `Q(h t) = 0`
  (`exists_translate_order_two_pow`), and one `h` serves infinitely many `t`, so
  `P ∣ scale h Q` and `scale h⁻¹ P ∣ Q`. This contradicts `not_forall_translate_dvd`.
-/

@[expose] public section

namespace MilnorAlgDep.Lang

open MvPolynomial

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

/-- The exponents of an irreducible `P` with infinitely many torsion zeros which divides a
non-zero polynomial with rational coefficients lie on a line. -/
theorem supportCollinear_of_infinite {P : MvPolynomial (Fin 2) Ω} (hP : Irreducible P)
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q ≠ 0) (hPQ : P ∣ Q.map (algebraMap ℚ Ω))
    (hT : (torsionZeros P).Infinite) : SupportCollinear P := by
  sorry

end MilnorAlgDep.Lang
