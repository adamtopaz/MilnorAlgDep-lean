module

public import MilnorAlgDep.Kronecker.Lang.Collinear
public import MilnorAlgDep.Kronecker.Lang.Coset
public import MilnorAlgDep.Kronecker.Lang.Descent

/-!
# Lang's theorem on torsion points of curves in `𝔾_m²`

An ingredient of the approach to the reconstruction theorem with rational coefficients (Blueprint
Remark 9.29 (1)); it is not used by Blueprint Section 9. See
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
  -- The torus point with coordinates `x, y ≠ 0`.
  let pt : ∀ x y : Ω, x ≠ 0 → y ≠ 0 → Fin 2 → Ωˣ := fun x y hx hy ↦
    ![Units.mk0 x hx, Units.mk0 y hy]
  have hpt : ∀ x y (hx : x ≠ 0) (hy : y ≠ 0), (fun i ↦ (pt x y hx hy i : Ω)) = ![x, y] := by
    intro x y hx hy
    funext i
    fin_cases i <;> rfl
  have hT : (torsionZeros P).Infinite := by
    intro hfin
    apply hinf
    refine (hfin.image fun t ↦ ((t 0 : Ω), (t 1 : Ω))).subset ?_
    rintro ⟨x, y⟩ ⟨⟨n, hn, hxn⟩, ⟨m, hm, hym⟩, hP0⟩
    have hx : x ≠ 0 := by
      rintro rfl
      simp [zero_pow hn.ne'] at hxn
    have hy : y ≠ 0 := by
      rintro rfl
      simp [zero_pow hm.ne'] at hym
    refine ⟨pt x y hx hy, ⟨?_, ?_⟩, rfl⟩
    · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n * m, Nat.mul_pos hn hm, ?_⟩
      funext i
      apply Units.ext
      fin_cases i
      · change x ^ (n * m) = 1
        rw [pow_mul, hxn, one_pow]
      · change y ^ (n * m) = 1
        rw [mul_comm, pow_mul, hym, one_pow]
    · rw [ev, hpt]
      exact hP0
  obtain ⟨a, b, hab, ε, hε, hall⟩ := exists_eq_of_infinite_torsionZeros hP hT
  obtain ⟨n, hn, hεn⟩ := hε.exists_pow_eq_one
  refine ⟨a, b, hab, ε, ⟨n, hn, by rw [← Units.val_pow_eq_pow_val, hεn, Units.val_one]⟩, ?_⟩
  intro x y hx hy hP0
  exact hall (pt x y hx hy) (by rw [ev, hpt]; exact hP0)

end MilnorAlgDep.Lang
