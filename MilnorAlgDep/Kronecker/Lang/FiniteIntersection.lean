module

public import MilnorAlgDep.Kronecker.Lang.Basic
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import TauCeti.RingTheory.Polynomial.Localization

/-!
# Lang's theorem: two plane curves without common component meet in finitely many points

Part of the formal proof of Lang's theorem on torsion points of curves in `𝔾_m²`
(`Lang/Main.lean`); see `MilnorAlgDep/Kronecker/Lang/README.md` (step 3 of the outline).

`finite_common_zeros`: if `A, B ∈ F[X, Y]` are relatively prime, they have finitely many
common zeros in `F²`. We eliminate `Y`: in `F[X][Y]` the images of `A` and `B` stay relatively
prime over the fraction field `Frac(F[X])` (Tau Ceti's `IsRelPrime.map_localization_map`, a form
of Gauss's lemma), where `Frac(F[X])[Y]` is a principal ideal domain, so there is a Bézout
identity; clearing denominators gives `u A + v B = r(X)` with `r ≠ 0`. So the first coordinates
of the common zeros are roots of `r`; symmetrically for the second coordinates.

`dvd_of_infinite`: an irreducible `P` with infinitely many common zeros with `B` in the torus
divides `B`.
-/

@[expose] public section

namespace MilnorAlgDep.Lang

open Polynomial

/-- Relative primality is preserved by multiplicative isomorphisms. -/
theorem isRelPrime_map_mulEquiv {R S : Type*} [CommMonoid R] [CommMonoid S] (e : R ≃* S)
    {a b : R} (h : IsRelPrime a b) : IsRelPrime (e a) (e b) := by
  intro d hda hdb
  have hd := h (d := e.symm d) (by simpa using map_dvd e.symm hda)
    (by simpa using map_dvd e.symm hdb)
  simpa using hd.map e

variable {F : Type*} [Field F]

/-- Elimination of `Y`: two relatively prime polynomials `a, b ∈ F[X][Y]` have a non-zero
combination `u a + v b` in `F[X]`. -/
theorem exists_mul_add_mul_eq_C {a b : F[X][X]} (h : IsRelPrime a b) :
    ∃ r : F[X], r ≠ 0 ∧ ∃ u v : F[X][X], u * a + v * b = C r := by
  let K := FractionRing F[X]
  let M := nonZeroDivisors F[X]
  have h' : IsRelPrime (a.map (algebraMap F[X] K)) (b.map (algebraMap F[X] K)) :=
    h.map_localization_map M
  obtain ⟨u, v, huv⟩ := h'.isCoprime
  obtain ⟨d₁, hd₁, hu⟩ := IsLocalization.integerNormalization_spec M u
  obtain ⟨d₂, hd₂, hv⟩ := IsLocalization.integerNormalization_spec M v
  refine ⟨d₁ * d₂, mul_ne_zero (nonZeroDivisors.ne_zero hd₁) (nonZeroDivisors.ne_zero hd₂),
    C d₂ * IsLocalization.integerNormalization M u,
    C d₁ * IsLocalization.integerNormalization M v, ?_⟩
  apply Polynomial.map_injective (algebraMap F[X] K) (IsFractionRing.injective F[X] K)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu, hv, map_mul]
  rw [← algebraMap_smul K d₁ u, ← algebraMap_smul K d₂ v, smul_eq_C_mul, smul_eq_C_mul]
  linear_combination (C (algebraMap F[X] K d₁) * C (algebraMap F[X] K d₂)) * huv

theorem eval_equivMvPolynomial (x : Fin 2 → F) (a : F[X][X]) :
    MvPolynomial.eval x (Bivariate.equivMvPolynomial F a) = a.evalEval (x 0) (x 1) := by
  have key : (MvPolynomial.eval x).comp (Bivariate.equivMvPolynomial F).toRingHom =
      evalEvalRingHom (x 0) (x 1) := by
    apply Polynomial.ringHom_ext
    · intro c
      induction c using Polynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp_all
      | monomial n r _ => simp
    · simp
  exact congrArg (fun φ : F[X][X] →+* F ↦ φ a) key

/-- The first coordinates of the common zeros of two relatively prime bivariate polynomials
are roots of a fixed non-zero polynomial. -/
theorem exists_eval_fst_eq_zero {A B : MvPolynomial (Fin 2) F} (h : IsRelPrime A B) :
    ∃ r : F[X], r ≠ 0 ∧ ∀ x : Fin 2 → F, MvPolynomial.eval x A = 0 →
      MvPolynomial.eval x B = 0 → r.eval (x 0) = 0 := by
  let e := Bivariate.equivMvPolynomial F
  have h' : IsRelPrime (e.symm A) (e.symm B) := isRelPrime_map_mulEquiv e.symm.toMulEquiv h
  obtain ⟨r, hr, u, v, huv⟩ := exists_mul_add_mul_eq_C h'
  refine ⟨r, hr, fun x hA hB ↦ ?_⟩
  have hA' : (e.symm A).evalEval (x 0) (x 1) = 0 := by
    rw [← eval_equivMvPolynomial, AlgEquiv.apply_symm_apply, hA]
  have hB' : (e.symm B).evalEval (x 0) (x 1) = 0 := by
    rw [← eval_equivMvPolynomial, AlgEquiv.apply_symm_apply, hB]
  have := congrArg (evalEval (x 0) (x 1)) huv
  simpa [evalEval_add, evalEval_mul, hA', hB', evalEval_C] using this.symm

/-- Two relatively prime bivariate polynomials have finitely many common zeros. -/
theorem finite_common_zeros {A B : MvPolynomial (Fin 2) F} (h : IsRelPrime A B) :
    {x : Fin 2 → F | MvPolynomial.eval x A = 0 ∧ MvPolynomial.eval x B = 0}.Finite := by
  obtain ⟨r, hr, hr'⟩ := exists_eval_fst_eq_zero h
  let σ := MvPolynomial.renameEquiv F (Equiv.swap (0 : Fin 2) 1)
  obtain ⟨s, hs, hs'⟩ := exists_eval_fst_eq_zero (isRelPrime_map_mulEquiv σ.toMulEquiv h)
  let T : Fin 2 → Set F := ![{z | r.IsRoot z}, {z | s.IsRoot z}]
  have hT : (Set.pi Set.univ T).Finite := by
    refine Set.Finite.pi fun i ↦ ?_
    fin_cases i
    · exact finite_setOfPred_isRoot hr
    · exact finite_setOfPred_isRoot hs
  refine hT.subset fun x ⟨hA, hB⟩ i _ ↦ ?_
  have hswap : ∀ C : MvPolynomial (Fin 2) F,
      MvPolynomial.eval (x ∘ Equiv.swap 0 1) (σ C) = MvPolynomial.eval x C := by
    intro C
    have hxx : (x ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = x := by
      funext i
      simp
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename, hxx]
  fin_cases i
  · exact hr' x hA hB
  · have := hs' (x ∘ Equiv.swap 0 1) ((hswap A).trans hA) ((hswap B).trans hB)
    simpa [T] using this

/-- An irreducible bivariate polynomial with infinitely many common zeros with `B` in the torus
divides `B`. -/
theorem dvd_of_infinite {P B : MvPolynomial (Fin 2) F} (hP : Irreducible P)
    {S : Set (Fin 2 → Fˣ)} (hS : S.Infinite) (hPS : ∀ t ∈ S, ev t P = 0)
    (hBS : ∀ t ∈ S, ev t B = 0) : P ∣ B := by
  rcases hP.dvd_or_isRelPrime (n := B) with h | h
  · exact h
  · refine absurd ?_ hS
    have hinj : Function.Injective (fun (t : Fin 2 → Fˣ) (i : Fin 2) ↦ (t i : F)) :=
      fun t t' htt' ↦ funext fun i ↦ Units.ext (congrFun htt' i)
    exact ((finite_common_zeros h).preimage hinj.injOn).subset fun t ht ↦ ⟨hPS t ht, hBS t ht⟩

end MilnorAlgDep.Lang
