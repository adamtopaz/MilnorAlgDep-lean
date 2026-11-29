module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import MilnorAlgDep.Heights.FunctionField.Defs
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Projective section counts

Stage I, Lemma 5 of `notes/heights-function-fields.md`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- The multiplicative classes of nonzero sections of a divisor.
Stage I, Lemma 5 of `notes/heights-function-fields.md`. -/
def sections (D : Divisor k K) := {x : PG k K | ∀ P, -D P ≤ ordClass P x}

/-- Equality of the projective points of two unit representatives is equality of their
full-constant classes (Stage I, Lemma 5 of `notes/heights-function-fields.md`). -/
theorem projective_mk_eq_iff (x y : Kˣ) :
    Projectivization.mk k (x : K) x.ne_zero = Projectivization.mk k (y : K) y.ne_zero ↔
      (x : PG k K) = (y : PG k K) := by
  rw [Projectivization.mk_eq_mk_iff, QuotientGroup.eq_iff_div_mem, mem_constUnits,
    Units.val_div_eq_div_val]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (eq_div_iff y.ne_zero).mpr (by
      simpa only [Units.smul_def, Algebra.smul_def] using ha)⟩
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, map_zero] at ha
      exact div_ne_zero x.ne_zero y.ne_zero ha.symm
    exact ⟨Units.mk0 a ha0, by
      simpa only [Units.smul_def, Units.val_mk0, Algebra.smul_def] using
        (eq_div_iff y.ne_zero).mp ha⟩

/-- A full-constant unit class viewed as a point of the projectivization over the base field.
Stage I, Lemma 5 of `notes/heights-function-fields.md` (FF3). -/
def projectivePoints : PG k K ≃ Projectivization k K := by
  refine Equiv.ofBijective (fun x : PG k K ↦ Projectivization.mk k (x.out : K) x.out.ne_zero)
    ⟨?_, ?_⟩
  · intro x y h
    exact (Quotient.out_eq x).symm.trans
      (((projective_mk_eq_iff x.out y.out).mp h).trans (Quotient.out_eq y))
  · refine Projectivization.ind fun z hz ↦ ?_
    let x := Units.mk0 z hz
    exact ⟨(x : PG k K), (projective_mk_eq_iff _ x).mpr (Quotient.out_eq _)⟩

/-- A unit class gives the projective point of its underlying nonzero vector.
Stage I, Lemma 5 of `notes/heights-function-fields.md` (FF3). -/
theorem projectivePoints_mk (x : Kˣ) :
    projectivePoints (x : PG k K) = Projectivization.mk k (x : K) x.ne_zero :=
  (projective_mk_eq_iff _ x).mpr (Quotient.out_eq _)

/-- The classes of nonzero sections identified with projective points of the Riemann–Roch space.
Stage I, Lemma 5 of `notes/heights-function-fields.md` (FF3). -/
def sectionPoints (D : Divisor k K) : sections D ≃ Projectivization k (riemannRochSpace D) :=
  by
    let S := riemannRochSpace D
    let f (x : sections D) : S :=
      ⟨(x.val.out : K), (mem_riemannRochSpace_iff_neg_le_ord x.val.out.ne_zero).mpr fun P ↦ by
        rw [← ordClass_mk, show (x.val.out : PG k K) = x.val from Quotient.out_eq _]
        exact x.property P⟩
    let hf (x : sections D) : f x ≠ 0 := fun h ↦
      x.val.out.ne_zero (congrArg Subtype.val h)
    let incl := Projectivization.map S.subtype Subtype.val_injective
    refine Equiv.ofBijective (fun x ↦ Projectivization.mk k (f x) (hf x)) ⟨?_, ?_⟩
    · intro x y h
      have hp := congrArg incl h
      exact Subtype.ext ((Quotient.out_eq x.val).symm.trans
        (((projective_mk_eq_iff x.val.out y.val.out).mp hp).trans (Quotient.out_eq y.val)))
    · refine Projectivization.ind fun v hv ↦ ?_
      have hv0 : (v : K) ≠ 0 := fun h ↦ hv (Subtype.ext h)
      let x := Units.mk0 (v : K) hv0
      let z : sections D := ⟨(x : PG k K), fun P ↦ by
        rw [ordClass_mk]
        exact (mem_riemannRochSpace_iff_neg_le_ord hv0).mp v.property P⟩
      refine ⟨z, Projectivization.map_injective S.subtype Subtype.val_injective ?_⟩
      exact (projective_mk_eq_iff _ x).mpr (Quotient.out_eq _)

/-- The number of projective sections is a geometric sum up to the Riemann–Roch dimension.
Stage I, Lemma 5 of `notes/heights-function-fields.md` (FF3). -/
theorem sections_card [Finite k] (hK : IsFunctionField k K) (D : Divisor k K) :
    Nat.card (sections D) = ∑ i ∈ Finset.range (Divisor.dim D), Nat.card k ^ i := by sorry

/-- A signed order match induces a bijection on projective sections after reindexing the divisor.
Stage I, Lemma 5 of `notes/heights-function-fields.md` (FF3). -/
theorem sections_equiv (u : PG k K ≃* PG l L) (a : Action k K l L) (h : Orders u a)
    (D : Divisor k K) : Nonempty (sections D ≃ sections (Finsupp.domCongr a.1 D)) := by sorry

/-- The Riemann–Roch dimension equals degree plus one minus genus beyond a uniform bound.
Stage I, Lemma 5 of `notes/heights-function-fields.md`. -/
def LargeRR (k K : Type*) [Field k] [Field K] [Algebra k K] : Prop :=
  ∃ N : ℤ, ∀ D : Divisor k K, N ≤ Divisor.degree D →
    (Divisor.dim D : ℤ) = Divisor.degree D + 1 - genus k K

/-- Equal eventual projective counts along place multiples determine field size, degree and genus.
Stage I, Lemma 5 of `notes/heights-function-fields.md` (FF3). -/
theorem count_tail {q Q d e g G : ℕ} (hq : 1 < q) (hQ : 1 < Q) (hd : 0 < d) (he : 0 < e)
    (h : ∃ N : ℕ, ∀ j ≥ N,
      (∑ i ∈ Finset.range ((j : ℤ) * d + 1 - g).toNat, q ^ i) =
        ∑ i ∈ Finset.range ((j : ℤ) * e + 1 - G).toNat, Q ^ i) :
    q = Q ∧ d = e ∧ g = G := by sorry

/-- With eventual Riemann–Roch, the signed order match recovers constant size, genus and degrees.
Stage I, Lemma 5 of `notes/heights-function-fields.md` (FF3). -/
theorem count_invariants [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (rK : LargeRR k K) (rL : LargeRR l L)
    (u : PG k K ≃* PG l L) (a : Action k K l L) (ha : Orders u a) :
    Nat.card k = Nat.card l ∧ genus k K = genus l L ∧ ∀ P, (a.1 P).degree = P.degree := by sorry

end MilnorAlgDep.Heights.FunctionField
