module

public import MilnorAlgDep.Kronecker.Integral.FunctionField.General
public import Mathlib.FieldTheory.FinTrdeg
public import TauCeti.FieldTheory.IntermediateField.Adjoin.AlgebraicIndependent

/-!
# The integral theorem for fields finitely generated over `ℚ`

Not in the blueprint: a consequence of the integral theorem for function fields of one variable
over arbitrary constant fields of characteristic `0`
(`MilnorK.exists_eq_mapEquiv_functionField_of_charZero`, which extends Blueprint Theorem 9.3). See
`notes/integral.md`, Section 5.

**Theorem (G).** Let `K`, `L` be fields finitely generated over `ℚ` (`Algebra.EssFiniteType ℚ`),
neither of them algebraic over `ℚ`. Every isomorphism of graded rings `K^M_*(K) ≃+* K^M_*(L)` of
integral Milnor rings is `τ_*` or `(-1)^deg ∘ τ_*` for a unique field isomorphism `τ : K ≃+* L`.

*Proof.* `K` is a function field of one variable over the subfield `k = ℚ(s ∖ {x})`, where `s` is
a finite transcendence basis of `K / ℚ` and `x ∈ s`: `K / k` is finitely generated, and of
transcendence degree one since `trdeg(k / ℚ) ≥ |s| - 1` (Tau Ceti's
`TauCeti.natCard_le_trdeg_adjoin_union_iff`), `x` is transcendental over `k`
(`TauCeti.algebraicIndependent_iff_forall_transcendental_adjoin`) and
`trdeg(k / ℚ) + trdeg(K / k) = |s|` (`trdeg_add_eq`); Tau Ceti's
`TauCeti.isFunctionField_iff_trdeg_eq_one` concludes
(`Kronecker.exists_isFunctionField_of_essFiniteType`). Then Theorem (F) applies.

## Main statements

* `Kronecker.exists_isFunctionField_of_essFiniteType`.
* `MilnorK.exists_eq_mapEquiv_of_essFiniteType`,
  `MilnorK.existsUnique_eq_mapEquiv_of_essFiniteType`,
  `MilnorK.nonempty_ringEquiv_iff_of_essFiniteType`: Theorem (G).
-/

@[expose] public section

open TauCeti IntermediateField

namespace MilnorAlgDep

namespace Kronecker

variable {K : Type*} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]

/-- A field finitely generated over `ℚ` (`Algebra.EssFiniteType ℚ K`) and not algebraic over `ℚ`
is an algebraic function field of one variable over a subfield `k`: over `k = ℚ(s ∖ {x})`, where
`s` is a finite transcendence basis of `K / ℚ` and `x ∈ s`, the field `K` has transcendence
degree one. -/
theorem exists_isFunctionField_of_essFiniteType (hK : ¬ Algebra.IsAlgebraic ℚ K) :
    ∃ k : IntermediateField ℚ K, IsFunctionField k K := by
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis ℚ K
  obtain ⟨y⟩ :=
    hs.nonempty_iff_transcendental.2 (Algebra.transcendental_iff_not_isAlgebraic.2 hK)
  set x : K := y.val
  have hx : x ∈ (s : Set K) := y.property
  set k := adjoin ℚ ((s : Set K) \ {x})
  have hind : AlgebraicIndependent ℚ ((↑) : ↥(s : Set K) → K) := hs.1
  have hxk : Transcendental k x :=
    (algebraicIndependent_iff_forall_transcendental_adjoin.1 hind) x hx
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.of_comp ℚ k K
  refine ⟨k, isFunctionField_iff_trdeg_eq_one.2 ?_⟩
  -- the transcendence degrees of `K / ℚ`, `k / ℚ` and `K / k`
  have htot : Algebra.trdeg ℚ K = s.card := by
    rw [← hs.cardinalMk_eq_trdeg]
    simp
  have hk : ((s.card - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ k := by
    have hsub : AlgebraicIndependent ℚ ((↑) : ((s : Set K) \ {x} : Set K) → K) :=
      hind.mono Set.sdiff_subset
    have h := (natCard_le_trdeg_adjoin_union_iff (F := ℚ) (T := ∅) (by simp)).2 hsub
    rw [Subtype.range_coe, Set.union_empty] at h
    refine le_trans (le_of_eq ?_) h
    rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem hx, Set.ncard_coe_finset]
  have h1 : (1 : Cardinal) ≤ Algebra.trdeg k K := by
    have := (algebraicIndependent_unique_type_iff (ι := Unit) (x := fun _ ↦ x)).2 hxk
    simpa using this.lift_cardinalMk_le_trdeg
  have hadd := trdeg_add_eq ℚ k (A := K)
  rw [htot] at hadd
  -- cardinal arithmetic with finite cardinals
  have hfin : Algebra.trdeg ℚ k + Algebra.trdeg k K < Cardinal.aleph0 :=
    hadd ▸ Cardinal.natCast_lt_aleph0
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 ((self_le_add_right _ _).trans_lt hfin)
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.1 ((self_le_add_left _ _).trans_lt hfin)
  rw [ha, hb] at hadd
  rw [ha] at hk
  rw [hb] at h1 ⊢
  norm_cast at hadd hk h1 ⊢
  omega

end Kronecker

namespace MilnorK

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] [Algebra.EssFiniteType ℚ K]
  [Algebra.EssFiniteType ℚ L]

/-- **The integral theorem for fields finitely generated over `ℚ`** (not in the blueprint: it
extends Blueprint Theorem 9.3 and the integral form of Theorem D, Blueprint Remark 9.30). Let `K`,
`L` be fields finitely generated over `ℚ` (`Algebra.EssFiniteType ℚ`), neither of them algebraic
over `ℚ`. Then every isomorphism of graded rings `φ : K^M_*(K) ≃+* K^M_*(L)` of integral Milnor
rings is `τ_*` or `(-1)^deg ∘ τ_*` for a field isomorphism `τ : K ≃+* L`. Each of `K`, `L` is a
function field of one variable over a subfield
(`Kronecker.exists_isFunctionField_of_essFiniteType`), and
`MilnorK.exists_eq_mapEquiv_functionField_of_charZero` applies. -/
theorem exists_eq_mapEquiv_of_essFiniteType (hK : ¬ Algebra.IsAlgebraic ℚ K)
    (hL : ¬ Algebra.IsAlgebraic ℚ L) (φ : MilnorK K ≃+* MilnorK L)
    (hφ : IsGraded (φ : MilnorK K →+* MilnorK L)) :
    ∃ τ : K ≃+* L, φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L) := by
  obtain ⟨k, hk⟩ := Kronecker.exists_isFunctionField_of_essFiniteType hK
  obtain ⟨k', hk'⟩ := Kronecker.exists_isFunctionField_of_essFiniteType hL
  exact exists_eq_mapEquiv_functionField_of_charZero hk hk' φ hφ

/-- **Uniqueness** in `MilnorK.exists_eq_mapEquiv_of_essFiniteType` (not in the blueprint): the
field isomorphism `τ` is determined by `φ` (`MilnorK.eq_of_eq_mapEquiv_or`), and only one of the
two cases occurs (`MilnorK.mapEquiv_ne_trans_negDeg`). -/
theorem existsUnique_eq_mapEquiv_of_essFiniteType (hK : ¬ Algebra.IsAlgebraic ℚ K)
    (hL : ¬ Algebra.IsAlgebraic ℚ L) (φ : MilnorK K ≃+* MilnorK L)
    (hφ : IsGraded (φ : MilnorK K →+* MilnorK L)) :
    ∃! τ : K ≃+* L, φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L) := by
  obtain ⟨τ, hτ⟩ := exists_eq_mapEquiv_of_essFiniteType hK hL φ hφ
  exact ⟨τ, hτ, fun τ' hτ' ↦ eq_of_eq_mapEquiv_or hτ' hτ⟩

/-- **Fields finitely generated over `ℚ` are determined by their integral Milnor rings** (not in
the blueprint): for fields `K`, `L` finitely generated and not algebraic over `ℚ`,
`K^M_*(K) ≅ K^M_*(L)` as graded rings if and only if `K ≅ L`. -/
theorem nonempty_ringEquiv_iff_of_essFiniteType (hK : ¬ Algebra.IsAlgebraic ℚ K)
    (hL : ¬ Algebra.IsAlgebraic ℚ L) :
    (∃ φ : MilnorK K ≃+* MilnorK L, IsGraded (φ : MilnorK K →+* MilnorK L)) ↔
      Nonempty (K ≃+* L) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨τ⟩ ↦ ⟨mapEquiv τ, isGraded_mapEquiv τ⟩⟩
  obtain ⟨τ, -⟩ := exists_eq_mapEquiv_of_essFiniteType hK hL φ hφ
  exact ⟨τ⟩

end MilnorK

end MilnorAlgDep
