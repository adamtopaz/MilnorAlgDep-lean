module

public import Mathlib.NumberTheory.NumberField.Ideal.Basic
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
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- A field unit has valuation one exactly when its primitive order is zero. -/
private theorem Residues.val_eq_one_iff_ord_eq_zero (v : FinitePlace K) (x : Kˣ) :
    valAt v (x : K) = 1 ↔ ordAt v x = 0 := by
  constructor
  · intro h
    simp [h]
  · intro h
    have hlog : WithZero.log (valAt v (x : K)) = 0 := neg_eq_zero.mp h
    rw [← WithZero.exp_log ((map_ne_zero (valAt v)).mpr x.ne_zero), hlog, WithZero.exp_zero]

/-- Two algebraic integers have the same residue exactly when their difference has valuation less
than one. -/
private theorem Residues.quotient_eq_iff (v : FinitePlace K) (a b : 𝓞 K) :
    Ideal.Quotient.mk v.maximalIdeal.asIdeal a = Ideal.Quotient.mk v.maximalIdeal.asIdeal b ↔
      valAt v ((a : K) - (b : K)) < 1 := by
  rw [Ideal.Quotient.eq, ← v.maximalIdeal.valuation_lt_one_iff_mem (K := K)]
  change valAt v (algebraMap (𝓞 K) K (a - b)) < 1 ↔ _
  rw [map_sub]

/-- At a prime of residue characteristic prime to the order of the root group, the only root
that is a principal unit is one. Part of Lemma 12 of `notes/heights.md` (package W5). -/
theorem faithful_roots (v : FinitePlace K) {p : ℕ} (hp : p.Prime) (hv : Over v p)
    (hm : ¬ p ∣ NumberField.Units.torsionOrder K) (x : Kˣ)
    (hx : x ∈ Mu K) (hU : x ∈ MilnorK.principalUnits (valAt v)) : x = 1 := by
  let P := v.maximalIdeal.asIdeal
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := hv
  have hP : P.absNorm ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr
    v.maximalIdeal.isPrime.ne_top
  have hcop : P.absNorm.Coprime (NumberField.Units.torsionOrder K) := by
    rw [← P.pow_inertiaDeg p]
    exact (hp.coprime_iff_not_dvd.mpr hm).pow_left _
  let n := orderOf (x : K)
  have hn : 0 < n := by
    dsimp only [n]
    rw [orderOf_units]
    exact (CommGroup.mem_torsion x |>.mp hx).orderOf_pos
  let : NeZero n := ⟨hn.ne'⟩
  have hprim : IsPrimitiveRoot (x : K) n := IsPrimitiveRoot.orderOf _
  have hprimInt : IsPrimitiveRoot hprim.toInteger n :=
    (IsPrimitiveRoot.map_iff_of_injective (f := algebraMap (𝓞 K) K)
      RingOfIntegers.coe_injective).mp hprim
  let ζ : (𝓞 K)ˣ := hprimInt.toRootsOfUnity.val
  have hζ : ζ ∈ NumberField.Units.torsion K :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hprimInt.toRootsOfUnity.property⟩
  have hval : (ζ : K) = (x : K) := rfl
  have hred : P.torsionMapQuot ⟨ζ, hζ⟩ = 1 := by
    apply Units.ext
    rw [Ideal.torsionMapQuot_apply, Units.val_one, ← map_one (Ideal.Quotient.mk P)]
    apply (Residues.quotient_eq_iff v _ _).mpr
    change valAt v ((ζ : K) - algebraMap (𝓞 K) K 1) < 1
    rw [map_one, hval]
    exact MilnorK.mem_principalUnits.mp hU
  have hζone : (⟨ζ, hζ⟩ : NumberField.Units.torsion K) = 1 :=
    (Ideal.torsionMapQuot_injective hP hcop) (hred.trans (map_one P.torsionMapQuot).symm)
  apply Units.ext
  rw [← hval, show ζ = 1 from congrArg Subtype.val hζone]
  rfl

/-- At two distinct finite places a local unit at the second can be multiplied by a principal
unit at the first to become a principal unit at the second. Part of Lemma 12 of
`notes/heights.md` (package W5). -/
theorem two_prime_CRT (x : Kˣ) {v w : FinitePlace K} (hvw : v ≠ w)
    (hw : ordAt w x = 0) : ∃ a : Kˣ,
      a ∈ MilnorK.principalUnits (valAt v) ∧ a * x ∈ MilnorK.principalUnits (valAt w) := by
  let P := v.maximalIdeal.asIdeal
  let Q := w.maximalIdeal.asIdeal
  have hPQ : P ≠ Q := fun h ↦ hvw (FinitePlace.maximalIdeal_injective
    (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h))
  have hx : valAt w (x : K) = 1 := (Residues.val_eq_one_iff_ord_eq_zero w x).mpr hw
  have hxi : valAt w (x : K)⁻¹ ≤ 1 := by rw [map_inv₀, hx, inv_one]
  obtain ⟨b, hb⟩ := w.maximalIdeal.exists_valuation_sub_lt_of_integer hxi 1
  let e := Ideal.quotientInfEquivQuotientProd P Q (Ideal.isCoprime_of_isMaximal hPQ)
  obtain ⟨a, ha⟩ := (e.surjective.comp Ideal.Quotient.mk_surjective)
    (1, Ideal.Quotient.mk Q b)
  have haP : Ideal.Quotient.mk P a = 1 := by
    simpa [e] using congrArg Prod.fst ha
  have haQ : Ideal.Quotient.mk Q a = Ideal.Quotient.mk Q b := by
    simpa [e] using congrArg Prod.snd ha
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at haP
  have haPv : valAt v ((a : K) - 1) < 1 := by
    have h := (Residues.quotient_eq_iff v a 1).mp (haP.trans (map_one _).symm)
    change valAt v ((a : K) - algebraMap (𝓞 K) K 1) < 1 at h
    rwa [map_one] at h
  have haQw := (Residues.quotient_eq_iff w a b).mp haQ
  have hnear : valAt w ((a : K) - (x : K)⁻¹) < 1 := by
    rw [← sub_add_sub_cancel (a : K) (b : K) ((x : K)⁻¹)]
    exact (valAt w).map_add_lt haQw hb
  refine ⟨Units.mk0 (a : K) (RingOfIntegers.coe_ne_zero_iff.mpr ha0),
    MilnorK.mem_principalUnits.mpr haPv, MilnorK.mem_principalUnits.mpr ?_⟩
  change valAt w ((a : K) * (x : K) - 1) < 1
  have hmul : ((a : K) - (x : K)⁻¹) * (x : K) = (a : K) * (x : K) - 1 := by
    rw [sub_mul, inv_mul_cancel₀ x.ne_zero]
  rw [← hmul, map_mul, hx, mul_one]
  exact hnear

/-- A unit at a split prime has the residue of a positive integer coprime to a prescribed
modulus away from that prime. Part of Lemma 10 of `notes/heights.md` (package W5). -/
theorem split_residue_CRT (v : FinitePlace K) {p D : ℕ} (hs : Split K p)
    (hv : Over v p) (hD : D ≠ 0) (hp : ¬ p ∣ D) (x : Kˣ) (hx : ordAt v x = 0) :
    ∃ (n : ℕ) (hn : n ≠ 0), n.Coprime D ∧
      x / natUnit K n hn ∈ MilnorK.principalUnits (valAt v) := by
  classical
  let P := v.maximalIdeal.asIdeal
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  let : NeZero p := ⟨hs.1.ne_zero⟩
  have hcard : Fintype.card (𝓞 K ⧸ P) = p := by
    rw [Fintype.card_eq_nat_card, ← Ideal.absNorm_eq_natCard]
    exact hs.2.2 v hv
  let e := (ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hs.1 hcard).symm
  have vx : valAt v (x : K) = 1 := (Residues.val_eq_one_iff_ord_eq_zero v x).mpr hx
  obtain ⟨a, ha⟩ := v.maximalIdeal.exists_valuation_sub_lt_of_integer (le_of_eq vx) 1
  obtain ⟨r, hr⟩ := ZMod.natCast_zmod_surjective (e (Ideal.Quotient.mk P a))
  let c := Nat.chineseRemainder (hs.1.coprime_iff_not_dvd.mpr hp) r 1
  let n := c.val + p * D
  have hn : n ≠ 0 := (Nat.lt_of_lt_of_le (Nat.mul_pos hs.1.pos (Nat.pos_of_ne_zero hD))
    (Nat.le_add_left _ _)).ne'
  have hnp : n ≡ r [MOD p] := Nat.add_modulus_mul_modEq_iff.mpr c.property.1
  have hnD : n ≡ 1 [MOD D] := by
    rw [show n = c.val + D * p from congrArg (c.val + ·) (Nat.mul_comm p D)]
    exact Nat.add_modulus_mul_modEq_iff.mpr c.property.2
  have hncop : n.Coprime D := Nat.coprime_of_mul_modEq_one 1 (by simpa using hnD)
  have hnq : Ideal.Quotient.mk P (n : 𝓞 K) = Ideal.Quotient.mk P a := by
    apply e.injective
    simp only [map_natCast, ← hr]
    exact (ZMod.natCast_eq_natCast_iff n r p).mpr hnp
  have hna : valAt v ((n : K) - (a : K)) < 1 := by
    have h := (Residues.quotient_eq_iff v (n : 𝓞 K) a).mp hnq
    change valAt v (algebraMap (𝓞 K) K (n : 𝓞 K) - (a : K)) < 1 at h
    rwa [map_natCast] at h
  have hnear : valAt v ((n : K) - (x : K)) < 1 := by
    rw [← sub_add_sub_cancel (n : K) (a : K) (x : K)]
    exact (valAt v).map_add_lt hna ha
  have hlt : valAt v ((n : K) - (x : K)) < valAt v (x : K) := by rwa [vx]
  have hnv : valAt v (n : K) = 1 := ((valAt v).map_eq_of_sub_lt hlt).trans vx
  refine ⟨n, hn, hncop, MilnorK.mem_principalUnits.mpr ?_⟩
  rw [Units.val_div_eq_div_val]
  change valAt v ((x : K) / (n : K) - 1) < 1
  have hfrac : (x : K) / (n : K) - 1 = ((x : K) - (n : K)) / (n : K) := by
    rw [sub_div, div_self (Nat.cast_ne_zero.mpr hn)]
  rw [hfrac, map_div₀, hnv, div_one, Valuation.map_sub_swap]
  exact hnear

end MilnorAlgDep.Heights
