module

public import Mathlib.Data.Fintype.Pigeonhole
public import MilnorAlgDep.Heights.Residues

/-!
# Power lifts in a common Galois field

One Galois automorphism valid for all inputs in the proof of Blueprint Lemma 13.12.
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField PrimePlaces

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable {N : Type*} [Field N] [NumberField N]

/-- The finite-place absolute value and its discrete valuation detect the same strict inequality
with one. -/
private theorem Conjugacy.lt_one_iff (v : FinitePlace K) (z : K) :
    v z < 1 ↔ valAt v z < 1 := by
  rw [← v.norm_embedding_eq, FinitePlace.norm_embedding', ← NNReal.coe_one, NNReal.coe_lt_coe,
    WithZeroMulInt.toNNReal_lt_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal)]

/-- Absolute value one at a finite place implies primitive order zero. -/
private theorem Conjugacy.ord_eq_zero_of_eq_one (v : FinitePlace K) (x : Kˣ)
    (hx : v (x : K) = 1) : ordAt v x = 0 := by
  rw [← v.norm_embedding_eq, FinitePlace.norm_embedding', ← NNReal.coe_one, NNReal.coe_inj] at hx
  have hnorm := HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal
  have hval := (WithZeroMulInt.toNNReal_eq_one_iff _ (ne_of_gt (zero_lt_one.trans hnorm))
    hnorm.ne').mp hx
  simp [hval]

/-- A field map carrying the source valuation ideal into the target valuation ideal sends
principal units to principal units. -/
private theorem Conjugacy.map_principalUnits (f : K →+* N) {v : FinitePlace K}
    {W : FinitePlace N} (hf : ∀ z, v z < 1 → W (f z) < 1) {x : Kˣ}
    (hx : x ∈ MilnorK.principalUnits (valAt v)) :
    Units.map f.toMonoidHom x ∈ MilnorK.principalUnits (valAt W) := by
  rw [MilnorK.mem_principalUnits] at hx ⊢
  apply (Conjugacy.lt_one_iff W _).mp
  change W (f (x : K) - 1) < 1
  rw [← map_one f, ← map_sub]
  exact hf _ ((Conjugacy.lt_one_iff v _).mpr hx)

/-- If the denominator has valuation at most one and the ratio is a principal unit, the
difference has valuation less than one. -/
private theorem Conjugacy.sub_lt_one (W : FinitePlace N) (x y : Nˣ)
    (hy : valAt W (y : N) ≤ 1) (hxy : x / y ∈ MilnorK.principalUnits (valAt W)) :
    valAt W ((x : N) - (y : N)) < 1 := by
  have he : (x : N) - (y : N) = ((↑(x / y) : N) - 1) * (y : N) := by
    rw [Units.val_div_eq_div_val, sub_mul, div_mul_cancel₀ _ y.ne_zero, one_mul]
  rw [he, map_mul]
  calc
    _ ≤ valAt W ((↑(x / y) : N) - 1) * 1 := by gcongr
    _ < 1 := by simpa only [mul_one] using MilnorK.mem_principalUnits.mp hxy

/-- At aligned lifts, congruences of `x` to `n` and `y` to `n^m` give `j(y) ≡ (σ(i(x)))^m`
at the target place. -/
private theorem Conjugacy.congruence (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N)
    {v : FinitePlace K} {w : FinitePlace L} {V W : FinitePlace N} {σ : N ≃ₐ[ℚ] N}
    (hi : Extends i v V) (hj : Extends j w W) (hσ : ∀ z : N, V z < 1 ↔ W (σ z) < 1)
    (x : Kˣ) (y : Lˣ) (m n : ℕ) (hn : n ≠ 0)
    (hx : x / natUnit K n hn ∈ MilnorK.principalUnits (valAt v))
    (hy : y / natUnit L n hn ^ m ∈ MilnorK.principalUnits (valAt w)) :
    W (j (y : L) - (σ (i (x : K))) ^ m) < 1 := by
  let f := σ.toRingEquiv.toRingHom.comp i.toRingHom
  have hf (z : K) (hz : v z < 1) : W (f z) < 1 := (hσ _).mp ((hi z).mp hz)
  have hnx : Units.map f.toMonoidHom (natUnit K n hn) = natUnit N n hn :=
    Units.ext (map_natCast f n)
  have hny : Units.map j.toRingHom.toMonoidHom (natUnit L n hn) = natUnit N n hn :=
    Units.ext (map_natCast j n)
  have hxW := Conjugacy.map_principalUnits f hf hx
  have hyW := Conjugacy.map_principalUnits j.toRingHom (fun z ↦ (hj z).mp) hy
  rw [map_div, hnx] at hxW
  rw [map_div, map_pow, hny] at hyW
  have hxW' := (MilnorK.principalUnits (valAt W)).pow_mem hxW m
  rw [div_pow] at hxW'
  have hval : valAt W (n : N) ≤ 1 := by
    simpa only [map_natCast] using W.maximalIdeal.valuation_le_one (K := N) (n : 𝓞 N)
  have hvalpow : valAt W (↑(natUnit N n hn ^ m) : N) ≤ 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact pow_le_one₀ zero_le hval
  have h := (valAt W).map_sub_lt (Conjugacy.sub_lt_one W _ _ hvalpow hyW)
    (Conjugacy.sub_lt_one W _ _ hvalpow hxW')
  rw [sub_sub_sub_cancel_right] at h
  apply (Conjugacy.lt_one_iff W _).mpr
  exact h

/-- Embed two number fields into a common finite Galois field with infinitely many completely
split primes, and match their finite places over the same rational primes. If a multiplicative
homomorphism `T` preserves principal units at matched places and agrees with the `m`th power on
positive integers coprime to a nonzero modulus, one Galois automorphism `σ` satisfies
`j (T x) = (σ (i x)) ^ m` for every source unit `x`. Part of Blueprint Lemma 13.12. -/
theorem fixed_conjugate [IsGalois ℚ N] (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N)
    (hS : {p : ℕ | Split N p}.Infinite) (π : FinitePlace K ≃ FinitePlace L)
    (hp : ∀ v p, p.Prime → (Over (π v) p ↔ Over v p))
    (T : Kˣ →* Lˣ) {m D : ℕ} (hD : D ≠ 0)
    (hn : ∀ (n : ℕ) (h : n ≠ 0), n.Coprime D → T (natUnit K n h) = natUnit L n h ^ m)
    (hU : ∀ v x, x ∈ MilnorK.principalUnits (valAt v) →
      T x ∈ MilnorK.principalUnits (valAt (π v))) :
    ∃ σ : N ≃ₐ[ℚ] N, ∀ x : Kˣ, j (T x : L) = (σ (i (x : K))) ^ m := by
  classical
  let S := {p : ℕ | Split N p} \ {p | p ∣ D}
  have hdiv : {p : ℕ | p ∣ D}.Finite := (Set.finite_Iic D).subset
    fun _ hpD ↦ Nat.le_of_dvd (Nat.pos_of_ne_zero hD) hpD
  have : Infinite S := (hS.sdiff hdiv).to_subtype
  have hchoice (p : S) : ∃ (v : FinitePlace K) (V W : FinitePlace N) (g : N ≃ₐ[ℚ] N),
      Over v p.val ∧ Over W p.val ∧ Extends i v V ∧ Extends j (π v) W ∧
        ∀ z : N, V z < 1 ↔ W (g z) < 1 := by
    have hprime := p.property.1.1
    obtain ⟨v, hv⟩ := exists_over_prime (K := K) hprime
    obtain ⟨V, W, g, -, hW, hi, hj, hg⟩ :=
      aligned_lifts i j hv ((hp v p.val hprime).mpr hv)
    exact ⟨v, V, W, g, hv, hW, hi, hj, hg⟩
  choose v V W g hv hW hi hj hg using hchoice
  -- Fix the automorphism on an infinite fiber before choosing the input.
  obtain ⟨σ, hσ⟩ := Finite.exists_infinite_fiber g
  let P := g ⁻¹' ({σ} : Set (N ≃ₐ[ℚ] N))
  have : Infinite P := hσ
  have hv_inj : (fun p : P ↦ v p.val).Injective := by
    intro p q e
    apply Subtype.ext
    apply Subtype.ext
    change v p.val = v q.val at e
    rw [← (over_iff _ _).mp (hv p.val), e, (over_iff _ _).mp (hv q.val)]
  have hW_inj : (fun p : P ↦ W p.val).Injective := by
    intro p q e
    apply Subtype.ext
    apply Subtype.ext
    change W p.val = W q.val at e
    rw [← (over_iff _ _).mp (hW p.val), e, (over_iff _ _).mp (hW q.val)]
  refine ⟨σ, fun x ↦ ?_⟩
  by_contra hne
  let d : N := j (T x : L) - (σ (i (x : K))) ^ m
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  -- Pick a prime where both the input and the alleged nonzero difference are local units.
  have hxfin := (FinitePlace.hasFiniteMulSupport (Units.ne_zero x)).preimage hv_inj.injOn
  have hdfin := (FinitePlace.hasFiniteMulSupport hd).preimage hW_inj.injOn
  obtain ⟨p, -, hpnot⟩ := ((Set.infinite_univ : (Set.univ : Set P).Infinite).sdiff
    (hxfin.union hdfin)).nonempty
  simp only [Set.mem_union, Set.mem_preimage, Function.mem_mulSupport, not_or, not_not] at hpnot
  have hs := split_down i p.val.property.1
  obtain ⟨n, hnn, hcop, hxU⟩ := split_residue_CRT (v p.val) hs (hv p.val) hD
    p.val.property.2 x (Conjugacy.ord_eq_zero_of_eq_one _ _ hpnot.1)
  have hyU := hU (v p.val) _ hxU
  rw [map_div, hn n hnn hcop] at hyU
  have hgσ : g p.val = σ := p.property
  have halt := Conjugacy.congruence i j (hi p.val) (hj p.val) (hgσ ▸ hg p.val)
    x (T x) m n hnn hxU hyU
  exact (ne_of_lt halt) hpnot.2

end MilnorAlgDep.Heights
