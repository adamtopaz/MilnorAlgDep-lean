module

public import MilnorAlgDep.Milnor.Integral.Relative.Comparison

/-!
# The saturation of a subgroup of units

Not in the blueprint; auxiliary for the reconstruction theorems modulo an arbitrary subgroup of
constants (`MilnorAlgDep.Milnor.General`).

For a subgroup `H` of a commutative group `G`, `Subgroup.sat H` is the subgroup of the elements
some positive power of which lies in `H` (the isolator of `H`). Rationally nothing changes:
`VOf H = VOf (sat H)` and `MilnorKQ H ≅ MilnorKQ (sat H)` (`MilnorKQ.satEquiv`), but the
saturation is the natural target of the homomorphisms `τ_*` produced by the reconstruction
theorems: a field embedding `τ` with `φ₁ [x] = r • [τ x]` only maps `H` into `sat H'`.

## Main definitions

* `Subgroup.sat H`, with `Subgroup.mem_sat`, `Subgroup.le_sat`, `Subgroup.mem_sat_of_pow_mem`
  (`sat H` is saturated).
* `MilnorKQ.satEquiv H : MilnorKQ H ≃ₐ[ℚ] MilnorKQ (sat H)`, whose underlying homomorphism is the
  projection `MilnorKQ.proj (le_sat H)`.
-/

@[expose] public section

namespace MilnorAlgDep

namespace Subgroup

variable {G : Type*} [CommGroup G] (H : _root_.Subgroup G)

/-- The saturation (isolator) of a subgroup `H` of a commutative group: the elements some
positive power of which lies in `H`. -/
def sat : _root_.Subgroup G where
  carrier := {g | ∃ n : ℕ, 0 < n ∧ g ^ n ∈ H}
  mul_mem' := by
    rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [mul_pow, pow_mul, pow_mul']
    exact H.mul_mem (H.pow_mem ha n) (H.pow_mem hb m)
  one_mem' := ⟨1, one_pos, by rw [one_pow]; exact H.one_mem⟩
  inv_mem' := by
    rintro a ⟨n, hn, ha⟩
    exact ⟨n, hn, by rw [inv_pow]; exact H.inv_mem ha⟩

variable {H}

theorem mem_sat {g : G} : g ∈ sat H ↔ ∃ n : ℕ, 0 < n ∧ g ^ n ∈ H :=
  Iff.rfl

variable (H) in
theorem le_sat : H ≤ sat H :=
  fun g hg ↦ ⟨1, one_pos, by rwa [pow_one]⟩

/-- `sat H` is saturated: if `g ^ n ∈ sat H` with `n > 0`, then `g ∈ sat H`. -/
theorem mem_sat_of_pow_mem {g : G} {n : ℕ} (hn : 0 < n) (hg : g ^ n ∈ sat H) : g ∈ sat H := by
  obtain ⟨m, hm, hgm⟩ := hg
  exact ⟨n * m, Nat.mul_pos hn hm, by rwa [pow_mul]⟩

theorem sat_mono {H₁ H₂ : _root_.Subgroup G} (h : H₁ ≤ H₂) : sat H₁ ≤ sat H₂ :=
  fun _ ⟨n, hn, hg⟩ ↦ ⟨n, hn, h hg⟩

end Subgroup

namespace VOf

variable {L : Type*} [Field L] {H : _root_.Subgroup Lˣ}

/-- `[a] = 0` in `VOf H` if and only if `a ∈ sat H`. -/
theorem cls_eq_zero_iff_mem_sat (a : Lˣ) : cls H (.ofMul a) = 0 ↔ a ∈ Subgroup.sat H :=
  cls_eq_zero_iff a

end VOf

namespace MilnorKQ

variable {L : Type*} [Field L]

variable (H : _root_.Subgroup Lˣ) in
/-- `MilnorKQ H ≅ MilnorKQ (sat H)`: the projection is an isomorphism of graded `ℚ`-algebras,
since `sat H / H` is torsion. -/
noncomputable def satEquiv : MilnorKQ H ≃ₐ[ℚ] MilnorKQ (Subgroup.sat H) :=
  projEquiv (Subgroup.le_sat H) fun _ hc ↦ hc

theorem satEquiv_toAlgHom (H : _root_.Subgroup Lˣ) :
    (satEquiv H).toAlgHom = proj (Subgroup.le_sat H) :=
  rfl

theorem isGraded_satEquiv (H : _root_.Subgroup Lˣ) : IsGraded (satEquiv H).toAlgHom :=
  isGraded_proj _

theorem isGraded_satEquiv_symm (H : _root_.Subgroup Lˣ) : IsGraded (satEquiv H).symm.toAlgHom :=
  (isGraded_satEquiv H).symm

end MilnorKQ

end MilnorAlgDep
