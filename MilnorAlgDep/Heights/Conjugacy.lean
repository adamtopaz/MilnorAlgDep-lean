module

public import MilnorAlgDep.Heights.Residues

/-!
# Power lifts in a common Galois field

One Galois automorphism for the power lift on all inputs (Lemma 10 of `notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable {N : Type*} [Field N] [NumberField N]

/-- One automorphism of the common Galois field realizes the power lift on every input. Part of
Lemma 10 of `notes/heights.md` (package W7). -/
theorem fixed_conjugate [IsGalois ℚ N] (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N)
    (hS : {p : ℕ | Split N p}.Infinite) (π : FinitePlace K ≃ FinitePlace L)
    (hp : ∀ v p, p.Prime → (Over (π v) p ↔ Over v p))
    (T : Kˣ →* Lˣ) {m D : ℕ} (hm : 0 < m) (hD : D ≠ 0)
    (hn : ∀ (n : ℕ) (h : n ≠ 0), n.Coprime D → T (natUnit K n h) = natUnit L n h ^ m)
    (hU : ∀ v x, x ∈ MilnorK.principalUnits (valAt v) →
      T x ∈ MilnorK.principalUnits (valAt (π v))) :
    ∃ σ : N ≃ₐ[ℚ] N, ∀ x : Kˣ, j (T x : L) = (σ (i (x : K))) ^ m := by sorry

end MilnorAlgDep.Heights
