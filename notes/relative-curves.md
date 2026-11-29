# Rescaling after dividing out the constants

This is the written calculation in blueprint Remark 9.29. It has no Lean counterpart.

Put `k = ℚ̄` and `K = k(t)`. Every element of `Kˣ` factors into a constant and a product of
integer powers of the distinct linear factors `t − a`, with `a ∈ k`, by unique factorization
over `k`. Thus `Kˣ/kˣ` is free abelian with basis the classes of `t − a`. Write `e_a` for the
corresponding basis of the rationalized group, which is degree one of the relative rational
Milnor ring.

For `a ≠ b`, take `x = (t − a)/(b − a)`. Then `[x] = e_a` and `[1 − x] = e_b` in the
relative group, so the Steinberg relation gives `e_a e_b = 0`. The squares vanish as well
by the identity `{u,u} = {u,−1}`. The relative ring is generated in degree one, so all
degrees at least two vanish. Rescaling a single basis element by `2` and fixing all other
basis elements therefore gives a graded rational algebra automorphism.

Every field automorphism of `K` preserves `k`, the relative algebraic closure of `ℚ` in `K`.
It acts on the integral lattice `Kˣ/kˣ` by an automorphism, taking each primitive vector
to another primitive vector. A rational scalar taking one primitive lattice vector to
another must be `1` or `−1`. Since the rescaling fixes some basis element, a putative common
degree scale would have to be `1` or `−1`. But the rescaled basis element is twice a primitive
vector, so such a field automorphism and degree scale cannot induce the given map.
