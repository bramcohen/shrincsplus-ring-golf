# Ordered flags for a single shared Interior prefix

Use the namespace of Uniform2752InteriorPool at 206efc3f4.
For an individual input flag and exit count, c holds the coefficients
a,b,t,x,y,z and v holds L,R,l,r in the notation of InteriorPool2752.
Use pointwise order, so the same formulas apply to each incoming
count before the sum over exits.

```lean
def flagRow (c : Fin 6 → ℚ) (v : Fin 4 → ℚ) : ℚ × ℚ :=
  let new := c 3 * v 0 + c 4 * v 1 + c 5 * max (v 0) (v 1)
  (c 0 * v 0 + c 1 * v 1 + c 2 * max (v 0) (v 1) + new,
   c 0 * v 2 + c 1 * v 3 + c 2 * max (v 2) (v 3) + new)

def orderedChild (v : Fin 4 → ℚ) := v 0 ≤ v 1 ∧ v 2 ≤ v 3

theorem flag_linear (c : Fin 6 → ℚ) (v : Fin 4 → ℚ) (h : orderedChild v) :
    flagRow c v = ((c 0+c 3)*v 0 + (c 1+c 2+c 4+c 5)*v 1,
      c 0*v 2 + (c 1+c 2)*v 3 + c 3*v 0 + (c 4+c 5)*v 1)

theorem flag_mono {c d : Fin 6 → ℚ} {v w : Fin 4 → ℚ}
    (hc : 0 ≤ c) (hv : 0 ≤ v) (hcd : c ≤ d) (hvw : v ≤ w) :
    flagRow c v ≤ flagRow d w

theorem flag_pool {ι : Type} (s : Finset ι) (c : Fin 6 → ℚ)
    (v : ι → Fin 4 → ℚ) (h : ∀ i ∈ s, orderedChild (v i)) :
    flagRow c (∑ i ∈ s, v i) = ∑ i ∈ s, flagRow c (v i)
```

In flag_linear replace both maxima by their right arguments and
collect coefficients. For flag_mono bound both components by repeated
add_le_add and mul_le_mul, using max_le_max and positivity of each
factor. For flag_pool the child inequalities add by sum_le_sum.
Apply flag_linear outside and inside the sum. Distribute the constant
multipliers and use equality in both product components.

In a prefix the same branch bit appended to two comparable flags
preserves inclusion after deleting the oldest bit. Thus the four
entries v at the smaller flag are each bounded by those at the larger
one. At either flag, the left successor is contained in the right.
flag_mono proves preservation, then flag_pool allows one advancement
of the sum of the individual unrounded vectors. This commutation
is applied before the pooled upward ceiling of InteriorPool2752.
