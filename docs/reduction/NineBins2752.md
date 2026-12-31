# Sharing the nine-case proof across bin tables

For each fixed i and fixed rows the goal good i rows quantifies over
two natural numbers strictly below three. Move the elimination of both
bounds to a single lemma in Uniform2752InteriorBandSieveBinsTab.

```lean
theorem goodNine {i : Nat} {rows : Rows}
    (h00 : goodE i rows 0 0 = true)
    (h01 : goodE i rows 0 1 = true)
    (h02 : goodE i rows 0 2 = true)
    (h10 : goodE i rows 1 0 = true)
    (h11 : goodE i rows 1 1 = true)
    (h12 : goodE i rows 1 2 = true)
    (h20 : goodE i rows 2 0 = true)
    (h21 : goodE i rows 2 1 = true)
    (h22 : goodE i rows 2 2 = true) : good i rows
```

Given eta and part below three, each is 0, 1 or 2 by the natural order.
Split first on eta, then part, and substitute each equality in the goal.
For eta = a and part = b the hypothesis hab now has exactly the target
type. In particular the last case uses h22. No property of i or of the
supplier was used. Instantiate in each numbered module with i replaced
by its numeral.

```lean
theorem rows_good : good i rows := by
  apply goodNine <;> decide +kernel
```

The nine premises remain separate closed decisions. This keeps the
original partition of the checked range of M. The lookup consumes
rows_good and rows. Remove the nine individual theorem names from
each namespace only in this alternative. A direct name search found
no other uses in the Uniform2752 sources of the production or frozen
sets. The previous branch retains those declarations for any client
outside those sets. Compare source size and check the downstream walk.
