# Six exponent sets and their predecessor closure

Keep the 28 ordered prefixes and the three weights of CacheWeights2752.
Work in CacheSliceWeights2752 with the following supplier interfaces.

```lean
def powers (p : Nat) : List Nat
def link (xs : List Nat) (u : Nat) : Nat × Nat
def evaluate (p : Nat) (forms : Nat × Nat × Nat) : List (Nat × Nat)
```

For a prefix p take s = (p div 5) mod 5 and m = p mod 5. In increasing
lexicographic order enumerate k,a,c with k+a+c ≤ 6. When m = 4 require
k = 0 and a > 0. Otherwise require k > 0. Require a = 0 when s ≥ 2
and c = 0 when s ≥ 4. Write u = 49k + 7a + c. This gives powers p.
Keep all entries in the recurrence, but return only those with
u mod 49 nonzero or with both p < 275 and m nonzero.

The six output shapes are the k axis (6), the k,c triangle with k
positive (21), the same with both components positive (15), the a,c
triangle with a positive (21), the k,a,c simplex with k positive (56)
and the simplex without the k axis (50). For example with k positive
translate k down by one to get at most five remaining units. Stars
and bars gives 8 choose 3 = 56 and the axis accounts for six. The
ordered comparison in scripts/CachePowers2752.py checks the exact
prefix-specific choice including every omitted axis entry. This is a
finite statement about the original cache, not about arbitrary queries.

## Reuse signed monomials

For each u decrement c if positive, else a if positive, else k.
The resulting number is u−1, u−7 or u−49 respectively. It is either
zero or occurs earlier in powers p. Indeed decrementing c preserves
the first positive coordinate. Decrementing a preserves k when k > 0,
and when k = 0 the final a step reaches zero. The last case lies on
the k axis. Each nonzero predecessor satisfies the same constraints.
Keeping intermediate k-axis entries is essential. In the 50-element
shape (1,0,1) has predecessor (1,0,0), which is not an output.

Use slot zero for the signed stencil value d and slot j+1 for the
j-th monomial. Record each predecessor slot and the coordinate that
was decremented. At a fixed grid point with weights L,F,R prove by
induction on slot j that the stored value is d times L^k F^a R^c.
At zero all exponents vanish. At each other slot the predecessor is
available, and multiplying by the recorded factor restores its one
missing power by the successor law. This proof works for signed d
and zero weights, including exponent zero. Sum the slots over grid
points and then take the specified output subset, with key 343p+u.
This is exactly the original value per entry and preserves the old
signed comparisons and tab hierarchy.

There are 120 additional axis entries over all prefixes. On the
actual nonzero stencil points the 3025992 requested monomials use
3306138 single multiplications including those intermediate entries.
Time and memory must still be measured. Do not count the reduction
of repeated powers as a reduction in the signed kernel checks.

## Comparison on the second alphabet

Use the actual 255-word second alphabet and b = 1 in a single small
file with no imports. At prefix 306 the 50 marked entries use s = 1,
m = 1. At prefix 32 the 56 unmarked entries use s = 1, m = 2.
Comparing the output of each supplier with the literal values gave
exact agreement in both groups. For timing, run both methods on the
same inputs, reading the prefix from an IO reference and storing the
result in another between clock samples. In the initial version both
times read zero because the pure terms could be evaluated outside the
timed interval. Exclude those readings. Repeat three times in each
order and compare the resulting lists after stopping the clock.

| Prefix | First method | Direct powers ms | Predecessor ms |
|---|---|---|---|
| 306 | Direct | 107, 104, 102 | 76, 75, 80 |
| 306 | Predecessor | 109, 109, 119 | 101, 83, 84 |
| 32 | Direct | 745, 810, 748 | 454, 447, 454 |
| 32 | Predecessor | 786, 761, 785 | 524, 456, 453 |

Medians are 108 versus 81.5 ms and 773 versus 454 ms. Both methods
include grid and signed difference construction. Predecessor timing
also includes the order, links and final index pairing. Direct triple
inputs were prepared outside the timed interval. The two paired runs
peaked at 440320000 and 439746560 B sampled RSS. No timing for other
groups, imported elaboration or proof validation follows.
