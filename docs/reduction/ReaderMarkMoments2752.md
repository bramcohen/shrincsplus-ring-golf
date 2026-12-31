# Reuse the signed moment proof for the marked queries

W19.41 extends the W19.39 elimination lemma to the marked
comparisons at 315d20a4c. Use the checked signed table of
ReaderMarkSparse2752. No change to the marked candidate
numerals is needed.

## Why the same elimination works

Start with the signed coefficients of the triples of markC,
markA, markB evaluated at 2^136. These are already the values
needed by markValue. In particular the displacement to 1632
bits in the unmarked computation would be incorrect here.
Within a group of fixed b,s,d, choose a permutation of the
three forms and apply it to the exponent triples as well.

For a prefix E of the reordered exponents and a remaining
tuple T, store the sum over points with remaining tuple T of
the signed difference times the powers specified by E. After
the input merge this holds for the empty prefix by additivity.
Given the invariant, group the records by their tail and
multiply each coefficient by the head to exponent e before
adding. The head is constant on the old fiber, so moment_step
from ReaderEvalMoments2752 proves the invariant for E extended
by e. At the empty tail the remaining sum is the required
markValue by markSum_sparse. Permuting the powers in the
product does not change it. A canceled record can be omitted
before multiplying because all its continuations would be
multiplied by the same zero. A zero head with e=0 still emits
the incoming coefficient.

Consequently the checker may use a different order for every
group. It only needs to establish that each is a permutation.
If also using W19.35, remove exactly the queries justified by
its missing-coordinate proof before enumerating prefixes.
The unpruned version checks all zero answers directly.

## Pilot and price

Run scripts/ReaderMarkMoments2752.py. It computes the answers
in all six orders and checks each against the direct signed
sums and original literals. It selects the fewest single-form
multiplications, breaking ties lexicographically. The order
selection can be made offline. Only the selected order is
needed in the actual proof.

| Grouping | Queries | Groups | Multiplications |
|---|---:|---:|---:|
| Across modules | 582 | 17 | 116935 |
| Across modules after W19.35 | 313 | 14 | 116935 |
| Original modules | 582 | 81 | 290954 |
| Original modules after W19.35 | 313 | 69 | 253958 |

The shared, unpruned order and cost transcript SHA256 is
6cac866fb0aa7113c2c55275e49a3949cd2f58908fd86895a240bbbabc41938e.
Three shared groups have no surviving initial coefficients.
The identical multiplication totals for the first two schedules
are a measured property of these keys. Prefix administration
and final equality checking can still differ. W19.36 counts
complete products, so its counts are not directly comparable
with this single-form measure.

Allow +7000 B incremental when both the W19.36 signed tables
and W19.39 elimination proofs are available, 0 μG and zero
CPU credit until measured. This replaces the per-query product
loop in W19.36. The shared version need not pay for W19.35
if it checks all 582 queries. Risk is high if grouping across
the 81 module boundaries increases peak memory. Start with
the separate version and keep all original theorem names and
axiom diagnostics.
