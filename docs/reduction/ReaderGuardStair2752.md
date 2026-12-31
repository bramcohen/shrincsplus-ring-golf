# W19.74 Split the remaining g1 sum at the first coordinate

In FastPairs at cae8a714ff the g1 term surviving W19.73 has index

    rect (max a d) 13 f + rect (max a d) 13 c.

Write S(r,t) = 48·rect r 13 t. For each r from zero through eleven
form the two natural numbers

    E(r) = ∑_{d=r} w · 2^S(r,f)
    P(r) = ∑_{d≤r} w · 2^S(r,f)

over second triples (d,e,f) of weight w. The exponent in P uses
the threshold r throughout. Summing E(0) through E(r) would instead
use d and is generally wrong.

For 0 ≤ c ≤ 22 compute a suffix table by descending r, starting at
T(12,c) = 0 and setting

    T(r,c) = T(r+1,c) + (E(r) <<< S(r,c)).

Then for a first triple (a,b,c), 0 ≤ a ≤ 11, the sum of the weighted
atom20 values at g1, before its factor four and first multiplicity, is

    (P(a) <<< S(a,c)) + T(a+1,c).

To prove this, induct downwards on r. The suffix is the sum over
d ≥ r of w·2^(S(d,f)+S(d,c)). The base follows from d < 12.
Partitioning d ≥ r into equality and strict inequality gives the
step by distributivity and shift multiplication. In the original
g1 sum, d > a makes max a d = d and gives the suffix at a+1.
When d ≤ a the maximum is a. Factoring out 2^S(a,c) gives the
displayed prefix shift. The equality case belongs to the prefix
only. The remaining first coordinate b does not enter this term.

Prove this identity for arbitrary finite weighted lists satisfying
the coordinate bounds. For the application, drop zero weights and
check d < 12 and f < 23 for the retained list, which is also the
first list. Check generated E, P and the base and steps of T once
against the finite definitions. Downward induction gives the whole
table without rechecking a complete suffix at each read. Reuse it
across the eleven batches. This preserves each first row individually
and needs no estimate about carries.

Run python3 -I -B docs/reduction/scripts/ReaderGuardStair2752.py.
The pilot compares all 122 live rows to their direct sums. There
are 122 equality contributions, 856 prefix contributions, 276 suffix
steps and 122 final shifts, totaling 1376 against 14884 direct g1
terms. These counts exclude filtering, indexing and checking shared
tables. Reserve +7500 B incremental on W19.73, 0 μG and zero CPU
credit. Measure all batch checks, table generation, memory and
printed axioms before adoption.
