# All center powers in one word

This is an alternative inner calculation for Row.slice in
[SourceFixedPowers](../../src/SourceFixedPowers2752.lean).
The main use is the pair of middle books, shared by six direct stages
and all 26 direct comparisons. It also applies to the rear book.
It does not address the separate Walk prescription and tariff costs.

Let A,B,C be a row's three linear polynomials over the naturals, with
C=0 in short mode, and let f be its frequency. Assume the existing
guards on row size (at most 620000) and total frequency (at most
2025). Write X=2^560 and T=X^29. Parentheses at X denote evaluation.
For n=l+t≤28, use the word

    W(l,t) = f B(X)^l C(X)^t sum_{k=0}^{28−n} A(X)^k T^k.

Build W(0,0) by geometric division (x^29−1)/(x−1) at x=A(X)T when
x>1. At x=0 the sum is 1, and at x=1 it is 29. An alternative uses
binary splitting G(2a)=(1+x^a)G(a), G(2a+1)=1+x G(2a) for length G.
An increment in l or t first truncates modulo T^(28−n), then multiplies by
B(X) or C(X), respectively. The product by a linear form b₀+b₁X
can also be implemented as b₀ times the word plus a left shift by
560 of b₁ times the word. Produce W(0,t+1) from W(0,t), and walk
the B direction separately for each t. No division by a row element
is needed in the update, including zero rows.

For each k in range the polynomial inside its T digit has degree
≤k+l+t≤28. Every coefficient, even after accumulating all rows of
the bucket, is bounded by 2025·620000^28 < X. Hence there is no
carry across survivor counts or across centers. Truncation deletes
only the largest k and the update follows by distributivity.
For arbitrary rows the desired Lean identity under these guards,
k+l+t≤28 and j≤k+l+t, is

    limb scale (∑ i, word (r i) (w i) l t) (29*k+j)
      = limb scale (∑ i, w i * (r i).slice k l t) j.

One proof takes the coefficient of degree 29*k+j in the sum of
shifted polynomials. Lower center powers have degree at most 29*k−1
after shifting, higher powers start at least at 29*(k+1). Apply
polynomial_limb, then slice_eq to recover the original histogram
read with its multinomial. The test does not interchange rounding
or clipping with summation.

## Benchmark design and preliminary cost

For a single synthetic frequency-2025 row with entries
(1021,141,103333,17771,17717,300123), reduce the sum of all 435
words modulo X−1. Since X and T are both 1 there, the expected
residue is the sum over k+l+t≤28 of f A(1)^k B(1)^l C(1)^t modulo
X−1. This checks every word with a small independent reference.
Compare with computing all 4495 triples separately and summing the
same values modulo X−1. The residue is a test of implementation
and timing only. The proof uses exact digits, never a residue test.

The largest row word fits in 470960 bits. There are 434 updates
per dense row. The two middle catalogues have 4129 rows, thus
1791986 updates before skipping zero cases. At an assumed 50–250
microseconds per update this part alone would take 90–448 s.
Budget 10–25 kB of new source for this lemma, specialized update
and lookup substitution. This excludes aggregation and the rest
of the 95 checks. Test the kernel time on a single row before
using this layout.

### Standalone timing

With geometric division, kernel type checking took 21.7 ms per row
using one multiply per update, 26.3 ms with the shift and two smaller
products, and 120 ms for the direct triple sum. For eight rows with
the first entry increased by 0,…,7 the ordinary packed version took
197 ms and the sampled process-group peak was 554598400 bytes.
All four residue checks used no axioms. At 197/8 ms the 4129 middle
rows alone project to 102 seconds. The test sums the words in the
order produced. A consumer needing random access or extra grouping
must separately account for that cost. Memory scales poorly if the
kernel retains the intermediate words. Avoid a single reduction
containing all rows.

### Arithmetic form of the proof

A simpler read uses two consecutive extractions at radices T and X.
For row size at most 620000 every linear value at X is bounded by
620000 X, since X≥1. A fixed k+l+t≤28 therefore contributes at most
(620000 X)^28. Even with all weights, 2025 (620000 X)^28 < X^29 = T.
So the sum of words has no carry between T-digits. Apply Radix.extract
at k and then the original j-digit read of the resulting fixed slice.
The original slice_eq supplies the multinomial factor unchanged.
This avoids proving any global digit guard by computing a word at
all positions.

For an unweighted row start with sum of (A(X)T)^k over 0≤k≤28.
Use a geometric series or 29 iterations w ↦ 1+A(X)T w from zero.
At each step from current length n+1 to n, the low part is below
T^n by induction on n: append one digit bounded by T−1. The discarded
term is a multiple of T^n. Thus truncating first and multiplying
by the new linear value gives the intended next word. Perform t
increments in C then l in B and weight only at the end. This gives
a reusable row word indexed by (l,t), independent of k and j.

### Guarded bucket substitution and read costs

Use the two centerGrow recursions with centerSeed as in the arithmetic
proof. Sum the weighted centerWords before selecting k. The sum is
an ordinary fold of the same natural weights used by Bucket.slim.
By rangeFold the aggregate is the sum in centerWords_read.
Since T=2^16240, the k-digit is (sum >>> (16240 k)) mod T by
Nat.shiftRight_eq_div_pow and pow_mul. This is an optional replacement
of slim inside the existing guard. On failure retain the old fallback
read. Any choice depending on q or bucket size only preserves the
same column, by the two guarded identities. Use the new path only
for loads at least 12 and groups of at least eight rows in this
trial. These are scheduling choices and need no numerical premise.

The timings above covered arithmetic in production order only. For
random access by (l,t), summing the 435 weighted words took 61.9 ms
for one synthetic row with centerGrow and centerSeed. Reading every
k separately by division then summing took 2.58 s. A shift and
mask took 222 ms and a shift with remainder 276 ms. For eight rows
with frequency 253 and first entry 1021+i, i=0,…,7, the same
checksum across all triples took 764 ms after summing rows first
with shift and remainder. The direct triple sum took 1.28 s.
The two eight-row probes used no axioms. Peak sampled process-group
memory rose from 805306368 to 1017511936 bytes. This timing would
give 394 s for 4129 rows in groups of eight. The relative size of
the groups and how expressions are shared by callers matter.
This is not a budget estimate for all 95 comparisons.

### Seed division and binary truncation

For a fixed positive length 29 return 1 when a=0. Otherwise let
x=aT≥2. Define S(0)=0 and S(n+1)=1+x S(n). The invariant
S(n)(x−1)+1=x^n follows from expanding the successor and using
(x−1)+1=x. Thus (x^29−1)/(x−1)=S(29), with exact division by a
positive number. The zero branch follows directly from S(28+1).
Replace each truncation mod T^r by bitwise and with
(1 shifted left by 16240r)−1. Use r=1 for the final read.
These changes preserve every existing read even for r=0.

Changing just the two truncations in the eight-row probe gave
679 ms. With both masks and the guarded seed division the time was
592 ms, sampled peak 1022722048 bytes, and the checksum theorem
used only propext. This projects to 306 s under the same grouping
assumption as above. Allow 2–4 kB more source for the identities.
