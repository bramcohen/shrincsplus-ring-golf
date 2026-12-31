# One proposal per unmarked execution group

Specialize the count construction of W21.51 (ReaderCacheGenerate2752
at bec1895ce). Keep the full signed arithmetic at the final weight,
so no polynomial coefficient bounds are needed. One group has constant
b, start and mode. Preserve all 396 occurrence positions and all marked
data. Each unmarked group gives a list of proposals in statement order.

Write n = cap b + 2, use four axes of length n and put each alphabet
word in its digit tuple plus one. Each digit is at most cap b. Along
each axis in turn, at a positive coordinate add the preceding entry,
scanning in increasing order. After j passes the entry counts words
whose shifted digits are bounded above by the first j coordinates and
equal the remaining coordinates. Induct on the current coordinate by
partitioning into equality and strict inequality. The resulting count
is cnt, including zero at a zero coordinate. In the original packed
histogram convolution every coordinate difference required lies in
0 through 8, the unshifted sum of a digit and a shift is at most 16,
and every histogram value is below the base 2^24.

Apply multi b to the counts, then extend this array by zero outside
the box. At each point take the signed first difference on all four
axes. Substituting the definition of δ from Alias29FastRows gives
quickDiff. Use the original central, front and back formulas with the
same count table and v = base^12. For each exponent triple sum
difference times central^k times front^a times back^c. Only omit zero
differences. This is value at the chosen v and multi, hence the code
quantity by the existing value theorem. Convert the proposal to Nat
only at the end. A negative total would fail the original signed
equality, so nonnegativity is never a trusted hypothesis.

For every fixed query with arguments b,s,m,k,a,c and position i in
the batch, retain the corresponding proof goal in this form

```lean
code b s m k a c = ((batch.getD i 0 : Nat) : Int)
```

Keep one conjunction per original eval module checked by decide +kernel.
Use precisely the same right side at the unmarked leaf in CachedRows.
The existing fromGrid proof supplies validity by definition of
Query.compute. Keep every branch proof, fork, key, cutoff and fallback.
The exported statements remain

```lean
theorem validRows : known.valid
theorem readRows (q : Query) : known.read q = q.compute
```

Apply Cache.correct to validRows. This also covers cache misses and
queries outside the generated ranges. No μG change. The byte comparison
must replace the two residual allocations simultaneously, without a
second credit for S4 or the W21.51 projection.

## Source measurement

Run `python3 -I -B generators/CacheBatch2752.py` with a fresh directory
argument for the 63 modules. It verifies SHA-256 on inputs in read order
and outputs in module order, framing each as module, NUL, source, NUL.
A batch is local to one eval file, so two files can rebuild the same
table. The original 1,942,554 raw bytes become 213,624 including helper
and 107 axiom queries. Replacing the two planned residuals (513,729)
and keeping 181,343 paired bytes gives 394,967 against 490,830.
This is a source projection conditional on kernel checks and integration.
