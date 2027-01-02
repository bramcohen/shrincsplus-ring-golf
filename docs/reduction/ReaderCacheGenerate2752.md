# Generate Alias29 cache values once per unmarked query

W21.51 estimates **500000 B incremental after S4**, 0 μG, with
41 additional CPU s in a timing sensitivity. Integration risk
is high. This replaces the S4 encoding of the same literals.
Use the S sources at 315d20a4c. Keep every key, fork, cutoff,
existing eval theorem check and Cache.correct. Leave the marked
literals alone. This proposal changes candidate expression
generation only.

## 1. Generate the four tables

For b = 0,1,2,8 put n = cap b + 1. For each Alphabet word in
the existing radix range increment a four-dimensional counter
at its digit tuple plus (1,1,1,1). Use axes 0 through n.
Take prefix sums from low to high along each axis in turn.
After j axes an entry counts words with those j coordinates
bounded by the entry and all other coordinates fixed there.
This invariant follows by partitioning on the next coordinate.
At j = 4 it computes cnt. In the packed definition the four
shift indices run from 0 to 8, enough for every nonnegative
difference from a digit to a threshold minus one. Each
digit-plus-shift is ≤ 16 and the total at an index is at most
2025, so base 17 and the 24-bit lanes have no carries.
Zero coordinates give zero as in cnt.

Apply multi b to each resulting count. Extend by zero **after**
this step. Replace each entry by itself minus the next entry
along an axis, in ascending order. Do this for all four axes
in signed integers. After j passes this is the alternating
sum of the 2^j corresponding corners, a direct induction
using the untouched successor. Thus it is quickDiff in
Alias29FastRows. Discard zero differences. These tables are
shared across the start, mode and exponent triples.

## 2. Delay the large shifts

Write B = 2^136. For each nonzero corner difference d form
A, F, G from central, front and back using the prefix counters
and **B** as v. Each row is a polynomial of degree at most one
with nonnegative coefficients. The sum of the numeric copy
multipliers in any one row is at most 128 by the script. Hence
the coefficient sum of a row is ≤ 128·2025 < 2^18. The checked
exponent triples have k + a + c ≤ 6. The product

    A^k · F^a · G^c

has degree at most six and coefficient sum ≤ 2^108. Evaluation
at B therefore encodes its exact seven coefficients with no
carries. A zero base with exponent zero contributes one.
Skip only factors with a positive exponent and zero base.
For each h = 0 through 6 add d times coefficient h to signed
accumulator u h. After **all** corners return

    ∑ h, u h · 2^(1632 h).

By distributivity this is evaluation at B^12 of the summed
polynomial, exactly the v in code_eq at Alias29FastValue:230.
There is no size or sign restriction on the accumulators.
Extract digits before multiplying by d, since signed cancellation
across slots would invalidate a digitwise reading.

## 3. Candidate and checking interfaces

Group by (b,s,m), retaining the exact query order within each
existing eval theorem. For each batch of exponent triples
generate a list of integers with the existing Mathlib eval%
mechanism. Materialize each selected integer once under a short
definition. Use the same definition at both occurrences. A
sample target in Alias29.FastRows, given the proposed generator
returning List Int, is

```lean
def c0200 : List Int := eval% generateRows 0 4 2
  [(1,0,0),(2,0,0),(3,0,0),(4,0,0),(5,0,0),(6,0,0)]
def u0200 : Int := eval% (c0200.getD 0 0)
theorem first0200 : code 0 4 2 1 0 0 = u0200 := by decide +kernel
#print axioms first0200
```

In the submission keep the existing conjunction and its axiom
report, with the displayed equality as its first component.
At the corresponding tab0 entry use u0200. The same proof by
fromGrid and branch applies. If list compilation repeats work,
factor the 11 groups into shared materialized results before
indexing the individual constants. No correctness assumption on
generateRows is needed for the certificate. Each candidate still
has to pass the original equality check. Verify equality to the
original stored integers separately for the migration.

## 4. Replay and cost

Run `python3 -I -B docs/reduction/scripts/ReaderCacheGenerate2752.py SIZES`
with the pinned S sizes.tsv. The four prefix tables and the
polynomial replay match all 978 cache entries, including 582
marked ones checked separately with id and final shift 136h.
The 396 unmarked keys and values also match the 61 Alias29Eval
files. Two runs gave identical output. SHA256 of sorted result
lines is `a0ff5c3bc46727ee63bf40cf4fd3f80d989c493e0fa58e984d1b12b467f8eb43`.

| b | Unmarked queries | Hex literal B per copy | Nonzero products |
|---|---:|---:|---:|
| 0 | 6 | 10242 | 20148 |
| 1 | 178 | 390662 | 363282 |
| 2 | 106 | 242753 | 540388 |
| 8 | 106 | 242816 | 337186 |

Replacing both copies yields 2·886473 = 1772946 B gross.
Deduct all 1192231 B of 10.8.5 even though that estimate also
uses longer marked literals from CachedRows. Of the remaining
580715 B reserve 128 B per query for keys, names and projections,
16384 B for generation and 13643 B for further overlap. This
leaves 500000 B. No credit for removing files or the marked set.
Keep W21.46 separate since its proof bodies are outside these
literals.

The 2003760 visits to nonzero differences give 1261004 products
after dropping zero factors. Model 20 μs extra per visit including
setup, extraction, code generation and materialization for 41
CPU s rounded up. At 100 μs it is 201 CPU s. Both prices assume
no repeat of a batch per projection and unchanged kernel costs.
The Python audit is no measurement of Lean. Pilot b = 2, start 0,
mode 2 with a full group and compare peak, generation and kernel
time separately.
