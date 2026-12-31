# Separate the two low-row checks on Int3m

Use d567274d446ca8cf5e1454e2cc4c305627e170eb. In the Int3m log
WidthRun10B4Closed2752 reports wideFits, broadOK, fits0 and part0
before a memory exception. The last completed slice covers x below
two. Use the existing WidthRows2752 argument and ShrinkWidthRows2752
lemmas from 9ab6d45d79. The latter source is identical on this base.

## Width ten, block four

Keep the original definitions and the wide check in a separate module.
For each start r = 0, 3, …, 78 use one module to prove

```lean
theorem rowsRToS : MaskColumns.fitsRows mask raw r (r+3) = true
```

Here R and S stand for the decimal endpoints and both endpoints
are numerals in each actual statement. Split the 81 rows into
[0,18), [18,54), [54,81), corresponding respectively to the original
pairs (lo,n) = (0,2), (2,4), (6,3). In each interval combine adjacent
triples by MaskColumns.rows_join. Each output has the same left and
right boundaries as the union of its two inputs. At the final step
these endpoints are 9*lo and 9*(lo+n). Apply MaskColumns.slice_of_rows
to obtain exactly the original fits0, fits2 and fits6 statements.
Keep the derivations of part0, part2, part6 and digits unchanged.
No new invariant is required.

## Q6 prefix

This file contains three scalar comparisons. It has no fitsSlice
premise. Move the original entry6 definition unchanged into a common
module and prove the following three statements in separate files
under Alias29.PairLite.Tape.P1.Q6M6.

```lean
theorem bound16 : entry6 16 ≤ 11375328216742470748 * 16^6
theorem bound32 : entry6 32 ≤ 2746709527859122930 * 32^6
theorem bound64 : entry6 64 ≤ 770693068951392982 * 64^6
```

Each is the corresponding original closed kernel decision. The join
uses bound16, bound32 and bound64 directly for p16, p32 and p64.
The original file reports axioms only after the third declaration.
The log therefore cannot establish which check failed or whether a
single scalar check fits. Isolation gives the queue one memory reading
per scalar. The 8 GiB target is unverified for both sets of parts.

Probe the two joins and their direct clients Uniform2754PairedLowSeven
and Uniform2754PairedLowWidthRun10B3Closed2752. W21.203 takes no
resource credit pending measurement.

## Widths eleven and twelve, block five

Int3m also reached broadOK and then hit an interpreter memory
exception before reporting fits0 on WidthRun11B5 and WidthRun12B5.
Apply the same argument to both namespaces. The exact endpoints
are as follows.

| Module | Original (lo,n) | Row intervals |
|---|---|---|
| WidthRun11B5 | (0,2), (2,3), (5,4) | [0,18), [18,45), [45,81) |
| WidthRun12B5 | (0,1), (1,2), (3,3), (6,3) | [0,9), [9,27), [27,54), [54,81) |

Check each of rows 0 through 17 separately and use triples thereafter.
These cuts refine every displayed interval. For each subinterval [r,s)
use the closed theorem with statement
`MaskColumns.fitsRows mask raw r s = true`. Join within each original
slice and apply slice_of_rows once. No declaration in the wide check
or downstream proof changes statement. The two direct clients are
WidthRun11B4Closed2752 and WidthRun12B4Closed2752 with prefix
Uniform2754PairedLow.
