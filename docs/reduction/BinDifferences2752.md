# Ordered bin positions by successive differences

At 027fe2d842 the five largest BinsData sources left by the filter in
NextFive2752 have 1,484,387 B but only 80,392 B of initial allowance.
Retain W17.BP2's decision to recover counts from the aggregate. Replace
the W21.107 mask and column tables with one byte stream per index.

| Index | Bytes before stream compression | Base85 bytes |
|---:|---:|---:|
| 4 | 14124 | 4408 |
| 5 | 13069 | 4098 |
| 3 | 15099 | 4949 |
| 6 | 12034 | 3608 |
| 2 | 15999 | 5744 |
| Five | 70325 | 22807 |

Across all 34 sources the streams cost 69,720 B before quotes and
declarations. Relative to the 114,723 B in ReaderBinDirectory2752
the payload difference is 45,003 B. Include reader and source overhead
before pricing either implementation. No part of the historical
4,726,883 B reduction should be subtracted a second time.

## Order invariant

Store a key as 150 + 3M + e. Reset p to 129 at each key. For each
low l in order store 21 + (p − 1 − l), then its column numbers in
order, then continue with p = l. The three ranges are disjoint.
Columns are below 21, differences occupy 21 through 149 by l < p ≤ 129,
and keys occupy 150 through 251. Empty tables require no sentinel.

Scan the reversed bytes. Maintain the columns pending at the next low,
the completed difference rows pending at the next key, and the completed
keys. Prepend a column to the first list. At a low prepend its positive
step (byte minus 20) and that column list to the second, clearing the
first. At a key recover M and e by quotient and remainder by three,
prepend the key and second list to the third and reset both pending
lists. Induction on the number of processed bytes shows each list is
in forward order, because each newly processed item originally preceded
the entire corresponding suffix. At a key boundary there are no pending
columns. After a whole table neither pending list contains anything.
In forward order over a key, subtract each step from p. Since the step
is p − l this restores l, preserving the invariant for the next step.

## Count supplier and proof boundary

For i < 34 cache the 63 values aggN e c and 129 values wtN i g.
For a key (M,e) form the 21 slices of the aggregates at M, add and
take the last nonzero field, excluding (3,0) exactly as gapListN.
If absent or M < i return all zeros. Otherwise take the 21 slices at
M − i. Multiply field g of each by its cached weight for i ≤ g < 129,
sum and reduce modulo 2 raised to 288 times one plus the last gap.
This is rowN by unfolding gsumN, gapListN, aval and rowSum. Skipping
g < i removes zero terms. Use fieldAt 288 on this result at each low.

In the existing SieveBinsTab context the intended interfaces are

```lean
def replayRows (i n : Nat) (s : String) : Rows
noncomputable def rows : Rows
theorem good00 : goodE 4 rows 0 0 = true
theorem rows_good : good 4 rows
```

Use eval% to supply only rows from the decoded n bytes. Keep all nine
goodE checks by decide +kernel for each i, with the original rows_good
proof. Even a wrong supplier must pass these checks. bins_of_good then
applies with no additional hypothesis. The original ordering also
matters to consumers traversing the lists, so compare whole tables.

Run python3 -I -B docs/reduction/scripts/BinDifferences2752.py.
It rebuilds the weights by forwarding mass with factors 15, 31, 63
at offsets 16, 8, 4 and saturating at 128, which is step by collecting
each destination including its saturated tail. For gap g, mass at d
goes to field max(g − d, 0), exactly wt including the sum at zero.
The script compares all 156,588 ordered entries and all packed columns
including omitted positions against the seven aggregate sources.
The SHA-256 of streams in index order with one newline each is
6fd056624f7df817db8249738ebb636f905cae82c7b2bea659f0967dd9fd8502.
This replay does not measure elaboration or certify Lean acceptance.
