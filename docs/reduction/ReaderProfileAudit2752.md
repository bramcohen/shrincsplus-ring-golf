# Audit of the low and wide profile credit

W21.52 corrects StepCensus2752 10.8.19 (SS8) on S. Reject the
additional 291000 B credit. Model zero incremental source, CPU
and μG for the already implemented substitution. Relative to a
ledger charging SS8 this adds 291000 B and removes its hypothetical
240 CPU s debit, provided the existing profile cost is retained.
No time improvement on the actual run is claimed.

## 1. Source counterexample

SourceStructure2752 row 8 at f5ee41038 proposes capital and slab
for low and broad while keeping high and its dispatcher. On S
the two targeted 28 profiles already use precisely those functions.
At 315d20a4c the path is
`src/Uniform2754PairedLowProfile<X>Closed2752.lean`. Match it to
the unsuffixed name in the S sizes.tsv of digest
`430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13`.
Count the UTF-8 byte slice from the start of def low up to
the start of def high, including the two LF endings.

| X | File B | S B | Low and wide B |
|---|---:|---:|---:|
| 17B7 | 60109 | 60109 | 207 |
| 17B9 | 60269 | 60269 | 207 |
| 28B7 | 233271 | 233271 | 207 |
| 28B9 | 233662 | 233662 | 207 |

For example both definitions at 28B7 are

```lean
def low : Table := fun k d i => (capital registered 16 7 k d false i, slab registered 16 7 k d false i)
def wide : Table := fun k d i => (capital registered 16 7 k d true i, slab registered 16 7 k d true i)
```

The other width uses 9 in both functions. Substitution therefore
gives the identical text. Even deleting both definitions in both
28 files without replacement could free at most 414 B. The high
witness rows and 17 dispatch are outside this change. The earlier
low and wide saving is described in Shrink2752 under Lossless
high profiles. A new reduction of high needs its own proof and
price.
