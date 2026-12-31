# Rechecking the stored Terminal recurrence with two rows

The three fee vectors at cee444f0a are still available. Rec16.fees
is in SixRec16A. Rec32.fees and Rec64.fees are in SixShare. The
missing Rec16B, Rec16C, Rec32C and Rec64C modules supply proof steps
that can be replaced by [PairCheck](TerminalDirect2752.md) at db37d819c.
Do not change any fee literal or the seed.

For each width u = 16, 32, 64 retain the original proposition in the
respective Rec namespace, for example

```lean
theorem valid : ∀ m < 6,
    TaggedCount 16 (6-m) 6 (fees m) (fees (m+1))
```

For width 16 prove valid0 and valid1 in SixRec16A at the supplied
fees. Apply the forward implication of pairCheck_iff with the width
bound by direct comparison. Enumerate the seven Fin values and both
flags by kernel reduction. Reuse those two results at widths 32 and
64 by the existing Six.share, which accepts block labels 6 and 5.
In SixRecAll split m at the six possible values. The first two
are valid0 and valid1. The last four for each width use the same
finite check as at width 16. Thus 14 checks cover 18 transitions.
For each fixed k and h, both legal indices are tested by a single
maximum comparison. This is 196 comparisons, covering 336 distinct
rows before sharing any work between flags. The guards, support,
initial fees and final vectors are unchanged. The cost in μG is zero.

This is a proposed replacement of missing proofs. The coefficient
comparisons establish that the test is sufficient. Only a successful
kernel run can establish the specific inequalities at these fee words.
