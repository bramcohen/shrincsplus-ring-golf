# Fixed reads exclude three frame writes

For the immutable top inputs in SignLogRetainedStatic2752 use one statement.

```lean
private theorem frameWrites {z f j : Nat} (fixed : FixedRead z) (site : f = node j) :
    z ≠ f + 4 ∧ z ≠ f + 44 ∧ z ≠ f + 52
```

Suppose z = f + k for one of these offsets. By the site equality,
z ≥ 0x92000, and z % 64 = k since the base and stride are multiples
of 64 and k < 64. The possible residues in FixedRead are 8, 12, 16,
20, 32, 36 and 40. Substituting k gives a contradiction in each case.

Use the last two exclusions for FinishedTip.words, all three for
Batch.unchanged and the first and third for Loop.Keep at the issuance
point. The port and allocation inequalities for the latter two follow by
transitivity from 0x2060 ≤ 0x80000 and 0x9ee00 ≤ 0xc0000. No property
of the row index or the order of writes is needed for the exclusions.
