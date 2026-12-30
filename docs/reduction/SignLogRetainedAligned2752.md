# Word alignment for immutable HT3 reads

Generalize the exclusion in SignLogRetainedFrameWrites2752 to
any k below 64 outside the seven readable residues. For the aligned
word backing the four-byte read the resulting statement is

```lean
private theorem frameAligned {z : Nat} (fixed : FixedRead z) (j : Nat) :
    z - z % 8 ≠ node j ∧ z - z % 8 ≠ node j + 24
```

Let r = z % 8. Adding r back to either proposed equality gives z at
offset r or 24 + r from the row, by subtraction cancellation since r ≤ z.
Both are below 64. The first is strictly below 8 and the second lies
in [24,32), so neither is permitted. These two exclusions cover the frame
base store and the cursor store for any j. No word alignment hypothesis
on z is needed for this calculation.
