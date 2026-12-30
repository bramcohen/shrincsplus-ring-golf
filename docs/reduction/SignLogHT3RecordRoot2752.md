# Root selections point into live record lists

## Approach

Use the final two array bounds and the register equations from
HT3FinalRoot2752. The search selects array indices. The live
record invariant converts their pointer values to list membership.

## Estimate

The two root children use frame numbers 2 and 3. Every selected
descendant through frame 823 is covered by the same invariant.

## Proof

The last batch leaves both array base addresses unchanged. Its
USED field gives the left length, and the right length survives.
The first matching pair supplies strict bounds on both indices.
The state that installs the selected pair in x17 and x18 leaves
all memory unchanged, so the list and record facts still apply.
Use readable from SignLogHT3WalkRecords2752 for the full traversal.
