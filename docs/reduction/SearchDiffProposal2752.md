# Reconstruct the eight Diff tables

Extend [SearchProposal](SearchProposal2752.md) to Alias29Diff0 through
Alias29Diff7 on 676b41292. These are separate from Uniform2754V4
through V6. This replaces the same tables as any earlier estimate for
regenerating these eight modules, including the Diff part of 10.10.97–99.

Use namespace SearchDiffProposal2752 with these proposal signatures.

```lean
def points (r C : Nat) (A B : List Nat) : List (Nat × Nat)
def level (z b C n : Nat) (A B seed : List Nat) : List Nat
```

For i from 2 to 2C let j be floor(i/2). Use key (i−j)j and cost
up(up(x,A[i−j]),B[j]), with x initially up(z,z) and updated to
up(x,z) after each point. At i = 2j the two heads have index j.
At i = 2j+1 the left head advances, and then the recursive call
advances the right head. This proves the indexing by induction
on the number of pairs. Keep the multiplication order because
rounding makes reassociation unsafe. For example in the last
level of Diff7, A comes from v15 and B from v16.

Run the previous level rule with this grid and the actual z of
each theorem. Use offsets 401, 901, 2026 for b = 2, 3, 4 respectively
and zero otherwise. Retain the first 80 cells exactly at those three
widths by keeping ten complete blocks of the old decoder, reading
each seven-bit width before advancing by eight times that width.
These are the only nonempty pair tables. The threshold starts at
one and advances by at least one, so all remaining tests use run1
or the empty-row reduction to run1. In particular width zero still
uses the original cheb rule, including the final increment by one.
Skipping keys through X gives no change because their bound is W.
The residual and ceiling calculation is as in SearchProposal.

Replace only the proposal expressions, adding one import. For example
the last test still reads

```lean
theorem lev17 : lev 18447261662779191468 8 1492 (full 200 v15) (full 200 v16) v17 = true ∧ 7183 < (full 200 v17).length := by decide +kernel
```

Run `python3 -I -B generators/SearchDiffProposal2752.py` on the
implementation stack. The independent integer replay checks all
34,945 cells in 75 levels including 1,600 seeds against the decoder
on e5218de4e. Raw bytes go from 427,423 to 44,604 excluding the new
helper. Sorted filename, zero byte, contents, zero byte for each
output give SHA256
`a890b97af99e4a1230012bd180ce86f7617c544ec238b8ca21ac6a788031f844`.
The original kernel checks remain authoritative. No change to the
numeric bounds, no runtime credit, and no source credit until the
discounted allocation is reconciled and consumers are checked.
