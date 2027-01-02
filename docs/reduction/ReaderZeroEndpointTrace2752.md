# Locating the final folded step in the zero-answer walk

Fix the zero hash. For any starting node `x` and remaining turn count
`m`, evaluation of `chainL l n f c ends st m x` gives
`x :: List.replicate m 0`. Induct on `m`. The empty chain returns
the singleton. In the successor case the hash answer projects to
node zero, the tail uses the induction hypothesis at that node,
and the returned value prepends `x`. In particular the last node
of a positive-length chain is zero. This proof is independent of
the address, coefficients and earlier chain ends.

The trace of a chain with starting node zero contains
`stepL l n f c (st + k) ends 0` for each `k < m). Induct on the
offset. For offset zero the query is at the head. For a positive
offset remove the first hash and use the tail; the next node is
still zero. For an arbitrary starting node and `0 < k < m`,
the same argument removes the first hash before applying the
zero-start result.

In `chainsLs`, maintain the invariant that every node in the
prefix `ends` is zero. The skipped chain has a positive length
because every supported width exceeds one. Its terminal node is
zero by the evaluation lemma, so the invariant survives appending
it. At digit `c = 18 + l % 2 + j.val` stop skipping. Since
`0 < stop l < widthL l c - 1`, its trace contains the query

```lean
stepL l n i.val (18 + l % 2 + j.val) (stop l) ends 0
```

for some `ends` all of whose entries are zero. The actual
coefficient list is arbitrary in the induction. Lift this
membership through the selected leaf of `walkL`, the selected
tree of `treeSeq`, and the selected layer of `allTrees`.
Each skipped call uses the continuation evaluated under the zero
hash, by `queryList_bind`; no replacement of its output is
needed.

To identify the displayed query with `q_end`, the digit is in the
folded range. Every lookup by `Fold.fromList` gives zero from the
invariant or the default, and the padding branch is zero as well.
Thus `pairL` is the zero pair. The three zero operands give a zero
high-bit mask. Comparing the eight packed words of `wireFold`
with those of `ChainDigit.Address.query` then gives `q_end`.
This last encoding calculation is independent of the traversal
and can be checked as a separate equality. The occurrence half
of the source can therefore expose the displayed `stepL` with
the zero-prefix witness before that encoding lemma is available.
