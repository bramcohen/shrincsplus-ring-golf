# Ordinary ring rows through the first seek

Source audit for 8.3.2.3.1–7 at `c3cdfcf8ec826009a526e1e7cbcbb7ba11e20ad9`
on bramcohen/w12-ring-rows. In the table each suffix names
`src/SignLogRingRead<Suffix>2752.lean` at that revision. Each
entry records written Lean under the indicated inputs. No new
validation or unconditional producer is claimed.

| End of ID | Source | Evidence |
|---|---|---|
| 1 | Route, Boundary | active, other, childOrder, activeBase, peerBase |
| 2 | Step, Series | target.tag_unique, Series.succ, tagDown |
| 3 | Line, Buffers | serial_ne, PrefixCells.step, Line.cells, ColumnWay.preserve |
| 4 | Boundary, Descent | guardResult, LayerAt.advance at j = 44, top, Mate.ordered |
| 5 | Boundary, Descent | LayerAt.parent and the strict branch of LayerAt.advance, Cut.step |
| 6 | Run | run, replay |
| 7 | Clear, Copy, Result, Seek | clearLogged, copiedLabel, fromLog, Recorded.rows, firstSeeksWithRows |

## Checks on the induction

For direction zero the active column is the left child, and for
direction one it is the right child. Use the two explicit remainders
in Route. Numerically sorting the reduced pair would be wrong.
For instance at column 1024 the ordered children are 2048 and 0.
The tag of the last serial index in a column is 256 less than the
first in the next. The maximum through row 45 is 3053469696,
strictly below the word modulus. Thus distinct such columns
cannot alias by wrapping. Stability of the target test still needs
the preserved fields in PrefixCells.test. Tag separation alone
says nothing about writes to other addresses.

In Run the invariant returns both the initial Surface and an
implication carrying Before from the initial labels to the final
row-2 labels. In the step case first obtain the next input and
move Params through the frame. Apply the induction hypothesis to
the remaining descent with that input and the final Surface. Its
first projection supplies the intermediate Surface needed by
LayerAt.advance. Compose the resulting implication with the second
projection. At length 44 the initial Before follows by eliminating
45 < 45. The guard calculation occurs in advance at equality,
not in the vacuous initial implication.

At the boundary, copiedLabel uses m < 8 × 2^d and d ≤ 6. The
maximum index is 511. The source proof checks the address of each
lane before applying KeptCopy. In the context of Seek the exact
conclusion is

```lean
theorem firstSeeksWithRows (launch : Launch x d w) (ready : nextReady x d w .ht0 y u) :
    ∃ s a b, Front x d w y u s a b ∧ OrdinaryRows x a
```

Both conjuncts use the same first seek from firstSeeksLogged.
Apply fromLog to that Front, launch and stored log, then
Recorded.rows. This leaves the producer of launch and ready in
8.3.1 unchanged.
