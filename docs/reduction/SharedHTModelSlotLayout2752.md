# Locate the installed HT words in bottom-up model slots

The physical ordinal exchange keys a word by its installed frame,
rank and kind. The abstract upper model indexes its nondraw words by
`Fin T`. The model's slot order follows from its constructors.

* A single tip consists of a block of final words in rank order.
* A double tip consists of a block of scratch words in rank order
  followed by a block of final words in the same rank order.
  `doubleTip.ask` forms the second packet at rank (k) with the
  scratch value in the first block at rank (k).
* An internal join concatenates its left child slots, its right child
  slots and a block of final words in rank order. For a rank in
  that last block, `joinNode.ask` reads the corresponding
  alternating discovery from the completed child lists. It emits no
  packet if a child evaluation fails or that rank has no discovery.
* The root's nondraw model concatenates its left and right children
  and has no block of its own. Root offers come from the draw array.

In a subtree rooted at frame (j), label each block by (j), its
kind, and its installed width. The recursive label for a child uses
(2j) or (2j+1). `upgrade` changes the shape certificate only,
`square` and `charged` both use the ordinary join layout, and
`fixedStep` is the unchanged-cap case of `charged`. At the root
each side uses the corresponding kit built from `number`.

For a frame of width (N), label its block positions
(0,ldots,N-1). The model slot of a labelled rank is the sum of all
previous block widths plus the rank. Within one block this expression
is injective. Between two blocks the first block ends before the
second starts. Coverage follows by finding the first block whose end
exceeds the slot index. This arithmetic also applies to changes of
subtree offset. The proof that each installed output rank is present
uses the frame layout permutation and excludes the root. The
scratch rank proof uses the same argument restricted to tips of
the layers with two-hash tips.

For HT0 use widths (11800) at frames (2,3) and (2540) at frames
(4,ldots,7). Restrict these blocks to (10611) and (2430) when
projecting to the priced old arrays. For HT1 the short branch at
frame 31 remains in the right kit. In particular, the two sides
need not have the same actual slot count even when they share the
same upper bound in `sideShape`.

Expanding the installed schedule gives the following slot totals.
The scratch column is included in the two side totals.

| Layer | Left | Right | Total | Scratch |
|---|---:|---:|---:|---:|
| HT0 | 49,112 | 49,112 | 98,224 | 0 |
| HT1 | 52,968 | 51,528 | 104,496 | 2,976 |
| HT2 | 52,580 | 52,580 | 105,160 | 4,096 |

The count equality and the slot lookup do not yet identify any
dynamic packet. To prove that identity, apply the constructor's
`ask` equation to the slot determined by the block. At a tip,
use the installed header/rank lemma at the corresponding kind.
At a join, use the installed cursor's exact remaining discovery
order after identifying the completed child labels with the
realized prefixes. This separates the numerical slot correspondence
from the induction on physical requests.
