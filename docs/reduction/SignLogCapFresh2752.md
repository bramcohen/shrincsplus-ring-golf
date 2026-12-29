# First scan after a child returns

A completed draw returns at word 18 of the seek. Six instructions
recover the parent pointer, the two child addresses and the low bit
of the step. The next nine instructions compute the current record
and reach the indexed scan call on the first pass.

For comparison with a reload, use a reference state with x4 set to
the stored parent. The returning child must equal the draw selected
by that parent's step. Its sibling must be the opposite child. Under
these two conditions the same reload register and memory contract
holds, now with a fifteen-instruction stopped prefix. The check
verifies both child orientations and the executed slices.
