# Plain lower rounds on the selected path

Let q be ChainDigit.Address with layer = LowerLeaf.layer l, tree =
tree.toNat, leaf = f and digit = d. At each mark require x30 = word q.low,
memory 0x2008 = tree, and all four words in pads zero. At chain entry
x4 = word f, x9 = word d and memory 0x2008 = tree suffice. PacketExit
preserves the tree, zeros the pads and computes x30. For f < 4096 and
d < chains l ≤ 22 the disjoint fields are layer in bits 12–15, f in
16–27 and d in 28–32, exactly q.low. This calculation applies also to
the folding columns.

For d < plain l, use turn_spec at k < rounds l. The plain branch of Fed
preserves all three live registers and the pads. AtMark supplies x29=k.
In the first packet word x30 uses fewer than 33 bits, k < 128 occupies
bits 33–39, and x15 is the high bit from Represents.parts. The resulting
word is q.words k X 0. Words 1,2,3 are the tree, low and middle limbs,
and 4–7 vanish. Thus query_eq identifies the entire one-block call.
FoldRound.result is definitionally ChainDigit.advance. The frame in
turn_spec preserves x30 and the tree and returns the zero pads.
This proves the plain MarkLaw for F k X = advance (h (q.query k X)).

By induction on n, SuffixRun F k n X Z implies PlainRun h q k n X Z
with the same base and step. Applied at the saved k with n = rounds l − k,
this identifies every plain suffix, including k = rounds l. The wire still
has to select the cell at the draw's start index with exactly that n.
