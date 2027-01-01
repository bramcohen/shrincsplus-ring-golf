# Preserve the chosen pair in Carry

The old StoredRoot s mark forgets the identity of its existential
pair. For instance both the all-zero pair and the pair with both
children equal to 2^19 * 5 * 75723 have the zero mark and small
quotients, but the latter quotients are 1. Thus the mark cannot
recover the stored fields.

Use StoredRoot tree s mark instead. Keep the same witness p and
the same Stored and quotient bounds. Strengthen the first relation
to the conjunction of mark = TopTokens.mark p and chosenPair tree = p.
The outer existential and the remaining fields do not change.

* The selected-counts construction stores chosenPair tree, so take
  that pair, using Chosen.selected for the mark relation.
* In the indexed construction keep Returned.pair alongside the
  boot frame in BootPaths. It supplies the equality at front.
  In the banked, floor, and physical boot applications on the
  integration branch the witnesses are the same. Use ret.pair
  for a returned root and reflexivity for chosenPair tree.
* StoredRoot.transfer keeps the entire conjunction verbatim.
  The proof only transports the six stored words. Its two uses
  in the seed frame and Carry.of_counts thus propagate the fixed
  pair through every ready, skipped and paid retry. The first
  scan constructors take the strengthened relation.
* For x : Paid use x.scan.carry.stored. Compare the witness with
  x.returned.pair via the same chosenPair x.tree. Substitution gives
  RootWordsAt x.roots x.old with no independent frame hypothesis.
  The terminal check in CreationTable.joined now uses this theorem.

The replacement affects the type of StoredRoot and the boot
constructors. No instruction, counter or bound changes.
