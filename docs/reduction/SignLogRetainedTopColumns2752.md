# HT3 fields, columns and terminal triple from one physical output

Fix the accepted Retained r, KeptHead r, PaidKept x and TopRun x d a t.
Let f be x.p.2.2.2.val, lf the idealLeaf at f with the seed from x.sk
and Y = TopChain.ends lf. The required two outputs are

    ∀ v, DrawRead r 3 (r.pair 3) v → Columns x.h r.a r.wire 3 v Y
    TopTriple a f (tipPacket r.a r.wire 3 Y).

## Mark selection

For column j, Draw.readback bounds the digit by the width minus one.
By Top.width_eq this width is 42 for j = 0 and 43 otherwise.
The verifier start k is width minus one minus the digit. Thus k is
in range and width minus one minus k is the digit. At the HT2 callback
StageReturn.address applied with its own preserved memory identifies
the leaf word at 0x1100 with the drawn leaf, which is f by r.topIndex.
StageReturn.upperDigits identifies the digit. LeafMark.last is width
minus one, so Retained.read_eq reads exactly LeafMark.index f j k.
TopRun.marks and stored_iff give the node lf[j][k] at this index.
HT3Disclose.joined recovers its natural value in the revealed bytes.
KeptHead.revealedField puts these bytes in field 112+j.

For j < 21 the ordinary mark index is 110+j, hence the wire reads
field 2+(110+j) = 112+j. At j = 21 the index is 131 and PairsEnd.tip
uses lastTip, field 133. Its distinct radix has the same product
262 times 2^120 = 131 times 2^121. The field projection itself
preserves the exact natural value. No lookup outside Fin 131 is needed.

## Columns and export

Use TopChain.run with that k. Replace its start value by the field
and its remaining length by the digit. For j < 13 apply TopChain.plain.
For j = 13+i with i < 9 the width is 43, so k plus the digit is 42.
Apply TopChain.folded with the prior agreement from the same run.
In both addresses the tree number vanishes by KeptHead.topTreeZero
and the leaf is f. These are the two fields of Columns.

The triple in TopRun.output is Top.triple lf, so the three NodeAt
facts read endpoints Y 19, Y 20 and Y 21. Their bases are triples f
plus 0, 24 and 48 bytes. Within each, the words at offsets 0, 8 and
16 are the low limb, middle limb and high bit. Reassociate the two
additions to obtain topPart at indices 0 through 8. Since Leaf.first 3
is 19 this gives the required TopTriple for the same Y.

Take the four tables from KeptHead.tables Y. Rewrite the fourth by
its equality with Y to apply Columns and TopRun.firstWrite. Together
with TopRun.compared and TopRun.later this supplies all top and lower
fields of WriteTable, leaving only its owner rows and owner writes.
