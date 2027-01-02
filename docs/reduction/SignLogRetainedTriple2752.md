# The selected leaf from the physical endpoint triple

Use the tipRead witness on layer l with index q, packet P formed by
tipPacket and endpoint array Y. For the selected row f require just
the three word equations per endpoint x at offsets 0,3,6 in I.triple f.
They say that the first two words are extracts 0 and 64 of x, and
the third equals word (PairWrite.high x). Write TripleAt I P for these
nine equalities.

    theorem Retained.tipOfTriple
        (read : r.tipRead l before I H)
        (triple : TripleAt I (tipPacket r.a r.wire (wireIndex l) (Y (wireIndex l)))) :
        r.tipAt Y (wireIndex l) = r.tipCell l

The tip header uses the leaf index of H.active by LowerFrames.leaf_index
and TipAt.tip. The low 16 bits hold 256 + 4096 times q. The row is
below 992, the nonce below 8 and the endpoint flags below 2, so
inserting them at offsets 16, 33, 40, 41 and 42 is exact addition.
Packet.mask_eq and input_head thus give equality of word 0. The
tree and six payload word equalities give the other words. Later
indices are zero on both sides.

HT0 uses the first reply. HT1 and HT2 execute a second query. Packet.header
gives the equality after clearing the high mask and adding 2048. Words
1 through 5 are the tree and four answer words and the rest are zero.
Evaluation of the bind therefore produces tipAnswerH for each layer.

By LeafAnswer.parts the low word is unchanged and the high word uses
the same two fields as Tip.high in reverse OR order. The gaps are 8,
9 and 9, leaving 56, 55 and 55 bits in the middle word. Concatenating
the two extracts recovers exactly the low 128 bits of the leaf node,
hence the tipRead value.
