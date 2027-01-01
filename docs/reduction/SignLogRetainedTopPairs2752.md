# Internal HT3 requests and matched children

Use a WalkCopy from r through return t to saved state d, with Loaded and
TopStart at r. Write P(j) = SaveTop.source t j, X(j) = packCell d (HT3.ptr j)
and B(j) = (extractWord32 (t.getMem (P(j)+24)) 0).toNat.
All assertions refer to these same states.

For every 2 ≤ j < 412, TopOrigin at P(j) must be the pair case.
The other two cases would require j = 512 or j ≥ 412. Obtain the
actual request v, its Record ending at t, and the retained child slots.
The recurrence for source gives P(2*j+i) = ptr (t[P(j)+16]) i for i = 0,1.
Record.left and Record.right give the two low 32-bit pointers. Their
original register values fit in 32 bits. Hence P(2*j) = v.x17 and
P(2*j+1) = v.x18, with no reordering.

The child slot equalities identify the two packed values at t with those
at v. By savedCell the values are exactly X(2*j) and X(2*j+1). The same
equalities transport the low halves of the tag words. Paired v therefore
implies B(2*j) = B(2*j+1). For j = 1 the identical tag conclusion follows
directly from Paired t and the first two clauses of source. No root record
is required.

RequestFields gives the row header H(j), TopStart gives tree zero, and
the packet is definitionally OwnerMatched.request v. Thus v, t and the
physical modulus witness give PairWriteAt hash H(j) 0 (X(2*j),X(2*j+1))
(X(j)). Finally recordTag and modulusAt give StoredTag (X(j))
(Frames.modulus (j/2)) (B(j)).

The same tag statement holds for 412 ≤ j < 824. A lazy tip's Saved
contains the post-parse Entry with the same destination. Its two value
words concatenate to PathMerge.parent of the actual reply, and its
low label is the specified residue. SlotEq transports both to t.
The special first tip is row 512 with parent modulus one. Loaded.readback
gives the numeric value of the concatenated words and tag zero. Apply
PathMerge.parent_value, toNat of the low 120-bit slice, and injectivity
of toNat. SlotEq again transports these words to t. In both cases savedCell
then identifies the packed output with X(j).
