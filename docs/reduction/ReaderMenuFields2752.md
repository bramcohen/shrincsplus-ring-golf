# Reading the two menu marks and nonce on the retained wire

Let r be the retained execution at offer state s. Define T to be
OwnerCodec.tip on x.rowIndex and the observed path at profile x.p.
It sets x17 to the selected owner cell and preserves all memory.
Write P b for Row.half.child s (T.getReg .x17) b. For the first two
route bits i and j use the booleans I and J testing equality to one.
Write Q b for Row.quarter.child s (P I) b. Assume the bytes at
0x1444 and 0x144c have natural values i and j. These are supplied
by OrdinaryRows.read. The opening selectors in T then equal I and J
by injectivity of the byte value, so its half is P I and its quarter
is Q J.

Put D = RingWalk.fields r.a r.wire. Then

    D.mark 0 = nodeOf (load s (P (!I) + 24))
    D.mark 1 = nodeOf (load s (Q (!J) + 24))
    r.wire.ringNonce.val = (s.getWord32 (Q J + 48)).toNat

Indeed r.idx changes the observed profile in fieldAt to profile x.p.
At indices 2, 3 and 138 the winning override interval [48,69) is
disjoint. OwnerCodec.replacement returns the two opposite records
and the selected nonce respectively. Use markField at indices 0 and
1 and markLoad to identify the verifier nodes. The third replacement
is a 192-bit concatenation with the zero-extended selected word in
its low 64 bits. Its whole natural value equals the wire nonce by
construction of the retained head. Taking both sides modulo 2^64
leaves the nonce unchanged since it is below five. The high words
therefore need no independent padding hypothesis.

For a selected owner cell at aligned address b with b+32 ≤ 0x800000,
the ordered pair (P false,P true) equals Lower.children s (w b).
Both projections follow from Live.halves at offset 16, which reads
the low and high halves of the word stored there. Thus the two
selector functions use exactly the pointers in the retained tip.
