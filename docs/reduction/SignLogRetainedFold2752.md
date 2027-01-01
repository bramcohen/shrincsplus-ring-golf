# Fold law at the selected lower marks

Fix i : Fin 9, d = LowerLeaf.plain l + i.val, R = rounds l, and Y
the endpoint table. The invariant at a mark keeps the same low header
and tree as the plain law. Instead of zero pads it requires EndRead
for each column strictly below d. At setup PacketExit.frame preserves
these cells. At each turn turn_spec preserves all nine-word-range
operands because every endpoint word used lies in [0x6000,0x6210).

## Operand identity

At k < R write p = schedule i (R-1-k), j = firstIndex l i.val k.
LowerFold.slot is p by the definitions and Fin.ofNat 9 i.val = i.
The layer widths have R=53,42,53 respectively. For the even rows
Fold.left is 2p and padding is false. For the odd row it is 2p through
p=6 and 2p−1 thereafter. LowerFold.selected makes the padding condition
p<7 and 13≤2p+1, exactly p=6. These are PairWrite.used and padding.
Thus the pair is (Y j, if padded then zero else Y (j+1)).
Fed.foldCase supplies j<d and j+1<d whenever not padded.

Read the low and middle words using Folded, adding 24 to reach the next
endpoint for a real right child. With padding the two words are zero.
The header mask in x15 is the OR of the live high bit, the left high bit
shifted by one and the right high bit shifted by two. These are bits by
EndRead and Represents.parts. The eight Boolean cases give the word of
their weighted sum, also when the right child is zero.

## Packet and suffix

Apply liveHeader with the combined mask. Its shift by 40 gives exactly
the FoldRound header because the mask is below 8 and k<128. The other
seven words are tree, live low and middle, then the two operand pairs.
Hence query_eq gives Absorb.query at k with remaining depth R-1-k.
The result is FoldRound.result, proving the law with F k X defined by
this query and the fixed Y. If k+n=R, SuffixRun F k n X Z implies Filled
at k,n by induction on n. At a successor n'+1 the schedule index R-1-k
is n' and (k+1)+n'=R. Base n=0 is equality.
