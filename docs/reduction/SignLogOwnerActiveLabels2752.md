# Active owner inputs from the physical copy

Use h for a Height, d = h.value.toNat and C = h.count = 2^d. The
installed heap uses exactly C owners. Requiring valid physical labels
for all 64 owners from the row copy alone would be too strong. For
d = 4 the loop writes 128 labels, ending before 0x45000. The first
triple for owner 16 starts there. A preexisting high word 2 at
0x45010 is outside the written band and cannot represent a 129-bit
endpoint. This example concerns the copy contract alone.

## Source labels fit

For a CopiedLog f d s u with the installed caps at s we have Ordinary
s a, RowInput d 45 a and DescentLog f d 44 a x, then the copy from x.
The metadata pad at 4112 is zero and degree a 2 is the schedule cap
at 2, below 64. Induct down a nonempty DescentLog of length k+1,
carrying the pad equality, degree bound and RowInput at k+2. The
frame preserves both words. The current RowResult gives radix 131
and transports the other RowInput facts to the next row.

At length one the row is 2. Use Line.cells with the same degree
bound, pad and ColumnInput from setup. The guard is zero because
2 differs from 45. Each of the width d 2 cells is the ordinary
chain of a decoded binary answer with radix 131, by Computed.parent.
RootWords.decode_fit and ordinary_fit show that its high word is
less than two. The finish preserves these labels. Since d ≤ 6,
width d 2 = min (2^(d+3)) 2049 = 8*C.

## Freeze the model

At clear u define the j-th input for j : Fin 256 by reading the nodes
at Row2.dst .labels (2*j) and Row2.dst .labels (2*j+1). Use their
RootWords.amount modulo 2^129 as endpoints. This makes the array
total even on unused slots. The load equation is required only when
o < C, for j = 4*o + 2*b + e with b,e < 2. In that case 2*j+1 < 8*C.
For any KeptCopy u t, copiedLabel identifies both nodes at t with
the row-2 sources. At u use the identity copy, so the nodes at u and
t agree. The amounts are below 2^129 by amount_lt, and reduction
does nothing. The addresses are MenuMiss.row o b e and that word
plus 32, by distributing 32 over 2*j and 2*j+1.

Factor LoadsAt into individual LoadAt predicates at owner o. Supply
only LoadAt at that o through quarterRep, halfRep and selectedRep.
Access carries the height and the family of such proofs for o < C.
The physical leaf uses the bound already in Access.leaf. For
TipUnique at heap node j with C ≤ j < 2*C, use o = j-C < C. The
internal merges use no input slot. Thus the transfer through both
subtrees and the root holds with this weaker family. The old isolated
start still supplies all slots and hence supplies the restricted
family by ignoring its bound argument. The selected inputs depend
only on the common clear endpoint of SignLogOwnerDeepReplay2752.
