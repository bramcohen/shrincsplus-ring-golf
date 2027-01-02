# Successors in the reader schedule

Use the packet classifier and the verifier's wire constructors. For an
answer a, define step q a by the following exhaustive table.

| Class of q | Result |
| --- | --- |
| htLeafFirst l t n | some (leafNext l t n a) |
| pkMerge | some (repeatQ 0 a) |
| pkRepeat0 | some (repeatQ 1 a) |
| all other classes | none |

Here leafNext has the same layout as Packet.again with header
256 + 4096 l + 65536 n + 2048 and tree word ofNat 64 t. The classifier
lemmas for input, merge and repeat prove the three successor equations.
On an actual leaf the tree converts to Nat and back exactly. The classes
of the leaf calls differ. The three public key classes are pairwise
distinct, so distinct packet stages use distinct queries even on equal
answers. The final calls have no successor.

Define unpack r by reading words 2 through 5, in little-endian order.
For either repeat constructor and for leafNext, query_word gives the
four consecutive 64-bit slices of a. With B = 2^64, slice i is
floor(a / B^i) mod B. Weighting by B^i and summing telescopes to
a - B^4 floor(a / B^4) = a since a < B^4.
Thus step q a = some r implies unpack r = a for every q, including
when no well-formedness proof is available for q. Converting between
BitVec and Fin gives PacketRule.decode with recover q r = (unpack r).toFin.
The prescribed table is a separate parameter.
