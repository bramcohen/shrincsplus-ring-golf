# First hash after lower heap initialization

## Approach

Use the same 31-word packet block and the same wire query as
SignLowerPacket. Supply the revised initial frame and install the
packet block on a local image for the ordinary prefix.

## Estimate

There are thirty ordinary instructions before the hash. The query
contains the tip header with three shifted limbs, the saved index
and six data words. The hash adds one query to the leaf trace.
Input and output are confined to the interval [0x2000, 0x2060).

## Proof

Read the first tip's triple pointer, zero list length, packet registers
and header. The symbolic result writes the six data words and header
around the index already in place. Its last instruction is a hash, so
the ordinary part ends before it. Transfer this prefix and append the
one hash transition. The scan frame is disjoint from the packet.
