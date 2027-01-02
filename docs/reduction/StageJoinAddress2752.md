# CERT.3.2.6.C — lower join packet frame and operands

For an installed internal frame j, word zero has the
join kind in its low sixteen bits. The three constants
are 0x200, 0x1200 and 0x2200. Both remaining header
terms are shifted by at least sixteen bits, so they
do not affect this field. This separates a join
packet from either tip kind in its layer. The
separation uses only the header, not any reply.

Recover the offset inside the current depth from
bits 16 through 27, and the level from bits 28
through 32. If the root level for the layer is L,
the frame is 2^(L-level) plus that offset. The
installed position counter starts with origin one,
adds a binary depth by doubling the origin on its
next boundary, and decrements level there. At an
internal frame the origin is therefore exactly that
power of two and the offset is the frame number
minus the origin. Both fields fit their allotted
bits. As an independent integer check, this decoder
recovers every one of the 511, 991 and 511 valid
internal frame headers in the three layers. The
Lean statement can check that same finite range.
Frame zero is outside the claim.

Unpack words two through five of a matched packet.
They are the two ordered operands, with each
operand given by its low and high stored limbs.
Equality of two such queries therefore identifies
the internal frame and both ordered stored payloads.
For the deterministic replay use the logical
pairWord projection, which already equals the
physical packet words at MatchAt.

Packet equality does not imply equality of the two
operand ranks on arbitrary tapes: two slots can hold
the same stored payload. To infer rank equality,
apply injectivity of the rank-to-payload map on each
live child prefix after accounting for the earlier
twin event. Word equality plus distinct target
ordinals cannot itself rule out a repeated join
query. Establish that the cursor does not emit the
same ordered rank pair twice as a separate step.
