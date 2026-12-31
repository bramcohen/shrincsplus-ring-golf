# Reading quarter inputs from the actual query payload

## Approach

Only the initial quarter call consumes a pair loaded directly
from the row buffer. Its two endpoints in the owner model can
be read from the encoded query itself. This gives a load without
a separate limb bound on the buffer. The later unary calls,
the half pair and the tip operate on decoded replies, where
the limb argument in SignLogCapChildNamedPackets2752.md applies.

## Size check

The quarter packet has two header words. Its next word is zero
and the low 62 bits of the following word are zero. Thus payload
bits 254 through 511 are available, exactly twice 129 bits.
Let U be the packed number with both header words zero. It
is below 2^512 by packWords_toNat and the width of the packed
bit vector. It is divisible by 2^254 since the first possible
nonzero word is (Y0 mod 4) times 2^62 at offset 192, and all
higher words have offsets at least 256.

## Load and proof

For the pair at site j define the second endpoint as
floor(U / 2^254) modulo 2^129, and the first endpoint as
floor(U / 2^383). Both are below 2^129. The division algorithm
gives U = second times 2^254 plus first times 2^383.
The two header words contribute exactly their own values times
1 and 2^64 because the other words of packet ignore both.
Consequently the same payload works for each of the five nonces.
This derivation also works if the input triples have unrelated
unused bits. It agrees with the earlier representation when
both triples have their usual bounds, by uniqueness of quotient
and remainder.

Use the triples loaded at 0x44000+64j and 0x44020+64j, and
call the resulting total function on Fin 256 the load. Only
j < 4 times the width is used. These are exactly the even
and odd label indices 2j and 2j+1 of the row copy. Equality
of the three lanes at all live label indices transports this
load on every live site. For a family of searches take the
load of one reference search, using agreement only at those
sites. This gives one load for the entire family as soon as
the label equality is established. It makes no assumption
on the unused sites.
