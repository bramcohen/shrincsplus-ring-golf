# Isolated lower starts at the common builder

For HT1 and HT0, the exact entry lemma is as follows. Given
Entry x d w l y u s, l ≠ ht2, f : Hash, and z equal to baseAt x.p l
or chosenAt x.p l, let m = start x.v z y l. There is a state b with

    Prefix image f (stop l) m b 4 ∧ TracePrefix f (stop l) m b 4 []
    b.pc = treePC l, b.x1 = resultPC l, b.x2 = 0x18d0
    b.x11 = s.x11, seedWords b = seedWords s
    b[0x18f8] = 0, ∀ q ≠ 0x18f8, b[q] = m[q].

## Synthetic digest and coordinate suffix

The isolated pay uses the zero-extended first coordinate as its
answer. A successful digest pick is unnecessary. Its low 64 bits
masked by 511 equal the first coordinate since that coordinate is
below 512. The saved and paid states keep the word at 4160.
In the attached argument for decoded_body use this equality in place
of first_word. The remaining three arguments are already the supplied
coordinates by pay_args. This gives Stores.Decoded at the normalized
decode. In particular the full position is Keys.pos z by packed_pos.

For any two positions with equal suffix beginning at the layer, shifting
right by shift l gives the same tree word. For HT1 divide by 2^19 and
discard a remainder less than 512 times 1024. For HT0 divide by 2^9
and discard the first coordinate. For HT2 divide by 2^28 and discard
a remainder less than 512 times 1024 times 512. Both baseAt and
chosenAt keep the required suffix. The physical tree index equals
the shifted position by Request.treeIndex, Request.fields and
Request.coords. The isolated installation preserves 4320 by install_low.

## Seed and call

Use the two low words 16 and 24. Their values at s agree with x.old
by Request.extra, then with x.entry by ScanAt.carry.seed. The normalized
pay keeps both words, as does attached_frame' through the decoder,
and install_low through installation. OwnerStartup.seed identifies
the reads in x.v with the very same entry.

For HT1 take Attached.advance from afterReveal HT2. For HT0 take it
from afterReveal HT1. Both starts have x2 = 0x18d0. The four ordinary
instructions store zero in the refusal word, load the packed position,
shift and call. Use the reveal window for the stopped prefix, with
PathWindow.avoid on the interior. Transport those steps by Direct.transport.
The first four calls form an empty list by the ordinary-step equation
and calls_split then gives TracePrefix at exactly the prefix endpoint.
The memory projection of advance keeps the seed. Applying builders
to s and b at the common hash f gives the same permitted list and
the same triple source table through their respective resumes.
Prepending the four steps contributes zero queries and four cycles
only on the isolated side. The HT2 case still needs its separate top
walk and is excluded from the four-step lemma.
