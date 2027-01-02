# CERT.3.2.6.C — distinct query addresses of installed lower tips

Compare two tip packets within the same lower layer.
Let f be LowerFrames.leafIndex of the active frame
and r be the next occupied rank. On the installed tip
range f is below 1024. The rank has fewer than seven
bits; in fact every installed tip has capacity at
most eight.

The low 40 bits of word zero of the first query are

    kind(l, first) + 2^16 f + 2^33 r.

Here kind(l, first) is the installed constant 0x100,
0x1100 or 0x2100. Use LowerFrames.leaf_index to
rewrite the heap header. Its upper triple-limb terms
start at bits 40, 41 and 42, so their bitwise OR
does not change the low 40 bits. The leaf and rank
fields are disjoint and disjoint from the kind
constant. Thus their OR equals the displayed sum.

The second query masks away the high 24 bits and
adds 0x800, which changes the first kind constant
to the second one. No carry enters the index field
because the new kind is below 2^16. The leaf and
rank fields remain the same. The second query's
payload may be any first reply, as it is outside
word zero and cannot affect the extraction.

If two tip queries are equal, their unpacked first
words and therefore these low 40 bits are equal.
Reduction modulo 2^16 recovers the same first or
second kind. Division by 2^16 followed by reduction
modulo 2^17 recovers the leaf index, and division
by 2^33 recovers the rank. The calculations do not
require equal payload words in advance.

The leaf index is injective on the installed tip
range. HT0 and HT2 subtract 512. In HT1, frames
992 through 1023 map to 960 through 991, and frames
1024 through 1983 map to zero through 959. These
ranges are disjoint and the formula on each is
injective. Thus equality of tip queries implies
equality of frame, rank and first/second kind.
Combined with the distinct ordinal trail, this
separates the tip draws within one lower search.
Separation from joins and earlier signer reads
continues to need the corresponding packet-kind
and suffix arguments.
