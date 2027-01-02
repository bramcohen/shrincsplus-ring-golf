# R3o. Matching endpoint words and adaptive packet addresses

This supplies the machine representation step for
[ReaderOwnerInversion](ReaderOwnerInversion2752.md). Keep the hash fixed
throughout. For a machine triple X and endpoint x define Represents X x by

    X.lo + 2^64 X.mid + 2^128 X.hi = x.val

on unsigned limbs. This implies X.hi < 2. It also identifies the low
128 bits and the high bit, and implies uniqueness of the endpoint at a
fixed triple. For an answer a write r for its 64-bit limb at offset 128
reduced modulo 131. Unpack gives the low 64 bits, then the low 57 bits
of limb one plus (r mod 128) times 2^57, then floor(r/128).
Summing gives a mod 2^121 plus r times 2^121, exactly menuDec.
The all-zero triple represents zero.

## Ring inputs

For a word u less than 2^k, OR with the left shift of v by k adds
(v mod 2^(64-k)) times 2^k. This follows by division into the low k
bits and the remaining bits, with truncation at 64. Write B = 2^64.
Given X and Y representing x and y, the five packet limbs numbered 3
through 7 in order are

    (Y.lo mod 4) * 2^62
    floor(Y.lo/4) + (Y.mid mod 4) * 2^62
    floor(Y.mid/4) + Y.hi * 2^62 + (X.lo mod 2) * 2^63
    floor(X.lo/2) + (X.mid mod 2) * 2^63
    floor(X.mid/2) + X.hi * 2^63

In limb five the first two summands total less than 2^63 because
Y.hi < 2. Sum with weights B^3 through B^7. Adjacent remainders and
quotients recombine to give y.val times 2^254 plus x.val times 2^383.
The first three words are header, serial and zero. At position p the
header is 231 + 256 pos(p). At row r and site j take base
256 + j times 2^14 + r times 2^26. The first tag adds 7 times 256
and nonce times 2^32, the unary tag adds degree times 256. None
overflows 64 bits. These sums are exactly Ring.packet under packWords.

Assume f at each atom query is the prescribed answer a. For the first
absorb use the binary tag and the two operand representations. For
each of the seven remaining absorbs use the preceding representation
and the zero triple. Unpack after each query preserves the relation.
Unroll only the first projection of walk, so capture never affects this
argument. The result represents linkEnd applied to the binary answer.

## Tip and merge

The tip tag has two disjoint high bits at 40 and 41 and low constant
1280. Its second word combines pos(p) below bit 48 with the owner index
above it. The following four words encode the two low 128-bit limbs,
in left then right order. This is Root.packet. At a merge the labels
already have 128 bits, so both bits in the upper header vanish.
The residual header is 1536 plus the index at 16 and height at 28.
There is no owner shift in word one. The last two words are zero in
both layouts. This proves the two packet equalities at arbitrary legal
indices. The output label decoder is definitionally the physical
payload formula with 120 low bits.

Consequently the same atom readback applies at each adaptively selected
operand pair. It requires neither independent operands nor any change
to the fixed embedding after observing the hash.
