# Matching owner model calls to signer words

## Approach

For a fixed answer function on owner atoms, assume its values
are the replies of the execution hash to Atom.query for the same
place. Work at a search state with word 4320 equal to the place
position, the exact selector bytes and a fixed array of quarter
inputs. The array represents pairs of triples at 0x44000 + 64s
and 0x44020 + 64s for the sites s in use. Prove equality of
packets and values, then discharge Merges and Tips of
SignLogCapChildFixedTree2752.md. This is a statement about the
execution for one given load. It does not assert independence of
the load from replies.

## Size and limb check

Use B = 2^64. A triple (l,m,h) represents l + Bm + B²h with
h < 2. Quarter inputs need this bound on both triples. A reply
word a gives a low limb and 57 low bits of the next limb. With
r the third limb modulo 131, insert r modulo 128 above those
57 bits and take the high limb to be floor(r/128). Thus the
total is a modulo 2^121 plus r times 2^121, below 2^129.
This is menuDec. The merge and tip decoders instead retain
120 bits, giving labelDec definitionally. Consequently all the
inputs below fit their respective fields.

## Packet equations

Use query_word at indices 0 through 7, or combine the eight
positions as a base-B number. The first component of mkQuery
with length one is zero. Position P is less than 2^40.
For a merge with labels X and Y below 2^128, widening adds
zero high bits. The first two words are

    1536 + (j - 2^d) * 2^16 + (H-1-d) * 2^28, P.

The remaining words are the low and high limbs of X, then of
Y, then two zeroes. With the heap offset and height equations
this is Wire.upper at the merge channel. For a tip at owner o,
the first word is 1280 plus the high bits of X and Y at bits
40 and 41. The second is P plus o times 2^48. All other words
are the same as above for the lower 128 bits. In both cases the
nonzero summands in each OR have disjoint bit positions.

For a ring call the first word is 231 + 256P. Write s for the
site, r for the row, i for the degree and n for the nonce.
The second word is

    256*(i+1) + s*2^14 + r*2^26 + n*2^32.

At the quarter site s = 4o+2b+e and r = 1. At the half site
s = 2o+b and r = 0. In both cases the starting pair has i=7
and successive unary calls have i from 6 to 0 with n=0.
The half starting nonce is zero. Word two is zero. Starting
at word three the remaining integer is Y*2^62 + X*2^191.
Indeed the five words in increasing order are

    (Y0 mod 4)*2^62
    floor(Y0/4) + (Y1 mod 4)*2^62
    floor(Y1/4) + Y2*2^62 + (X0 mod 2)*2^63
    floor(X0/2) + (X1 mod 2)*2^63
    floor(X1/2) + X2*2^63

where the subscripts denote limbs. The fields within each word
are disjoint. Multiplying by the five powers of B and adding
cancels the quotients with their remainders. Restoring the
offset of three words places Y at bit 254 and X at bit 383,
which is Wire.Ring.packet. Both fit since 383+129=512.

## Composition

First apply the packet equality for a starting pair. Induct on
the number of remaining calls in walk, using the current endpoint
and the zero triple. The first projection of the recursive result
ignores the saved degree. At seven calls this equals links at the
corresponding site. For the quarter pair, use the two represented
input endpoints and the selector nonce below five. For the half
pair, the indices selected from P(25) at the requested half
index are below five. Apply the quarter result to each side,
then the half walk. Finally at a live tip index the two selected
half indices are less than the half length. Apply the tip packet
equation and shrink_widen. The indexed successful evaluation
proved in SignLogCapChildTipSelectors2752.md identifies that
result with the requested list element. All indices are bounded
by the same height and the merge equation holds for every label
pair. Thus OwnerEntry.ofFixed supplies the execution from these
load and reply agreements.
