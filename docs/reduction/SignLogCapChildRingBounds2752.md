# Ring fields at the normalized owner seek

## Approach

Recover the bounds on the three words of each marked record from
the actual reply operations in the charged ring run. Use the serial
witnesses of SignLogRingComparison2752.md, with a stronger digit bound
at row 45. Work with one run and arbitrary initial contents of the
record slots. Keep both the charge and the copy input, so the values
come from the same execution as the seek.

## Size check

A sibling has capacity 131 times 2^121 and the guard has capacity
135 times 2^121. The seed is below 2^128, hence below either bound.
In each pair or link, let r be the third reply word modulo the current
radix. The low limb is arbitrary. The middle limb retains 57 bits
and gets the low seven bits of r above them. The high limb is r
shifted right seven bits. Their concatenation is

    low + 2^64 * (mid mod 2^57) + 2^121 * r.

Thus the strict bound is radix times 2^121. At row 45 the seed sets
the radix to 135, and the first link uses 135 and resets it to 131.
All later links use 131. The first link has serial index 34. The
sibling digit is at most 13, as proved for component 5 in the final
group of the decoder before weakening to 35 in end_bound. Thus a
sibling cannot receive this wider link value. The guard permits it.
In every lower row the incoming radix is already 131, the pair
retains it, and every link resets it to 131.

## Decoder and coverage

Keep the second component of Alphabet.guardOK when extracting
byte 5 at address 5160. The final group evaluation in seq_limit
gives this byte directly by four_nat. Substitute in decoder_limit
for index 45 and carry the result through the three low installation
writes. Metadata reads the digit from 5120 + 45. Use its saved
item equation and read_digits to obtain the byte in position 6
of the row 45 word. As for the ordinary limits, use loaded field
constants and the launch state high frame. Keep the usual InRange
witnesses for the sibling columns, their digits and the guard.

## Loop proof

Use one record at 8192 and records at 8224 + 32j for j from 2 to
45. Distinct records are at least 32 bytes apart. The three lanes
of one record have offsets 0, 8 and 16. A mark either replaces all
three lanes of its destination or leaves them all alone. Applying
the conditional memory equation of Marked shows that any old bound
is preserved if a matching write has a bounded value, and a hit
establishes the bound regardless of the old lanes.

At PC 193 use serial base B = i times 2^14 + j times 2^26 + 256
and remaining index n, so the current serial is B + 256n.
Carry the guard bound, the sibling bound conditional on equality
with x29, and the radix. In row 45 allow radix 135 only at n = 35,
otherwise require 131. A turn preserves the returned registers,
with the two conditional writes just described. When n is positive
a link decrements it. In the one exceptional transition from 35
to 34, equality with the sibling serial would give

    64i + 34 = 64i' + digit.

The serial expressions fit in 64 bits for all columns and rows.
Reduction modulo 64 contradicts digit at most 13. All other links
immediately satisfy both bounds. At zero the radix is 131.
Induct down to zero to preserve every established record bound
and establish the bound for every hit along the way.

At the head of a column use seed for row 45 and pair otherwise.
The packet operations only change words below the record range.
The column save writes the separate buffer above the records and
retains the radix. Induct over columns, keeping the established
bounds and inserting a new bound whenever a witness column is
reached. Positive width gives the final radix. Row setup and swap
do not change these records. The row tag equations and InRange
give the sibling witness for every row and the guard witness at
row 45. The metadata words survive by Frame. Induct downward from
45 through 2. Reuse the exact per-column charge, one_row and
blocks_price to retain the same stopped-prefix estimate.

## Copy and seek

The sibling source at index i is the slot of row i+2. Use
OwnerFinish.mark_capacity at index 2+i for its layout bound and
the guard layout at 1. The resulting CopyBounds and Row2.Output
give copiedFields. Apply dispatchFields to this same copy output
and the selected menu. Keep RingFields alongside the bank frame
in the prefix argument for OwnerEntry.prepare.
