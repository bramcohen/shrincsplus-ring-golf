# Shared payment rows

The measured 80971278e9 baseline after declaration shaking has 146,057
bytes in the 24 SharedCheck modules and 92,115 bytes in SharedRows.
Counting emitted S2 member bodies as in PairedLowProfileSeeds2752 gives
130,103 and 63,080 bytes respectively. I estimate a 60,000 byte saving
from removing the repeated ceilings and moving payment construction into
the check modules. The three HighSourceEncoded modules already use
ShrinkRolling2752.ledger under eval% and contribute 117,085 measured
member bytes from 167,037 shaken bytes.

## Argument

For each key (j,k,n) keep i = n − 1, the three factors u,h,z, the
rational numerator and denominator, and ticks unchanged. Take cap from
the existing plan theorem boundN, whose last index is ceilingN. Check
packedReceipt at that same cap by kernel reduction. A single conjunction
checks 12 ≤ j.val and 4096 ≤ u,h,z. Its projections and the receipt
and plan proofs are exactly the six arguments of sharedCharge. Pair
the resulting inequality with j,k,i,ticks to obtain SharedCharge. The
match on keys still selects that charge. The completeness test and
total run unchanged. No proof depends on Python or on a table equality.

## Input provenance

I recovered the eleven columns from the old checks and the plan indices
in SharedRows at f4297b455b. Read each price theorem's ten decimal
arguments, increment its third argument and insert the plan load from
the corresponding ShareR…K…N… bound immediately after it. The original
generator reproduced all 25 SHA256 entries. Measured by summing the last
column over all 447 distinct keys, the tick total is 89,609,654.

## Regression and scope

I parsed the regenerated checkedPayment calls and the imported plan
factors and ceilings independently. All eleven columns matched for
each of the 447 rows. The 25 emitted files measured 238,205 bytes
before and 151,836 after, by summing file sizes. SharedCharge grew
by 466 bytes, giving a measured net source saving of 85,903 bytes.
I regenerated into a second directory and checked all 25 SHA256 hashes.
The build plan resolves SharedRows. Kernel verification remains open.

For the separate HighSourceEncoded tables on 80971278e9 I decoded every
row according to ShrinkRolling2752.row. The measured 10,759 entries
occupy 668,093 bits at the declared field widths, including leading
zeros. Every nonzero mantissa is odd, and all zero mantissas have zero
shift. An experimental field count uses one presence bit, then for
nonzero entries one width bit, the mantissa without its low bit and
one selector bit followed by the cheaper of an eight-bit shift and
Elias gamma of 1 + 2|d| + [d < 0], where d is the change from the
previous shift, starting at zero per row. The measured field count
is 618,486 bits. At log2(85) bits per character the estimated gain
is about 7,740 bytes before decoder overhead. I left these already
encoded tables unchanged. They are absent from this main revision.
