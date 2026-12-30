# Boot order and owner path span after the HT3 return

## Approach

Keep the top tree contribution separate. In addition to TopReturn
require its path to stop at neither 0x11cc nor 0x1238 before the
return at 0x1010, its common queries and its frame on the owner path
buffer [0x70010, 0x710e0), including the last word of triple 0 and triples 69 through 143. Chosen alone does not include that buffer.
Account explicitly for all instructions outside HT3.

## Estimate

Four entry words precede HT3 and one taken branch follows it. The
destination 0x1018 starts at most 51860 instructions of copy, token and
count processing, followed by 3589 ordinary instructions narrowing
the tables. The seed costs 19 ordinary steps, one query and ten more
steps to 0x11cc. The existing scan suffix has 28 steps. This totals
at most 55512 steps outside the top tree.

## Proof

The prefix through the seed call uses the 99 words from 0x1018
through 0x11a0 and 65 words in two helpers from 0x1460 through 0x1560.
The only writes to the return register are the four calls to those
helpers. Track the return address only while in helper code. This
excludes both stops until the seed result. Check the ten words
following the hash separately, ending exactly at the first stop.
Counters preserve memory from 0x58000 up. Narrowing, seed and scan
preserve memory from 163440, 0x18f0 and 4160 respectively. Thus the
whole interval survives, including the suffix starting at 0x70d80.
The ordinary transitions preserve the prefix trace and the seed
is a common query. Compose the frame from the returned state through
the counters, narrowing, seed and first scan. The result is a span
on the actual normalized startup state.
