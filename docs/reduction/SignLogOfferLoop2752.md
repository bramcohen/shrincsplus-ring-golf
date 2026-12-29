# Repeated lower offers

## Approach

Split the row at actual offer or miss labels. Let the search invariant
carry its own remaining blocks and ordinary cycles. Charge the callback
to the 32-bit offer count and the refusal counter at 0x18f8.

## Estimate

For a search with allowances B and O, M positive remaining offers and
a refusal count f below 14, allow B + M blocks and
O + 206 M + 65536 (14 − f) ordinary cycles. A separate instruction
bound B + O + 12244 M is enough to run the stopped interpreter. At
the largest of the three lower M values even this looser instruction
bound fits the 2^36 fuel ceiling with ample room for the path.

## Proof

Induct on M. A completed offer or immediate miss uses at most one
block and receives a final draw allowance. A retry returns with x10
equal to 0x2000, excluding every completed exit with status 0, 1 or
4 in x10. The resume arm therefore has decision zero. If drawn, the
screen failed and the incremented refusal count is strictly below
14. The old count was below 14, so the increment cannot wrap. This
pays exactly one draw allowance. Otherwise the counter stays fixed
and the ordinary bound has no draw charge. Every resume has a nonzero
count and consumes exactly one slot. The intervening search preserves
both counters. Concatenate the stopped prefixes, exact lists of queries
and fixed-hash segments at the same states. Transitivity of the memory
frame transfers the terminal report back to the initial state.

## Search ceilings

Let c be the common capacity of the first two records, C the sum of all
record capacities from index 2, and P the sum of the squares over even
indices from 2. Each even index has a sibling of the same capacity.
The remaining search budget is 2C blocks and
11(P − c²) + 5120c + 764C ordinary cycles. The formula reserves
the indexed root children separately. Use the actual offer count M
from the port setup. Direct substitution gives the following totals,
including the full draw reserve.

| Layer | C | P | M | Blocks | Ordinary |
|---|---:|---:|---:|---:|---:|
| HT2 | 101064 | 144058636 | 1328199 | 1530327 | 664545366 |
| HT1 | 101520 | 108655362 | 1090041 | 1293081 | 600436712 |
| HT0 | 98224 | 162441248 | 1100000 | 1296448 | 618190368 |

The search interface includes initialization costs within its two
allowances. It takes the builder output and returns both a fixed-hash
segment and the report for the same state. The builder itself and
the transfer following the report are charged separately.

## Capped image

The ten port instructions precede a setup allowance of
403 + 74 times the frame count, followed by the first descent.
The 403 includes clearing both head arrays. The definition of
`Offers.Seek` includes these charges and 40 cycles for port setup
inside the ordinary search allowance.

`Offers.search_run` produces `LogCap.SearchRun` from the request,
count table and `Seek` after each builder output. The stronger
`counted_report` retains the count table at the report. For HT1 and HT0,
`counted_reveal` also includes the [four entry instructions](SignLogHeadRequest2752.md).
The invariant for `Search` and its initialization remain premises.
