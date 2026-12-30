# Count tables through lower success exits

A count cell lies in [0x10000, 0x40000), within the retained address
region of a successful handoff. Thus the handoff frame implies
`allCounts.preserve`. No equality of the rest of memory is required.
The boundary predicates `Enter` and `Leave` keep the count table at the
same request or ring entry as the selected scan.

`CountedSupply` asks for the report, memory preservation, count table
and fixed segment at one result state. The successful exit then
transports the table to the next request or ring. A failed exit uses
the existing retry cut. This result only propagates tables within a
paid visit. The next visit still needs a launch proof giving its
initial count table.

The HT2 allowance remains 3,075,642 cycles for launch and 6,850 for
exit. The HT1 and HT0 exits allow 7,388 and 6,705. The arithmetic
check is in `scripts/SignLogCapCountRows2752.py`.
