# From the selected scan through the three lower rows

A request keeps the original scan, selected place and decoded state.
The failure path needs the third bitmap address at HT2, the second
bitmap address and mask at HT1, and the packed position at HT0.
`lower_back` supplies these from the moved saved frame and the
decoded fields. The log and retry branches then use the existing
54-cycle common exit.

On a hit the path, reveal and advance have a combined ceiling of
699 times depth plus 688, reveal cycles and advance cost. HT2 uses
6,850 cycles. HT1 uses at most 7,388 and HT0 uses 6,705. The hit
already includes the four instructions from the reveal boundary to
the next request, or the single jump into ring at HT0.

`ht1_row` and `ht0_row` each use the row allowance minus 3,082,492
before the return, then spend at most 7,388 of that remainder.
`lower_rows` packages these with HT2 into `Rows` conditional on
the initial launch, the three search runs and the owner row from
`AtRing`. Run `scripts/SignLogCapLowerRows2752.py` for the arithmetic.
