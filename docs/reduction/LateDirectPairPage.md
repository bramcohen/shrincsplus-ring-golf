# One address for both incoming flags

## Approach

Use the [degree-six replay](LateDirectSix.md) and keep both incoming
charges in one 38-bit slot. Erase the incoming flag before applying
the shared [normalization](LateDirectInterleave.md). Store one run
of consecutive ranks for each group in each page. Group by the
recent count x at age one and by 11+x at later ages. Within each
group place earlier loads first. This puts queries with common
continuations together.
An unused half of a slot is zero.

## Estimate

Run `python3 -I -B docs/reduction/scripts/late_direct_pair_page.py`.
The [check](scripts/late_direct_pair_page.py) packs each page and
requires exact dictionary equality after decoding. This measures
the fine slots only. Pool charges use a separate dense array.
There are 2,690 keys and 173,727 paired slots for 293,966 nonzero
charges. The packed fine payload including headers and directory
takes 1,712,593 hexadecimal digits before Lean source overhead.

For load 20 an isolated timing pilot for block two took 44.6
seconds for 436 pairs. For block four the three batches of 262,
596 and 515 pairs took 18.0, 17.3 and 15.4 seconds. These times
measure a prototype with lighter lookup checks.

## Math for the proof

Each header consists of a start rank, a length and a body offset,
each of width 12 bits. Read header number x for age one and 11+x otherwise,
provided the index is below 29. For a query at rank j check the interval and
reconstruct the age and all seven state components at j for the
current load. Require equality with the query before accepting the
slot. The low half belongs to the false input and the high half to
the true input. A zero half or a failed comparison falls back to
the ordinary missing-row rule.

For each header check every offset t below its length, testing
both nonzero halves on the state reconstructed at start+t. Any
successful query has t = j−start in range and uses that same
offset into the body. Thus the matching test gives exactly the
required inequality. No injectivity assumption on the address
function is needed. Even an extra or overlapping run is harmless
because the checker tests the run selected by the reader.
