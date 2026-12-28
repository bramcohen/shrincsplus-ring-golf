# Subdividing the frame checks

## Approach

Check a range of slot positions in a single kernel reduction. A cut may
fall inside a group. Keep the 29 group headers and the pooled pass intact.

## Estimate

The paired replay contains 173,727 slots before dropping the unused
opening frames. The largest frame occupies 2,207 positions. Dividing
each frame into runs of 128 takes 1,495 nonempty runs, so the additional
iterations over the 29 headers are small relative to the state checks.
The proof allows variable run lengths to accommodate expensive groups.

## Math for the proof

For group offset x, length h and a half-open interval [a,b), test the
local rows from a−x to min(h,b−x), using truncated natural subtraction.
If r < h and a ≤ x+r < b, then a−x ≤ r < min(h,b−x). Hence every
local row in the interval has a test. Adjacent intervals cover their
union. Both x and h have twelve bits, so [0,8192) contains every slot,
including any overlap between groups. The argument uses no ordering
or disjointness of the headers.

## Coverage and assembly

The [frame check](scripts/late_direct_frame_check.py) replays all 293,966
detailed and 8,352 pooled entries on the rounded invoice table. To check
a page at b it allows one missing row at b+1 by evaluating that row on
the stored page at b+2. A second miss fails the replay. There are
472,340 fallback lookups and no second miss.

For each load, the three widths have distinct first pages. Starting at
block two all transitions use width 16 and the same frame and charge
data. Assemble one certificate per width from its opening, its first
page, the nine common pages and the three late invoice checks. The
other eight invoices are zero. Apply the scalar bound to the resulting
66 cells, retaining the separate low-load premise.
