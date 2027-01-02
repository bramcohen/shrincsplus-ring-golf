# One simultaneous padding schedule

At 5e5a8d2f5 use three applications of helper inclusion. This combines
g6r7's H-pad, g6elm's Sweep proposal and LateWholePad2752. All three
use the same finite averaging step. The table below prices actual
compatible schedules. Do not add the three independent best margins.

* Below 46 retain First/Middle loads 29,30,31,32,34,36,38,40,42,45
  from HeavyExtensionPrice2752. Keep Final. Before Sweep the deep
  ceiling is 609093949 - 5284316 = 603809633 ticks.
* For Sweep extend regular unconditionally by retaining the old
  Joined, GoodSend and Guard witnesses. A union at q implies regular
  there by union_le_regular. For each retained width and endpoint r
  pay sweepTicks(k,r) times the sum of W(k,q)/W(k,r) over assigned
  q. This follows by averaging the unconditionally extended event.
  Round the sum over widths up once per interval. Do not cross the
  last supported loads 68,72,73. Keeping 47,51,56,62,68,72,73
  therefore takes 18 width/load checks, or 144 donor triples, and
  costs 20700058 ticks. D = 624509691.
* For Late transport whole with factor 512/511 per added helper
  and keep pooled incomplete as in LateWholePad2752. The projected
  rows must be paid at the same endpoints as direct.

## Preferred split if retain is unchanged

Keep F=1136, J=4271/2 and L=1440. Their sum is exactly 4711.5, so
the low balance and the original fixed outer split suffice. D fits
even the 643788026 bound of HeavyPooledTicks2752. No column budget
transfer is needed. Keep late loads 3,8,12,14,16,17,19,20,22,24,26,28.
The model uses 1502273042 ticks, leaving 7676398 below the L cap.
The deleted frame list is 7,9,10,11,13,15,18,21,23,25,27. Gross
post-RS-08 raw frame inventory is 698864 B at 696ed294df50.
The tight J supplier still needs to be retained and exposed at its
stronger conclusion. The old 1144 late adapter must be generalized.

## Alternative with a looser retain proof

For F=1250 and J=4271/2 the following use JointReceiptFrontier2752.
The margin column is 5584610697 - D - 3385.5 * 2^20 - late ticks.

| Sweep rows | D | late ticks | margin ticks | omitted frame raw B |
|---:|---:|---:|---:|---:|
| 18 | 624509691 | 1406918269 | 3228689 | 604737 |
| 21 | 615842913 | 1418456811 | 356925 | 607667 |
| 24 | 612626814 | 1421360591 | 669244 | 617873 |
| 30 | 610087348 | 1424224119 | 345182 | 620162 |

scripts/JointPhysicalPad2752.py prints the endpoint lists. It takes
the best last-interval recurrence at each number of checked Sweep
rows, then minimizes retained late frame size subject to the two
receipt inequalities. The fixed low option and all rows here cost
zero additional outer μG.

These alternatives are inside the Heavy and Late cuts. S1b omits
the same fourteen source files as before. The Sweep and Late savings
require restricted endpoint dispatch, removing consumers of all-load
booleans, and verifying that no other consumers retain omitted data.
No incremental packed saving is claimed. The proof work is symbolic
averaging plus per-endpoint checks. The first option replaces 78
Sweep rows by 18 and 22 large late frame loads by 11. Independent
cross-checks must still establish the amount of retained proof code
and the peak cost of evaluating the remaining loads.
