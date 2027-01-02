# Screening the direct recurrence at load 28

## Approach

The existing lowDirect_le has no restriction to low loads.
At k in Fin 3 and i = 27 its premise asks for an upper bound on
lowNum at width 16, 32 or 64 and load 28. Test whether the published
Six.numerator entries already suffice. If so, an exact Lean
computation of those comparisons would allow use of Six.amounts
without changing the assigned ticks. This is a feasibility study
for RP-2. It adds no checker.

## Size and cost estimate

Run `python3 -IB docs/reduction/scripts/size_late_reach_2752.py`.
At `fa76a6e26b7d657aceedc67aeb2d9429e30c44dc`, after RS-08,
delete only the edge from Uniform2752LatePort to LateDirectChecked
in the import graph rooted at Uniform2752CertificateReduced.
The measured exclusive closure is 139 modules and 1,967,958 UTF-8
bytes, including 1,509,026 B in 22 frame modules and 45,180 B in
22 ready modules. The low proof still retains LateDirectTables
and LateDirectCodec. This is a raw ceiling. The graph edit would
leave an unsatisfied reference to Six.verified.

For a dense memoize page there are two flags, three ages, eight
tag patterns and four nonnegative coordinates summing to at most
n. Introducing a slack coordinate gives binomial(n+4,4) possibilities.
Add 2(n+1) pooled slots. With ideal sharing there are nine common
pages and two more per width, counting blocks zero and one. The
resulting slot counts below are calculated by the script.

| Load | One page | Dense schedule | Estimated restricted schedule |
|---|---:|---:|---:|
| 6 | 10,094 | 151,410 | 41,472 |
| 28 | 1,726,138 | 25,892,070 | 169,392 |
| 7 through 28 combined | | 170,561,490 | 2,914,548 |

The estimated dense load-28 cost is about 171 times load 6 by
slot count alone. This model omits larger integer arithmetic
and assumes full materialization and sharing. Kernel reduction may
skip cells or revisit them. This ratio is neither a heartbeat
measurement nor a bound on kernel time or memory.

## Worked argument for the restricted estimate

Use the opening total without caching block zero. Write j for k+x
after a move. On block one the opening has y=z=0 and only the first
tag varies. There are at most min(10,j)+1 choices of the output k
before pooling. The opening depth is fixed by j. Count both flags,
two first tags, and all pooled cells. On later blocks use the
following shapes suggested by depth and moved in LateDirectJumpRun.

* At age one, j is at most 10. The y coordinate vanishes and z is
  a multiple of four capped at n-j. Count zero and at most
  ceil((n-j)/4) further values. Only the first tag varies.
* At age two, j is at most five and j+y at most nine. Now z is
  capped at n-j-y and the first two tags can vary.
* At age three, j is at most five and j+y+z at most nine. Count
  all pairs y,z satisfying the remaining limit and all eight tags.

Multiply by j+1 ways to split j, both flags, and the indicated
tag counts, then add the pooled slots. These shapes estimate
storage. No Lean proof of coverage or cost is asserted.

## Numerical screen

Run `python3 -IB docs/reduction/scripts/size_late_exact_2752.py`.
At source `2a3215ed5da29177fb4c67402fa3bcd2501de380`, extract the
hexadecimal leaves of LateDirectTables and LateDirectLevelData in
their tree order. The decoder uses 28-bit headers with 5-bit start
and length, 21-bit rate codes, 15-bit level offsets and 23-bit level
codes. Check that an outgoing index never exceeds its degree.

As a control, use the original rounded high-load calculation in
late_direct_six with the terminal pool rounding of late_direct_rounded_pool.
Require all three integer numerators to match the last entries of
LateDirectSixFees, before converting them to ticks. This detects
errors that a comparison of rounded ticks alone could miss.

For the experiment, use Uniform2754WorkerThreeLateSat.advance on
the same banks, without rounding and lifting intermediate witnesses
or compressing terminal invoices. Keep the recurrence's own upward
rounding and the existing mass bound. Evaluate blocks 10 through 2
once at width 16, then blocks 1 and 0 separately for each width.
The opening sum weights state k by binomial(28,k) times
(width-1)^(28-k). Convert using the existing exact rational weights
and the directFee denominator, rounding only the final fee up to
a whole tick.

Python measured 88,659 distinct requested page entries, including
630 pooled entries. The rounded reference visited 30,173 fine
states. Comparing numerators before converting them to fees gives
margins of 131,940, 79,261 and 67,090 parts per million, rounded
down in width order. Agreement of the control does not establish
equality of the Python model with Lean lowNum. That equality and
the actual kernel resource use are gaps.

Measured exact rational fees, rounded up to whole ticks, are below.

| Width | Reference and Six.ticks | Python model | Difference |
|---|---:|---:|---:|
| 16 | 6,101,504 | 5,296,470 | 805,034 |
| 32 | 2,780,003 | 2,559,655 | 220,348 |
| 64 | 25,968 | 24,225 | 1,743 |

These comparisons only screen the load-28 case. The proposed route
targets zero extra μG at the existing ceilings. No slack is booked.
