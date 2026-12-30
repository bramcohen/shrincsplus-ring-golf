# Pricing the remaining HT3 work at frame five

## Approach

Use the existing fixed segment from PC 0x5cb8 before weakening its
price to a static maximum. Keep the three variable fill sums and
the exact block limit. No bank frame to the original entry is needed
for the price. The only postcondition needed by returned_of_price is
that the final PC is 0x1010.

## Estimate

Run `python3 -I -B docs/reduction/scripts/SignLogHT3LowPrice2752.py`.
Reserve 190000000 extra ordinary cycles at the bind, outside the walk
account of SignLogHT3WalkReturn2752. The local slack is at least
7809600. The final slack is 20692514 ordinary cycles and 109187
blocks using 90000000 and 380724 for the launch.

## Math for the proof

For frames 2 through 5 write c = (7183,7183,1492,1492) and
n = (k,r,old4,old5), the four end counts at the handoff. Each n is
at most c. Write T(i) = i(i-1)/2. The following is a sufficient
reserve, using only counters not already consumed at this PC.

* B = sum(2c-n) dominates Resume.blocks, with difference 1492-old5.
* P = 8 sum(T(2c)-T(n)) + 8 sum(c²) + 9 (7183² + 1492²)
  + 1500 sum(3c-n).

Here the first terms pay for the remaining twin scans. The old pair
account is still available because none of the four frames has begun
combination. The two rectangles count just the root and frame 2, both
unopened. The linear allowance counts the remaining insertions and
all uses. We can discard the other three rectangles and all remaining
draw, row and frame allowances. In particular this comparison needs
no lower bound on unspent lazy partner work.

At n=c, sum(c)=17350 and sum(c²)=107643106. Then P=2689236697.
At general n, add 8(T(c)-T(n)) + 1500(c-n) per frame. On the other
side, expand Resume.fivePrice and add 17 times Resume.blocks.
At full counts the constant is

    2 · 49220909 + 1101857280 + 1514664305
    + 3 · (26+2097152) + 6041 · (2 · 10167 + 4476)
    + 17 · 17350 = 2871427097.

For each of frames 2 through 4 add fill(c,n) + 17(c-n). This is at
most the corresponding increment of P. Indeed at each missing index
i the summand 7i+51+17 is at most 8i+1500. Frame 5 requires no
increment in fivePrice. Hence the segment fits B and P+190000000.

For a prefix costing b and o, require b+B ≤ 499864 and
o+P ≤ 4197830338 at every reached handoff. If the prefix is closed,
its postcondition is vacuous. Otherwise keep the exact endpoint and
bind the priced suffix at that endpoint. Add the extra 190000000
only once, obtaining at most 4387830338 ordinary cycles. Weaken to
609051 blocks and 4408522852 ordinary cycles. The same argument
works if the prefix has already reserved the extra amount explicitly.

## Lean cost plan

Use one symbolic descending induction from c to n with fill_step,
T(n+1) = T(n)+n and linear arithmetic. Group the constant expenses
before comparing individual frame increments. Use the installed
priced theorem without unfolding the scan or its layouts. Do not
evaluate a numerical fill sum. Isolate prefix composition from the
counter arithmetic. Bind using the difference from the full budget at
each endpoint. No recomputation of the query trace is necessary.

## Variable total at the join

Let C be the caller's ordinary budget. Use b ≤ 609051 and o ≤ C
even for a closed prefix. At every reached handoff require b+B ≤ 499864
and o+P+190000000 ≤ C. Bind with residual allowances 609051-b and
C-o. The two prefix bounds ensure both subtractions are exact even
when there is no handoff. The suffix bound above and the handoff
inequalities prove that each suffix fits. This uses a single application
of the bind lemma and linear arithmetic without expanding P.

For C = 4408522852 the allowed o+P is 4218522852. The earlier
4197830338 bound leaves 20692514 spare. For C = 4288985052 the
allowed o+P is 4098985052. The earlier estimate exceeds this by
98845286, so that specialization needs a stronger prefix estimate.
The parametric lemma supplies neither prefix estimate on its own.
