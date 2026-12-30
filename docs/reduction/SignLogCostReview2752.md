# Cost of one bounded search

I checked the ledger inequality independently against the successor in
SignLogHeapSearchDet2752 at 95e351f77. Assume a realized root seek,
all edges live before the terminal state, and the row, twin and bucket
allowance laws described below. Write F for freeSlots, d for floor
binary log of active, W = Q+T+D and P = 320F+W. The following choice
of signed phase weights suffices, independently of a common shift.

| Phase | χ |
| --- | ---: |
| seek, zero cursor | 0 |
| seek, saved cursor | 58 |
| row | 40 |
| matched | 0 |
| tip | −18 |
| resume | 116 |
| stopped | 0 |

Set κ = 294F−76d+χ+W in integers. After cancelling variable loops
against W, the required fixed debit is bounded by

    294(F−F') + 76(d'−d) + χ−χ'.

* A saved seek to row pays 58−40 = 18. Descent pays at least
  76−58 = 18 even if the child has a saved cursor. A seek to tip
  pays at least 18.
* A row pays 40. A resumed row pays 116−76 = 40. An advance
  clears the cursor, a hit goes to matched or stops at the root.
  Thus every destination in these cases has weight zero.
* A tip insertion pays 294−18−116 = 160 and a matched insertion
  pays 294−116 = 178, covering 160. Both require strict room.
* Full seek can leave 18 unpaid. Failed indexed insertion leaves
  2616 unpaid and books no body. Each terminates below the root.
  Consequently their combined deficit over the run is at most
  2616 times the indicator of a nonroot end.

For Q, use the remaining pair count at each nonroot row, multiplied
by four. With progress floor(s²/4)+cursor offset at step s, increasing
s by one adds floor((s+1)/2), the row width. Thus exhaustion pays
four times width less offset, and advancing the cursor after i misses
pays 4(i+1). For resume use the parent's zero cursor before the scan.
Root rows book zero loops. For T the difference of seven times
triangular counts on insertion at old length t is 7t. For D a bucket
of old length r < 256 gives

    1280 + 5r(256−r) − 5(r+1)(255−r) = 10r+5.

Each calculation also requires unchanged unrelated summands and the
range premises to avoid truncated subtraction. The iteration must
supply Shape and room on live edges. An arbitrary heap need not do so.

Finally d starts at zero and ends at most ten, by the active bound on
the last live source and the terminal cases. The sum of the slot terms
uses F₀−Fₙ ≥ 0, so replacing 294 by 320 is valid even when the final
potential remains on the left. In particular

    Lₙ.steps + Pₙ ≤ L₀.steps + P₀ + 58 + [nonroot] (760+2616).

This implies the stated bound with 12·320 in place of 760. The 58
is necessary for the ledger on an immediate root row hit starting
at a saved seek, whose two bookings cost 18+40 without using a slot.
This constant is distinct from a tighter actual instruction count
for the restart path.

## Comparison with SignLogHeapCostBound2752 at 283cf32bf3

The draft verifies the same inequality. Its chi is the table above
plus 18 except at a nonroot stop, where it is zero. Consequently it
pays the full-seek 18 on that edge, and on a failed insertion only
2598 is uncovered. Its common terminal allowance 2616 suffices.
Using the full allowance with this normalization gives initial 76
less terminal 18 at the root, or 76+760+2616 away from the root.
The latter fits since 18+760 ≤ 12·320. The stronger bound above
uses the smaller deficit on failure. The iteration discards the
previous terminal allowance by liveness before applying cost_step,
so the allowance never accumulates. The row domain starts at 2 and
ends before count/2, the twin domain starts at 4 and ends before
count, and the two indexed buckets are at 2 and 3. These are the
domains needed for the cancellations above.
