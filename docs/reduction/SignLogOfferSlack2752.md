# Funding the initial search from the offer price

This uses the offer proofs on the links branch at 220d338c7 and the
2627 miss debit. The 206 ordinary cycles per offer have at least 33
cycles of slack under the current bounds. Only seven cycles per slot
are necessary. Transfer eight to initial search to give a wider margin.
The 62 cycles per round in the search invariant stay as they are.

## The offer argument

For an offer with no call, recovery and max_cycles give at most
4 · 5 = 20. Otherwise priced_enter costs 39 plus one block.
OfferPath.afterAnswer costs at most 73 if the answer is not drawn
and 12179 unconditionally. The common return_cost is at most 61.
Hence the required residual is bounded by 173 on a nondraw and
12279 on a draw. Both are bounded by 198 + bonus since a draw
adds 65536. This uses the same bonus and pad invariant as before.
No step bound changes. In particular k ≤ 12244 remains available.

## Exact edit list and callers at 220d338c7

* SignLogOfferPriced2752 changes free and priced from 206 to 198.
* SignLogOfferLoop2752 changes loop and its local step from 206 to 198.
  The recursive branch consumes one slot, releasing exactly one price.
* SignLogOfferSupply2752 adds 8 * credit l to work and changes 206
  to 198 in ceilings. Thus work l + 198 * credit l + 14*65536 = ordinary l.
  Fuel grows by 8 * credit l and fuel l + 1000000 < 2^36 still holds.
* SignLogIndexedOffers2752 changes 206 to 198 and 207 to 199 throughout
  priced_steps, allowance, loop_steps and its local step. The extra one
  pays the hash instruction, since body and return steps are bounded
  by their cycles. The new loop_steps span is

      Span h l s t (b + slots s) (o + 198 * slots s + reserve s)
        (b + o + 199 * slots s + reserve s)

Without the indexed changes, free has the wrong residual there and
SignLogIndexedRequest2752.counted_steps cannot derive either bound
from ceilings. With them, the step budget is again blocks + ordinary.
The other ceilings callers are supply, SignLogOfferResult2752.paired_preserved
and SignLogOfferSpan2752.counted_span. Each combines loop with ceilings
by arithmetic. Their statements and proofs need no edits. The helper
statements listed above change. The final blocks and ordinary values
and the indexed request and report bounds are identical.

## Initial potential

Write F = totalRecords l, c = capacity l 2, R = squares l − c² and
b = credit l. Empty records give freeSlots = F and allowD = 2560c.
Qpot ≤ 4R follows by dropping the subtraction and using twin_cap
and nonroot_squares. For T pair indices 2i, 2i+1 over 2 ≤ i < count/2.
Each pair of equal capacities x contributes 2 tri(x) = x² − x.
The sum of x over these pairs is F/2 − c by cap_sum, as count is even
and the omitted children have capacities c,c. Thus T = 7(R − (F/2 − c)).
For a simpler Lean proof drop the negative linear term to get T ≤ 7R.
The coarse estimate costs only 276808 on HT2 and still fits.

    def initialCap (l : Layer) : Nat :=
      320 * totalRecords l + 11 * (squares l - (LogHeap.capacity l 2)^2)
        + 2560 * LogHeap.capacity l 2

    theorem initial_room (l : Layer) :
      40 + PathWindow.setupCost l + initialCap l +
        62 * (credit l + 1) + 12*320 + 2627 ≤ work l := by
      cases l <;> decide +kernel

## Direct evaluation

The table uses the sharper T and the full empty Q. Installation includes
40 plus setupCost. Search includes 62(b+1) + 3840 + 2627.

| Quantity | HT0 | HT1 | HT2 |
|---|---:|---:|---:|
| Q | 92804992 | 90889848 | 93289968 |
| T | 162147552 | 158766804 | 162980636 |
| D | 30208000 | 23731200 | 28129280 |
| Potential | 316592224 | 305874252 | 316740364 |
| Search | 384798753 | 373463323 | 399095231 |
| Installation | 76308 | 147366 | 76308 |
| Total needed | 384875061 | 373610689 | 399171539 |
| Old work | 390672864 | 374970762 | 390018868 |
| New work | 399472864 | 383691090 | 400644460 |
| Spare | 14597803 | 10080401 | 1472921 |
| Fuel | 13868069312 | 13730356134 | 16663315144 |
| Ordinary | 618190368 | 600436712 | 664545366 |

On HT2 the original deficit including installation is 9152671.
Six cycles per round would release only 7969194 cycles across
all credits. Seven cycles per round release 9297393, enough with
the sharp T. Eight release 10625592, enough even with the coarse T.
