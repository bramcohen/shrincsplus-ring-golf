# Funding the initial search from the offer price

This uses the offer proofs on the links branch at 484f7971c and the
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

In SignLogOfferPriced2752, change both free and priced at the
FixedSegment residual. The new priced conclusion is

    ∃ t k, Prefix image h (stop l) s t k ∧
      TracePrefix h (stop l) s t k (offerCalls l s) ∧
      FixedSegment image h (fun w => w = t) s (offerCalls l s).length (198 + bonus l h s) ∧
      k ≤ 12244 ∧ (End p l s t ∨ (Again h l s t ∧ slots t + 1 = slots s))

In SignLogOfferLoop2752 change the step price accordingly. For loop
use the same induction on slots s with conclusion

    ∃ t, Span h l s t (b + slots s) (o + 198 * slots s + reserve s)
      (b + o + 12244 * slots s) ∧ End p l s t

The terminal branch has at least one slot. In the recursive branch
the next call has one fewer slot, so exactly one price is released.
The existing reserve inequalities pay the bonus in either case.

In SignLogOfferSupply2752 take

    def work (l : Layer) : Nat :=
      11 * (squares l - (LogHeap.capacity l 2)^2) +
      5120 * LogHeap.capacity l 2 + 764 * totalRecords l + 8 * credit l

Leave fuel defined in terms of work. The revised statement is

    theorem ceilings (l : Layer) :
      0 < credit l ∧ 2 * totalRecords l + credit l = blocks l ∧
      work l + 198 * credit l + 14*65536 = ordinary l ∧
      fuel l + 1000000 < CYCLE_LIMIT

Use cases l and decide +kernel as before. The change in work cancels
the change in price exactly, leaving ordinary and blocks unchanged.
The enlarged fuel is still below 2^36 with the required margin.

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
