# Preserving retry state at owner search entry

## Approach

Use the charged path in `SignLogRingSearch2752.lean` and strengthen
its result before the two projections that discard necessary evidence.
At the first projection keep the two seed words and 27 log words.
At dispatch retain the initial installer state and its actual steps.
All other retry data are already available at `SearchStart`.

## Estimate

The execution does not change. The row computation, clear, and dispatch
take at most 32853187 + 24580 + 3519 = 32881286 ordinary cycles.
This leaves 12170624 of the original 45051910 allowance. The block
bound remains 807293. All added facts are projections or consequences
of equalities about memory, with no additional hashes or instructions.

## Proof

Let S be the union of addresses 16, 24 and the half-open interval
[0x58200,0x582d8). The log addresses have the form 0x58200 + 8i
with i ≤ 26, hence lie in S without 64-bit wraparound.

1. Start with the metadata and descend 44 rows. The metadata frame
   excludes 4096, 4112 and [5184,5552), all disjoint from S.
   The row frame includes S by its low and middle intervals.
   In the final copy, 8 times the owner count is at most 512.
   The possible writes lie in [0x70018,0x70030), [0x70060,0x70480)
   or [0x44000,0x48000), all disjoint from S. Compose the three
   equalities using the output retained by `after_rows`.
2. The menu clear starts at 0x80000. Dispatch writes 0x18f8.
   The installer protects S via `OutsideTree` and the low arm of
   `Beyond`. Retain the exact call state with entry PC, stack,
   link, position, and the run of cost + 390 steps needed for
   `Ready.frames` on branch `bramcohen/w8-child-insert`,
   `src/SignLogCapChildFrames2752.lean`. The position word at
   4320 survives the call.
3. Reuse the search start theorem for the remaining data. Its
   storage covers all count cells and both saved path ranges.
   For pack words, the quotient range [5008,5040) is in fields.
   Pad 0x70010 is in the first triple and [0x70c98,0x710e0)
   is covered by the union of the two last storage intervals.
   Retry words, bitmap, index, paid count and 4320 are in the
   ready projections. These intervals together with S suffice
   for `Carry.of_counts`, `Both.frame` and the owner case of
   `SavedFor`. No assumption on inactive cache flags or on the
   values of the HT0 mark bank enters this argument.

## Lean cost

Keep the charged rows, dispatch, search composition and retry
projections separate. The address cases require only fixed comparisons
and arithmetic. Use the installed steps once and retain the original
budget by weakening after composition.

## Closing either return

### Approach and estimate

Compose the setup with one search including every interleaved cache
operation, then close either status. Reclaim the 12170624 ordinary
cycles left by the setup. This allows 1938936 blocks and 655300207
ordinary for the search, including root callbacks.

### Proof

The middle segment may return a selected owner with a ready opening.
Apply `selected_segment` to the installed opening layout and tail
code with the common reject path. This spends zero blocks and 84945
ordinary. Alternatively recover the caller PC, stack, retry state
and status 0 or 4. In each height the link is the caller PC of the
corresponding failure row. Apply `Retry.back` and `Back.exit` with
the installed windows. Its charge of 54 ordinary fits the same reserve.
There is one endpoint per execution.

The totals are 807293 + 1938936 = 2746229 blocks and
32881286 + 655300207 + 84945 = 688266438 ordinary. The middle allowance
covers 2 × 63620 + 1150000 search blocks and 13504 × 49 menu blocks.
After 603699008 ordinary search, 13504 × 2630 menu and 14 × 65536 draw
allowance, 15168175 ordinary remain for control. The bound is conditional
on a single charged search from the installed state to one of the
two returns. No additional cost for decoding is charged here.

### Lean cost

Eliminate the two endpoint cases before binding the setup to the search.
The final composition uses two segment binds and closed arithmetic.
