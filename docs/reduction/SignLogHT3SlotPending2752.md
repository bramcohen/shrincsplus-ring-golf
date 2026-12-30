# HT3 frame-two drain and final batches at 2,752

## Approach

Use the priced preparation and row lemmas in the pending loop.
When the scan is complete the final left batch and root are
available. Prepend the right batch with its own slot allowance.

## Estimate

The left batch and root together take at most 1,514,664,305
steps. The frame-two drain adds at most 425,050,781 steps and
the right batch adds at most 1,101,857,280. The block cap
remains 21,549 − k.

## Proof

After a row miss the decreasing turn count pays for both
preparation and scanning. A successful comparison consumes
one remaining insertion as well. Preserve the reserve at the
inserted state by the frame and cursor equations. A final
dispatch consumes the 26 remaining steps. Substitute the
input bounds after the right batch transfers the pending data.

For the join retain the actual 7,183 − k free slots in the
drain. Monotonicity is needed only for the initial cursor reserve.

The last batch preserves the three words by SignLogHT3Saved2752.
The scan at the root reads memory without changing it. Use the
acceptance witness from SignLogHT3SlotRoot2752 for nonzero flags.


The two large drains use the sum of 7n + 51 over the unfilled
indices from the current count to 7,182. Splitting off the first
term pays exactly for one insertion. The smaller frame uses the
same formula before applying the uniform upper bound.
