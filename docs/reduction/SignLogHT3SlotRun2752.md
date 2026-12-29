# HT3 batch and scan composition at 2,752

## Approach

Use the slot-priced batch in place of the legacy bound while
retaining the same history and exact endpoint. Price each saved
scan by both remaining turns and remaining insertions.

## Estimate

For f remaining turns, a unfilled entries and cursor reserve d
the uniform upper bound on steps is

    26 + 6041 f + 50332 a + d.

The first term covers a last dispatch. Each turn uses at most
26 preparation steps and 6,015 scan steps after the reserve
adjustment. An insertion adds 7n + 51 steps at index n, at most 50,332. For a frame
capacity of 7,183, a rank at most 10,167 and an initial reserve
of 2,097,152, this gives 425,050,781 steps. For capacity 1,492
the bound is 104,232,038 steps. The smaller batches take at most
49,220,909 steps with up to 543 records per child.

## Proof

The ordinary prefix and exact continuation add in the same
way as in SignLogHT3FixedRun2752. Use the slot budget in the
inequality for the batch. Bound both factors of the small
comparison count separately and substitute the capacity for
the old list length.

At each join compose the two saved-word equalities. A batch
writes above all three words except for hash scratch. For an
insertion the first slot and the active frame both lie above
these words. Apply SignLogHT3Saved2752 in each case. The hit
witness only depends on the final state, so it passes directly
through a prefix.


The two large drains use the sum of 7n + 51 over the unfilled
indices from the current count to 7,182. Splitting off the first
term pays exactly for one insertion. The smaller frame uses the
same formula before applying the uniform upper bound.
