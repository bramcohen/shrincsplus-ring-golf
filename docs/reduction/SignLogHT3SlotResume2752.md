# Uniform HT3 return bound from frame five

## Approach

Carry the reserve through the frame-three and frame-four
drains. Join these with the slot-priced batches. The initial
counts, saved cursors and survivor lengths may vary.

## Estimate

| Suffix beginning with | Steps |
| --- | ---: |
| Right batch at frame three | 3,041,572,366 |
| Frame-three pending reads | 3,466,623,147 |
| Frame-four batch | 3,515,844,056 |
| Frame-four pending reads | 3,620,076,094 |
| Frame-five batch | 3,669,297,003 |

The block count is at most 24,533 + 1,492 + 7,183 = 33,208.
Adding 17 ordinary cycles per block gives 3,669,861,539.

## Proof

After an insertion the header and both selected starts are
preserved. STEP and CUR are unchanged, so the reserve is
unchanged. The charged row inequality and the smaller rank pay
for the next step. After the drain use the updated counts for
the next batch, preserving the earlier pending scans by the
watched-word argument of SignLogHT3FixedResume2752. Substitute
the constant batch and drain bounds at each join.

The table uses empty initial lists. Keep the two 7,183-slot
drains dependent on the initial counts k and r. Neither count
changes before its own drain. Charge the remaining intervals exactly as in SignLogHT3Fill2752.

Preservation of the three caller words composes at each
recursive step, including the insertion when a pair matches.


The two large drains use the sum of 7n + 51 over the unfilled
indices from the current count to 7,182. Splitting off the first
term pays exactly for one insertion. The smaller frame uses the
same formula before applying the uniform upper bound.
