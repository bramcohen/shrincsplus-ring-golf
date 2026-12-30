# Pending frame-two reads under a fixed hash

## Approach

Run the right batch, transfer its output to frame two, and
process any remaining reads before the final left batch. Reuse
the transition facts of HT3PendingLoop2752. The recursive result
is a fixed execution with an Ended witness.

## Estimate

The remaining rank is bounded by 2,984 + 7,183 minus the existing
record count k. The right batch and final left batch can each
spend 7,183 blocks. Pending insertions consume at most 7,183 − k
blocks. The inherited step limit is deliberately conservative
and cannot certify the startup allowance on its own.

## Proof

The closed branch dispatches to the final batch. Otherwise the
row advances or a successful comparison inserts one record.
Induct on the rank in both cases. At an insertion take the actual
hash reply and use its new count in the induction hypothesis.
Apply the final-batch theorem to obtain the returned state.
