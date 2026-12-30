# From the final HT3 batch to the return at 2,752

## Approach

Retain the concrete batch endpoint under the fixed hash and
run the root test against the surviving records there. Use the
image-parametric matched and return windows so the proof applies
to the logged signer. Keep the full Exit witness, including its
history, on both the hit and miss branches.

## Estimate

For a final list of length at most cap and right list of length n
the selection costs at most (8n + 6) cap + 15 ordinary cycles.
The batch uses at most cap blocks. Its step bound plus 17 times
its actual block count bounds ordinary cycles including the
reply costs. For two final batches the block bound is 14,366.

## Proof

Instantiate Last.pick on the actual batch output. Last.terminal
gives ordinary steps, the return and the selection bound. Compose
at the exact batch endpoint and use the batch price equation.
For the preceding batch use Before.transfer and Before.seek to
construct Handoff and its input to the final batch. Add costs
and retain the intermediate states in Before.Exit.
