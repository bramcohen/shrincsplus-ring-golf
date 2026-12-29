# Returning from the frame-five batch in the log signer

## Approach

Specialize the priced continuation at 0x5cb8 to the matched blocks
and return code in the log signer. Expose the actual accepting root
and the three preserved caller words at 0x1010.

## Estimate

At most 33,208 blocks and 2,946,792,027 ordinary cycles plus 7n + 51
per free slot of index n in the two large frames. The worst ordinary cost is
3,308,642,835 using 180,925,404 for each of the two sums.

## Proof

Use the pending counts in the two large frames and bound the
smaller frame by 1,492. Each request contributes 17 ordinary
cycles beyond its steps. Widen the resulting segment to the two
allowances. Its endpoint carries the return address, a conditional
acceptance witness and equality of the two seed words and the
log word with the state at 0x5cb8.


The two large drains use the sum of 7n + 51 over the unfilled
indices from the current count to 7,182. Splitting off the first
term pays exactly for one insertion. The smaller frame uses the
same formula before applying the uniform upper bound.
