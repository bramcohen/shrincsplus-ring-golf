# Child order and the saved partner cursor

## Approach

Keep the frame numbers in addition to the existing address bounds
on x8 and x9. Use the low bit of STEP to record which register
holds the right child.

## Estimate

The two children occupy adjacent 64-byte frames. The initial
partner pointer is START plus 32 times a nonnegative integer.

## Proof

Reduce the low bit to the two Boolean cases. The shifted offset
selects one child and XOR by 64 selects the other. On a fresh
draw the partner index is zero. On resumption the live nonzero
cursor supplies an index by the saved grid invariant.
