# Resume limit helper at 2,752

## Approach

Read the five words at 0x3bd4 in the capped image. Execute the
straight-line prefix symbolically and discharge the indirect jump
with the saved link 0x11dc. This helper has no stores or hashes.

## Estimate

A paid count below 15 fits the low 32 bits. Its product with 2²¹
is less than 2²⁵. The subtraction in x26 is exact.

## Proof

Use alignment of 0x18d8 to identify the zero-extended word load
with the full paid count. Convert the shift and subtraction to
natural numbers, bounding both intermediates before eliminating
the modular reductions. The jump clears an already zero low bit.
