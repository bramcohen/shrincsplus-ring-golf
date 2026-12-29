# Installed capped signer windows at 2,752

## Approach

Check each code slice against the capped SignerLog image.
The existing scan exit and target restore are unchanged.
The retry slot limit and helper call use the replacement words.

## Estimate

Six fixed windows suffice. The largest contains seventeen words.
These checks add no instructions to the signer.

## Proof

Instantiate CodeAt.of_take at 0x1360, 0x1220, 0x1450, 0x11cc,
0x3bd4 and 0x11dc. The kernel checks alignment, range and slice
equality against the installed image.
