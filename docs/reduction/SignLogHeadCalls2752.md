# Indexed call sites and cursor updates

Each lower tree has a partner call, a child append call and an
unconditional jump from full to miss. `SignLogHeadCalls2752` combines
the two calls with the [shared routines](SignLogHeadDispatch2752.md).
Including the jump, scanning a root bucket takes at most 14 instructions
and appending to a root child takes at most 2,568. The short full exit
jumps directly to the same three-instruction miss suffix used by append.
The suffix is separate from those bounds.

A successful scan stores the address p + 28 of the next link. If this
address fits in 32 bits and is nonzero, the next scan selects that slot
without reloading the bucket head. `Scan.tail` transfers the chain to
the new memory under the condition that the cursor word is distinct
from the link words. Two distinct aligned words may share a doubleword.
The proof uses preservation of the other half on a 32-bit store.

Run `scripts/SignLogHeadCalls2752.py` to check the nine jumps and
walk every chain length from zero through 256.
