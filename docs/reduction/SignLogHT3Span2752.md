# Caller memory at the first HT3 seek

Keep the packer input interval [0x70010, 0x710e0) through the restricted
launch. The call changes neither this interval nor the leaf inputs.
The leaf return protects the interval by its outside-groups theorem.
The frame writer and first hash store give the stronger below-heap
contract. Finally the return to frame 256 changes only the end of
frame 512 and the step and cursor doubleword in frame 256.

Use the range-preserving first-entry theorem so that these memory
equalities accompany the very same run and loaded state as the time
bound. The interval has 4304 byte addresses, and the numerical check
verifies separation for all of them. The conclusion is pointwise and
does not require initial zeroes.
