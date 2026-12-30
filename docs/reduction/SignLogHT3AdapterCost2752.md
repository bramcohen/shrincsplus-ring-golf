# Proof cost of the HT3 walk reference

## Approach

Use the state immediately after the first tip returns as the walk's
reference. Reuse the installed frame theorem and the offset bounds
from [the initial layout](SignLogHT3Offsets2752.md). This fixes both
the register interpretation and the footprint of every list.

## Estimate

For capacity C the active interval occupies 32 C bytes and the allocated
interval occupies 72 C. Their difference is 40 C, always nonnegative.
Every start is at least 0xc0000, above 0x9ee00. Every allocated end
is at most 0x4d7210, below the required 0xff6000. All 823 frame
fields follow from one quantified row theorem.

## Proof

For any two frames with indices i < k, the end of the active interval
at i is no later than the next start, which is at most the start at k.
All starts are multiples of eight since the initial start and the
increment are multiples of eight. The bounds make the stored 32-bit
word exact as a natural number. Restrict capacity agreement to frames
at least two, since the root has no output list. Obtain the static
fields and the count and cursor equations by projecting the loaded
row witness. The only positive count is one at 512 and the only
positive step is one at 256. For the remaining words equality to the
reference follows by reflexivity. The caller registers come from the
retained return and the saved input ports.

## Lean cost

Use one start conversion, one capacity comparison, and separate
declarations for static shape, dynamic heap and registers. Split the
count inequality only at 512. Leave all frame indices symbolic in
the other declarations. No frame enumeration, machine execution or
concrete 823-term sum is needed here. The independent check is
scripts/SignLogHT3Adapter2752.py.
