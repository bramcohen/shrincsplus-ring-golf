# HT3 return with pending frame-three and frame-four scans

## Approach

Replay the rank induction of HT3ResumeLoop2752 with fixed
segments. Carry the watched memory fields through each pass
and supply the updated counts when each batch starts.

## Estimate

A rank unit allows 2,147,530 steps. The cap drops by one on an
insertion. The combined block allowance is 24,533 − k plus the
unfilled portions of frames four and three. The exact expression
is Resume.blocks. The large inherited step estimate remains
separate from the executed cost.

## Proof

On a miss advance the scan. On a hit bind the hash to its actual
reply and use the larger count. Both decrease rank. At the next
batch preserve earlier frame data with the same address checks as
HT3ResumeThree2752 and HT3ResumeFour2752. Compose the two drains
and the frame-five batch as in HT3ResumeKeygen2752.
