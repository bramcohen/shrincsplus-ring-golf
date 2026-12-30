# The first scan from the count return

## Approach

Use the exact instruction words on the failure-log signer from
0x1114 through the narrow row, the seed query and the first resume.
Reuse the symbolic instruction results of SignNarrow2752 and
SignSeed2752. The frame includes the failure-log count at 0x58200,
which is separate from both bitmaps.

## Estimate

Seven initialization instructions and 398 iterations of nine
instructions cost 3589. The next block has 19 preparation instructions,
one hash and ten finishing instructions. With 28 more for the shared
restore, the step count is 3647. Exactly one instruction is a hash.

## Proof

At iteration j the three row pointers advance by eight times j.
Each output lies in [160256,163440). Neither register x2 nor any
word outside that interval changes. In particular the count return's
startup frame, token slots and log count survive. The saved path
records and seven path tables also lie outside that interval.

The seed block reads the two key words and the four message words
preserved from the entry. Its only hash therefore uses the loaded
entry's seed query. Apply the saved-seed result to the same reply.
The stores preserve the counters, log count, tokens, limits, bitmap
and path data. ResumeData.live and logInv_nil now establish the
first live state. The empty history's saved predicate and path
projection use the state before packet restoration as witness.

The prefix reaching the second count return, its frame and its step
bound are outside this calculation.

## Lean

SignLogBootNarrow2752 proves the narrow loop frame. SignLogBootSeed2752
links the count return to the first scan.
