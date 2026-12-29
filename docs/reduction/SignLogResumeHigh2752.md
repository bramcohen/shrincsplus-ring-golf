# High memory across the retry

## Approach

Keep the saved path projection and the initial contents of every outside
word at or above 0xff6000 together in the scan invariant.

## Estimate

No extra steps are needed. The 32 restore steps already give the required
memory equalities, and every high word is a retry word.

## Proof

Use the saved path stability argument on the first projection. On the
second, compose the restore frame, the retry word frame and the original
high equality. At the failure site the existing retry data and write frame
supply the retry word frame. The same failure prefix therefore still
suffices, including its 45 instruction reserve.
