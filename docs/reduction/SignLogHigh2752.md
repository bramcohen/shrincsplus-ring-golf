# Initial lower tree request and loaded data

## Approach

Carry the read-only payload together with the saved path. Construct the
paid entry by running the decoder and the top path explicitly, so that
the proof can inspect the decoder endpoint before the walk overwrites
registers. Keep that witness when passing control to the tree proof.

## Estimate

This requires no extra instructions. The same 310 decoder steps and at
most 5523 walk steps give the first request. The extra memory equality
applies from 0xff6000 upward. The retry frame already protects this range.

## Proof

Both sign images have the same symbolic decoder endpoint. Use that
identity for the degree bounds, and read the profile height from the
coordinate calculation. At the decoder endpoint the saved path, log
and high words are untouched. The expanded HT3 frame propagates these
and the counter fields through the path. The selected pair and shifted
packed position then give the first HT2 request.

## Startup and paid progress

The count frame retains the loaded words. The narrowing loop, seed
calculation and first resume preserve them, so the first live state
satisfies the strengthened projection. On a selected visit construct a
request with the actual decoder endpoint and use it to prove progress
only at this reached entry. Prefixing the existing 389 and 5833 step
links gives the same 6222 step overhead per paid visit. On a miss with
another paid slot, the retry proof must reestablish the strengthened
projection. The same outer budget then proves the actual cover.

## Retention of the two seed words

### Approach

Carry the two entry words at addresses 16 and 24 as a separate
conjunct on the same outside-memory projection. Keep the ordinary
startup coverage statement intact. Require these words explicitly
from the top tree when constructing the stronger live state.

### Estimate

Both addresses are below 32. Copy, split, counts and narrowing
preserve this range. The seed calculation preserves words below
4096 except for two higher addresses. The first resume also
preserves words below 4096. No additional steps are needed.

### Proof

StartupWord omits these two addresses. Strengthen the copy-to-count
frame independently, then compose its low range with the supplied
top return equality. Apply the three remaining frames in order.
The resulting equality at first scan is exactly the extra conjunct.
Later projection-preserving transitions transport it with the data
and saved path.
