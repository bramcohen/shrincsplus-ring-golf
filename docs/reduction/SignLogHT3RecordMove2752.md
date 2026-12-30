# Transport of the HT3 list invariant

## Approach

Factor out the common preservation conditions for a completed
batch and a pending insertion. Only a completed batch moves the
boundary between pending and completed frames.

## Estimate

Five header fields suffice outside the active frame. For an array
read at index i the assumed array bound covers the entire word.

## Proof

The two starts used to choose a partner are unchanged. The STEP
and CUR fields of an earlier frame are also unchanged. All later
frames have the same USED, output base and COMPLETE. Their array
entries lie above the active allocation, and their target list
memberships persist under growth. A completed batch supplies its
own array and completion bound. An insertion retains its cursor.
