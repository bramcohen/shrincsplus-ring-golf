# HT3 record bank after a pending insertion

## Approach

Express the insertion frame effect in terms of the common move
conditions. Apply the retained and new link lemmas and reuse the
cursor of the current row.

## Estimate

A 32-byte extension fits inside the active allocation by the
remaining-capacity hypothesis. Its first record lies above every
frame header. Caller addresses avoid the hash packet.

## Proof

Use insertion_keeps outside the frame word and active records.
For header and later-array reads first round down to the containing
doubleword, as in HT3PendingScan2752. The aligned upper boundary
keeps this address outside the modified area. The saved scan
word is 24 bytes past the header, so it is preserved. START
remains unchanged and END increases by 32.
