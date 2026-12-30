# From the first lower query to the saved tip record

## Approach

Use the packet, parsing and insertion results of SignRouteTipExtra,
SignRouteTipReduce and SignRouteTipSaved. Carry the machine state from
the actual log image and compute list addresses from the revised heap.
Check the short paths by their placed instruction blocks with SignLogWalk.

## Estimate

HT0 uses the first reply directly. HT1 and HT2 issue a second query
after fifteen instructions, changing the header and including all four
limbs of the first reply. Parsing costs thirteen instructions and
sixteen cycles. At most 23 more instructions save the vacant record
and return to word 18 of seek.

## Proof

After the first reply the packet header and index still describe the
first leaf triple. Apply the optional second query with its explicit
trace, then use the common reduction. The resulting registers contain
the low limb, reduced upper limb and nonce zero. Read the first slot
from the installed heap. Its parent has modulus one and the destination
is empty. The vacancy theorem therefore writes a single record with
zero links and flags. The frame and destination writes are outside the
protected scan memory, and no further hash is issued during insertion.
