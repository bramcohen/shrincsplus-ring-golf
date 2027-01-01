# Replaying a shared stage under the signing selector

## Approach

Keep Digest.select and its actual history. The comparison needs the
physical exclusion predicate only at the newly selected unused place.
An older record supplies its stopped visit from Established, regardless
of which earlier addresses the selector would have refused.

## Estimate

A retry at a shared place can stop only in the remaining lower stages.
It therefore needs no extra charge for stages above the sharing
stratum. Reused places are already charged by the digest reuse term.

## Proof

A matching third or second failure is blocked. A matching first or
owner failure implies reuse of the suffix. Thus selection and nonuse
rule out each physical exclusion. Take the earlier record witnessing
the shared stratum. The comparison tape agrees with the old table on
the common and reached stage regions when these lie inside the actual
locked set. Only these regions need to avoid the message family.
Replay the third flag, then the carry to the second stage and its
flag, then the carry to the first stage and its flag, stopping at the
proposed failure. Each flag above the stratum was true on the old
record and cannot be false now. The inclusion of the needed regions
in the actual lock remains an explicit hypothesis.

## Refinement using actual calls

The earlier region inclusion is stronger than necessary. Replay the
whole older visit on the new frame instead. Its message calls all
precede the current draw by GateCore.family and the older record's
index bound. The frame preserves those tape entries and the seed.
Each other query actually asked is in the locked failed footprint
when in the finite domain, and both extensions agree off-domain.
Consequently the old visit has exactly its recorded stop on the new
frame. Compare the two stage results on that same frame using only
the shared-address flag and carry laws. This removes the need to
place unused portions of an entire stage region inside a failed
footprint and leaves the scalar estimate unchanged.
