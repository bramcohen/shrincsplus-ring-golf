# Shared retry prefixes at 2,752

## Approach

Keep the common facts at their existing declaration sites. Separate
their use in the earlier retry routine from the prefix needed before
the capped slot test. The machine reaches the same control boundary
before choosing whether to retry.

## Estimate

The failure prefix reserves 45 steps. The refusal path consumes nine
from a reserve of 54 and leaves the same 45. These are prefix bounds.
They make no assertion that a particular paid-slot limit is installed.

## Proof

The address bound region_band in SignLogResumeWrite2752 follows from
the refusal region alone. It uses neither retry window. FailurePrefix
in SignLogResumePath2752 records an exit link to the failure PC, a
remaining allowance, the retry frame and path preservation. Building
it from a lower trace uses LowerFrame.failure in SignLogRetryTrace2752.
A refusal extends the link through the nine-instruction return with
unchanged memory, as in SignLogRetryRoute2752.

For LowerTrace.handoff, the run gives the exit link. The handoff
gives the ordinary lower frame facts. Supply the equality of path
pads separately to LowerFrame.handoff. For example, at cursor 4,
pad 31 is 0x71078 and the cursor address is 0x71080. That pad is
neither below 0x70de0 nor at or above the cursor, so the first
conjunct of Lower.Protected fails. The handoff's frame projection
therefore cannot justify all pad equalities.

At the execution site, the
path frame before reveal gives the first equality by same_of_frame.
The reveal and advance preserve every address in the pad interval
by their memory bounds, giving the second equality by same_of_range.
Transitivity gives the required equality across the whole run.
This adds one proof argument and no execution steps.

The remaining continuation proofs use the actual slot test at 0x1450
and resume code at 0x11cc. The earlier proof tests against 26. The
capped image tests against 15. Keep those continuation proofs separate
from the three common declarations. The capped path consumes its
prefix via the capped write and resume proofs. It requires neither the
older code equality nor a claim that both windows execute identically.

## Elaboration cost

Reuse the same theorem bodies. This split introduces no machine
execution, arithmetic search, or case analysis. Check unique
declaration sites and the transitive imports of the capped roots.
