# The marked route for paid winner data (R.13.7)

A constant release policy suffices for winnerUpperRows, but the actual
release record can depend on the member. For instance, two arbitrary
records over the same raw coefficients may grant respectively true and
false on an unused history. UpperRows would require equality on that
history too. The following route avoids such equality.

Fix the data and readout of NonceWinnerRanks2752. For any direct data,
define PriorRelease using the pairs, marks and source rows of MarkedLaunch.
Require for each chain query q and Ask before the mark, with history es,
some L R : IssueGrant satisfying PriorGrants for the two gate bits.
The witnesses may depend on this ask and query. Theorem launchOfPrior takes
messages, DirectAgreement, IssuedEvidence and PriorRelease to MarkedLaunch.
The sign step follows from SignedRow.advance using directScan since
t < stop < N. For the availability step take the old First mark and the
stop bound from AtSource. The points coincide by the old trial equation.
The active implication away from the marked place follows from markedTransfer.
Apply priorAvailability to the witnesses.

A sufficient single-trial condition is that for a fixed grant function of
readout base, message, signature and query, each usable gate reports the
existence of such a grant from a successful issue in the history whenever
every successful issue in that history is an actual successful kept
signature for this trial. Restrict the test to chain queries. For each
issue in the prior ask history earlierIssue gives exactly these properties
for both trials. SourceRow identifies the old gate and readout base.
The chain predicate is the same classification on either gate. Both
availability bits therefore have the required existential descriptions
with the same grant function. This condition is sufficient only, and the
more general PriorRelease allows two differing grant functions.

For the paid winner data, apply winnerAgreement and issuedEvidence_winner.
Use orderedInactive with paidInactiveSuccess and then orderedRanks to get
the inactive ranks. Conclude winnerDrawOfPrior by markedAtDraw with
representation, message inclusion and PriorRelease. No UpperRows or
global equality of releases is assumed. This yields AtDraw, without
supplying the separate UpperRows field of any stronger interface.
