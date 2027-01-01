# R.12 — ordered winner rows still project the input start

Revision measured by git rev-parse on bramcohen/astra-w23-normalized
at 8d620b04119ddb59f280c9aecfd4ba244a2cfd93. The numerical widths
below are measured from Signing.salt and SaltWire.start at that revision.

## Projection through W

Fix input, d, f, hb and Q. Write g = offerInputs input f and
W = winnerOrdered input d f hb Q. For every member t there are
definitional equalities

    (directRows W hb t).signing.salt = (d.row t).signing.salt
    (directRows W hb t).signing.game = (d.row t).signing.game.

Expand the following record updates in order.

* NonceWinnerInstallation.winnerData replaces accepted by Wins D.
* NonceWinnerRanks.winnerOrdered applies paidOrderedData to that
  record and g. NonceOrderedData.orderedData writes only cache and
  quarterExam. NonceOwnerMarked.paidOrderedData then applies
  NonceReachedCatalog.withReachedCatalogBy, writing only catalog.
* NonceDirectCache.pinnedRow modifies input. NonceTopStep.scanInput
  writes pair and modifies input. directSource writes selector,
  rows and accepted in signing. NonceColumnMenu.build writes input.

In particular, computing the new catalog or Wins may read the salt
but neither writes it back. By winnerAccepted the digest must use
the winner predicate. By Signing.issue the opening takes config of
the projected game, starts of the projected salt and that digest.

## Counterexample to start identification even with ordered data

Fix a member t and a posterior target start u at message m. For
any d define d' by replacing row at each member v by the same row
with signing.salt updated at m to the 256-bit representation of
(u.val + 1) mod 2^92. Leave f, the member table, the decoder slots
and the posterior construction fixed. This is well typed because
SignedRow.signing and Signing.salt have no dependent evidence.

Suppose orderedData d g = d as in the winnerSpec input. Then
orderedData d' g = d' too. Indeed orderedTable reads the row only
via seed. ordinaryVector in NonceVectorRanks also reads only seed
from the row. Hence orderedCache is identical and so is the entire
quarterExam expression, which additionally uses seed and ordinaryHash.
Project the original ordering equality at cache and quarterExam and
apply orderedData_eq from NonceWinnerColumns. Alternatively start
with any d and order it first, since the same argument proves
idempotence.

Apply the projection above to winnerOrdered input d' f hb Q.
The new value fits without truncation and SaltWire.start reduces
it modulo 2^92. It differs from u because 2^92 does not divide one.
This works for every inhabited member type and every chosen target.
The ordering test and winner construction therefore do not imply
the start identification used in ReaderTagLeafProjection2752.

This refutes an input equality in that route. Distinct starts can
give the same opening, for example when no digest is accepted.
There is no claim that the modified d' preserves a supplied
ConcretePopulationSpec. In particular hfix can see genuine salt
addresses. NonceWinnerSpec.winnerSpec starts with S already supplied
and transports S.hfix and S.hmask. Using it to build the missing
pre-S source would assume the later witness. A producer tying the
original d.row to the posterior draw, or a direct proof of opening
equality bypassing start equality, is a gap. P/W consistency, common
actions, balance and coverage remain open past this failed test.

## Paid calls

Neither winnerOrdered nor paidOrderedData instantiates a Calls D.
Their signing input goes into offerInputs. In the winner modules
the occurrence in NonceWinnerSpec uses the population expression
paidFocusedCalls (D := domain a Q) (bank a Q). The definition in
ReaderPaidCylinder2752 takes base : Calls D and then a signing
input, and retains base.ht3. The bank inclusion supplies neither
argument. A common concrete base and application to the signing
input remain a separate gap at this revision.
