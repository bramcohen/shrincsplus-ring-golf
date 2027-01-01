# CERT.2 risk read for #556

Measured by source inspection of main d4d8c01e08 (docs/lean/checklist.toml,
SignLogCompleteRows2752 and its inputs) and the integration sources at
7eb999adb9. All loop constants below are measured from the definitions.
Verdicts are estimates of statement plausibility. No build or independent
proof certification is claimed.

**Recommendation.** Reconcile the checklist with SignLogS11Complete2752
before assigning further proofs of the old tail. Its completeOfCappedRows
uses images2752_complete_log with cap_tail_le directly. SignLogOwnerComplete2752
supplies installedCompleteOfPhysicalOwners, reused as installed_completeness
in SignLogCompleteAssembly2752. These are integration references. The
conclusion of that route does not imply the premises of images2752_complete_rows.

## CERT.2.2 — yes, matching witnesses in source

Top2752LostBound supplies D_lost, covers_lost, draws_lost and onMiss_lost.
SignLogS11Complete2752 specializes all of them at KeygenTie.plan using
KeygenTie.narrow and KeygenTie.model sk. The main risk is a tree mismatch
at the retry boundary. EmptyRoot concerns the whole plan miss. A first-pass
retry alone cannot justify zero delivered at the root. onMiss_lost uses
recover_confluence in precisely that branch.

## CERT.2.3 — yes, with shared parameters

For .1 take Signer.IssueWire.wire, Issued.SplitSalt.ask and
Signer.IssueWire.accepts. For .2 use SignerLog.CapIssue.installedStatement
with fuel 2^25 and slots 15. For .3 Signer.IssueWire.verify has the
unconditional verifier role, including arbitrary public keys. sub_eq in
SignLogImage2752 is reflexive. The most likely failure is instantiating
the signing claim at the old 26 slots from SignLogIssuance2752.
SignLogCompleteRows2752 leaves slots implicit and independent of the
tail constants. Its signing premise permits 15.

## CERT.2.4 — plausible as a separate stronger row obligation, open here

HasRows in SignLogKeyTail2752 allows enlargement of each initial table.
ActiveRows demands FirstPass at every ReadyPhys successor state for each
eligible stage, including every replacement w. The most likely failure
is coverage of histories beyond the moving limit. ActiveCappedRows.first
in SignLogCapTail2752 has an Active guard and a ReadyCap premise. Enlarging
the table cannot supply the missing guard. A proof using the uncapped
interface needs a row argument even for such extra histories, or a
reason they cannot be ready. No counterexample to FirstPass claimed.

## CERT.2.5 — doubtful as written, highest risk

ActualCover in SignLogMarkTail2752 requires that whenever the root is
present and signing fails, RetryPrefix.gaveUp holds with fuel 2^25 and
26 payments. installedActualCover in SignLogA5Actual2752 proves
CapActualCover. In SignLogCapPrefix2752 the latter loop continues only
while j < 15 and i < 2^25 - j * 2^21.

The likely failure is a successful visit after the installed cutoff.
For example, after 15 consecutive paid failures the capped loop stops.
The fixed loop still has 11 payment slots and 2^25 - 15 scans by exact
subtraction. A next selected success separates the two predicates.
This is a control-flow test, not a concrete counterexample for the
installed job. Realizability with one hash, a successful root and the
specified selection history remains a gap. No such implication is needed
by the capped completeness route.
