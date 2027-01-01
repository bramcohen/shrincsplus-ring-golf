# Source audit of CERT.2.ASM

## Fixed-loop route superseded

The earlier `SignLogMarkTail2752.ActualCover` for fixed-loop
`gaveUp` is refuted by the installed trace in
[SignLogFixedCover2752](SignLogFixedCover2752.md). Supersede any
CERT.2 dependency on that statement with the capped route in
[SignLogCappedCrosswalk2752](SignLogCappedCrosswalk2752.md).
The audit below already follows `CapActualCover` through
`installedActualCover`. Its mentions of `ActualCover` identify the
retired branch of the proof, and its capped source verdict stands.

**SOUND at the wrapper interface**, independently reviewed at
`5e2577d36afa88b01fe163f0062f460fb95efcdc`.
The declaration is
`Alias29.U2752.images2752_complete_capped : Alias29.U2752.images2752.Completeness`
in SignLogCompleteRows2752. It takes no arguments. The module on
main at the audit base still exposes the earlier
`images2752_complete_rows`, so use the recorded leaf revision.

## Proof application

The new import SignLogOwnerPhysicalRows2752 reaches
SignLogS11Owner2752, which imports both SignLogS11Complete2752
and SignLogUpperAssembly2752. The wrapper passes the closed
`SignerLog.CapIssue.installedStatement` to `completeOfCappedRows`.
It also applies `InstalledRows.rows_of_returned` to two closed
producers. `LogCap.BootProof.topAgreement` turns the same successful
root result into the requisite returned tree. `InstalledRows.physicalOwners`
supplies the owner predicate at every key and message. The result
is the capped row statement quantified over keys, messages and
marks. There is no use of the earlier HasRows or ActualCover inputs.

The assembly specializes `images2752_complete_log` at
`budgetOf (tie 0)` and constructs the path for each actual key
using `tie sk`, the budget equality by reflexivity and
`tie_hm sk`. The same wire, query and acceptance predicate are
used for installed issuance and verification. Issuance is the
2^25 fuel and 15-position instance. `SignerLog.sub_eq` is reflexive
and fixes the image at images2752. The key-loss input uses
`KeygenTie.plan`. The capped tail's `capPlan` has the same tree,
narrowed pair and plan fields, so its conclusion applies
definitionally. The tail joins `installedStages`, the supplied
capped rows and `installedActualCover` at the same signer sub,
visit and S. Its 1/2^395 bound has the event and quantifiers that
`images2752_complete_log` expects. The original frame budget and
key-loss weakening remain in that consumer.

This is the same application as the route through
`installedCompleteOfPhysicalOwners` after unfolding its two
assembly wrappers. The source does not discharge completeness
for a different signer or by replacing a requirement with an
argument. The legacy conditional theorem remains in the file
and is separate from this leaf.

## Checklist reconciliation

Check against the ledger at `5e1514e33`.

| Current entry | Verified source |
|---|---|
| CERT.2.1 | The assembly uses the concrete tie, tie_fits, path_of_tie_at and tie_hm. Its checklist producer keygen_tie_and_budget remains unrecorded. |
| CERT.2.2 | The existential witness at `dedf8776f6` is in **Top2752LostBound**. The checklist names Uniform2752KeyFailure. The assembly supplies the four components directly from the same providers. |
| CERT.2.3.2 | The installed Statement, used directly, matches the issued_signing_sound wrapper at `dedf8776f6`. |
| CERT.2.3.3 | Signer.IssueWire.verify uses the same triple and supplies issued_verify_sound. |

The four recorded edges omit the capped stage model, returned
physical rows and capped actual cover. These are closed source
producers on the reviewed branch, but the checklist has no
corresponding leaf IDs for them. Add or explicitly map those
suppliers before treating the assembly row as a closed checklist
dependency list. The earlier HasRows and ActualCover statements
do not describe these providers. See the
[route crosswalk](SignLogCappedCrosswalk2752.md) for the distinction.

The source-closure scanner traversed 11,191 tracked files with
137 external imports and 53 token hits, including the three
implemented_by attributes in Alias29RvTactic. This establishes
a packaging concern at the reviewed revision. The lexical hits
include comments, so they do not identify axioms used by the
theorem. The leaf contains a print-axioms query. A VM receipt of
that query and the independently checked package remain open.

W17 audit · stage 2 source evidence · 0 μG, 0 production B and
0 measured seconds saved.
