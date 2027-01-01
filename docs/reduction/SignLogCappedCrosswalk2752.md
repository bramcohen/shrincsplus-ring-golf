# CERT.2 checklist crosswalk for the installed proof

Paper dependency map for #556. Checklist from main 0b4d812b83.
Theorem names, arguments and constants measured by source inspection
at 7eb999adb9. No build or audit-status change implied.

Use the call in SignLogS11Complete2752.completeOfCappedRows as the
interface. The common consumer is images2752_complete_log. It never
asks for the hypotheses of the old images2752_complete_rows wrapper.

| Leaf | Supplier and argument in the installed call | Checklist action |
|---|---|---|
| CERT.2.1 | Top2752KeygenTieFull, budgetOf (tie 0), tie_fits 0, path_of_tie_at (tie sk) rfl (tie_hm sk) | Track the common budget and the local path at each sk. The equality proof is reflexivity here. |
| CERT.2.2 | Top2752LostBound, D_lost, covers_lost and draws_lost at KeygenTie.plan, onMiss_lost with narrow and model sk | Keep the witness statement. Record the specialization, including the tree model. |
| CERT.2.3.1 | Signer.IssueWire.wire, Issued.SplitSalt.ask and Signer.IssueWire.accepts | Use the same triple on both sides. |
| CERT.2.3.2 | SignLogS11Installed2752, SignerLog.CapIssue.installedStatement via statementOfReturned and signingOfReturned | Instantiate fuel 2^25, slots 15, conditional on generated public key. |
| CERT.2.3.3 | Signer.IssueWire.verify | Retain the universal public-key quantifier. |
| CERT.2.4 | SignLogUpperAssembly2752, InstalledRows.rows_of_returned applied to topAgreement.returned and InstalledRows.physicalOwners | Replace HasRows by ∀ sk m μ, HasCappedRows sub visit S sk m μ. See #578. |
| CERT.2.5 | SignLogA5Actual2752, LogCap.BootProof.installedActualCover | Replace ActualCover by ∀ sk m, CapActualCover sub visit sk m. Old implication false by #576. |
| Additional tail input | SignLogA5Tail2752, LogCap.BootProof.installedStages | Track ∀ sk m, CapStageModel sub visit S sk m. Neither row nor cover supplies this premise by itself. |
| CERT.2.ASM | SignLogOwnerComplete2752, installedCompleteOfPhysicalOwners | Track the closed completeness theorem and its actual call chain below. |

At the tail join use cap_tail_le installedStages rows installedActualCover.
The conclusion required by images2752_complete_log is the joint
probability of key loss flag false and sign output none bounded by
1/2^395 at every key and message. The key charge is separately weakened
to 2047/2^139. No division by a good-key probability occurs.

Starting from the consumer in SignLogCompleteAssembly2752, the certificate
completeness field uses installedCompleteOfPhysicalOwners directly.
SignerLog.sub_completeness uses sub_eq and supplies retained_transfer.
Expanding the former passes physicalOwners into installedCompleteOfOwnerRows,
which calls installedCompleteOfCappedRows with rows_of_returned. That
specializes completeOfCappedRows at installedStatement. Thus the stage,
row and cover arguments meet before the tail reaches the common consumer.
Checking the legacy wrapper alone cannot certify this path.
