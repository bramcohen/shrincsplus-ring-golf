# CERT.2.ASM capped completeness assembly audit

**Verdict SOUND by source inspection.** At
`5e2577d36afa88b01fe163f0062f460fb95efcdc` the audited declaration
is `Alias29.U2752.images2752_complete_capped :
Alias29.U2752.images2752.Completeness` in
`SignLogCompleteRows2752`. The declaration has no parameters. The
audit checks the assembly and alignment of its supplied premises.
It leaves the listed prerequisite leaves and VM checks open.

## Installed inputs

- `SignerLog.CapIssue.installedStatement` is built with
  `statementOfReturned` and `signingOfReturned`. The consumer
  instantiates fuel `2^25` and slots `15`. It passes
  `Signer.IssueWire.wire`, `Issued.SplitSalt.ask` and
  `Signer.IssueWire.accepts` into both issued facts. Issuance is
  quantified over every hash, secret key, message and generated
  public key, while `Signer.IssueWire.verify` applies to every
  hash, message and public key. This matches CERT.2.3.2 and
  CERT.2.3.3 and uses their shared wire premise CERT.2.3.1.
- For each key and message, `topAgreement sk m g p pair`
  supplies `Returned` from precisely the successful evaluation of
  `Top.root Top.scanFull sk` assumed by `rows_of_returned`.
  `physicalOwners` supplies its separate owner execution argument.
  `rows_of_returned` constructs the machine rows using that
  return-based launch supply and passes them to `rows_of_machine`.
  The result is `∀ sk m μ, HasCappedRows sub visit S sk m μ`,
  at the same installed stage map and visit function required by
  the capped tail.
- `cap_tail_le` additionally receives `installedStages` and
  `installedActualCover`. These supply `CapStageModel sub visit S`
  and `CapActualCover sub visit` for each key and message.
  The resulting probability is the joint event with key loss flag
  false and signer output none, bounded by `1 / 2^395` even if the
  good-key event has zero probability. The tail's `capPlan` and
  the consumer's `KeygenTie.plan` reduce to the same narrowed
  full-scan root with fallback `(0,0)` and `Alias29.Images.Pk.root`.
- The common budget is `KeygenTie.budgetOf (KeygenTie.tie 0)`.
  The numeric fields used by `budgetOf` in `tie sk` are independent
  of sk. Thus the reflexivity argument to `path_of_tie_at` is at
  that same budget for every key. `tie_fits 0` supplies the cycle
  bound, and `tie_hm sk` supplies the accounting inequality for
  each path, as required by CERT.2.1. The witness in CERT.2.2
  is supplied by `D_lost`, `covers_lost`, `draws_lost` and
  `onMiss_lost` at `KeygenTie.plan`, with `narrow` and
  `model sk` in the last application. The common consumer
  weakens the key loss bound to `2047 / 2^139` and passes the
  signing tail and `Submission.frames_only_budget.le` to
  `images2752_complete`.

## Candidate branch and consumers

The candidate branch tip
`7a483309664bdf16ce604733037e00f2bf084f63` moves the same
declaration to `SignLogOwnerComplete2752`. The proof unfolds
through `installedCompleteOfPhysicalOwners`,
`installedCompleteOfOwnerRows` and
`installedCompleteOfCappedRows` to the same application of
`completeOfCappedRows`, with the same returned proof and
`physicalOwners`. The theorem still has type
`Alias29.U2752.images2752.Completeness`.
`SignLogCompleteAssembly2752` uses it for the certificate's
completeness field and the installed transfer, rewriting by
`SignerLog.sub_eq` for the latter. The retained source revision
adds a `#print axioms` command for the moved declaration.
The checklist should point to `SignLogOwnerComplete2752` and
this revision if the moved version is selected for the bundle.
