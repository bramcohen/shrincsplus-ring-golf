# Which proofs apply to the capped 2,752-byte submission?

Take S = submission Keygen.Image2752.image SignerLog.image Verifier.image
with the **15-payment** image and C = 502029. The instruction digest is
eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3.
The comparison point d6987c08c1 has two other signers. Its
[images2752](../../src/Images2752.lean) uses Signer.image and its
[SignerLog.sub](../../src/SignLogImage2752.lean) uses the 26-payment
log (955d7e95…). The two logs have the same length and differ at
80 words. Hereafter use the split SignLogCode2752 and SignLogImage2752
definitions with SignerLog.sub = S. Rebuild every consumer. The split
alone leaves the choice of images2752 to Images2752.

TRANSFER below means an application or a change of parameters with
the indicated premises. MISSING identifies an input still needed for
a closed proof. This is a statement audit, with no claim that all
downstream files have built together.

## [Certificate](../../src/ShrincsGolf/Statements.lean) at S

| Field | Status | Argument |
|---|---|---|
| admission | TRANSFER | [sub_admission](../../src/SignLogAdmission2752.lean) uses the image bounds. Same payload and 8006 words give the same byte count. |
| completeness | MISSING | Need S11 for every issued result and A5 for absent results. See below. |
| compressionBudgets | TRANSFER keygen, MISSING sign | Rewrite by SignerLog.keygen_moment then apply [moment_2752](../../src/Top2752KeygenTieFull.lean). The equality first takes the keygen marginal. Supply [AverageSign](../../src/SignAverageMoment.lean) for each secret with m ↦ S.run .sign (sk,m), or prove the moment directly. The worst-case cycle ledger gives no such estimate. |
| verificationCycles | TRANSFER | First projection of V below. |
| verificationCycleLimit | TRANSFER | Second conjunct of V, 502029 ≤ 550400. |
| verificationCompressionLimit | TRANSFER | Third conjunct of V. |
| security | MISSING | The log reader and retained inequalities specialize to S. Their physical hypotheses and the final reader conversion need separate checks below. |
| termination | TRANSFER keygen and verify, MISSING sign | Use [LogCap.termination](../../src/SignLogCapTermination2752.lean) with the key evidence, Local for all inputs and the last conjunct of V. |

Here V is [Verifier.LayerBudget.limits_proved](../../src/VerifierLimits2752.lean)
Keygen.Image2752.image SignerLog.image. For keygen apply
SignerLog.keyEvidence to KeygenTie.keyEvidence and use
Keygen.total_and_terminates on its path and fits. This also gives
the key output needed below. Equivalently rewrite SignerLog.keygen_run
and use total_2752. These transports use unchanged sizes, layout and
the selected program only.

Construct the eight fields directly. [MachineEvidence](../../src/Assembly2752.lean)
in SignerLog.certificate_of_paths asks for SignLoop.Checked and
sign_room with the same fuel and slots as issue. Local does not
inhabit that field. In particular the price evaluation at 2²²,15
does not permit replacing the initial scan counter 2²⁵ by 2²².

## Local for every h and x

Fix **any** hash function h and signing input x, including keys on
the lost event. Choose predicates ready i j t and pay i j t for
this h,x. The counters count completed scans and earlier paid retries
at the start of the current scan. Both predicates must imply
Active(i,j), i.e. j < 15 and i + 2²¹ j < 2²⁵. Write Cut(i,j,t) for
ready i j t or (inactive at i,j and t.pc = 0x136c).

Use [FixedSegment](../../src/VerificationFixedHash.lean) on S.image .sign
with the same h throughout. Each row may instead close execution within
its two bounds. A closed segment need not issue a valid signature.

| Start | Required continuation if still open | Blocks | Ordinary cycles |
|---|---|---:|---:|
| initialState S .sign x | ready 0 0 | 650000 | 4415500000 |
| every ready i j t | Cut(i+1,j) or pay i j | 1 | 470 |
| every pay i j t | Cut(i+1,j+1) | 9000000 | 2830000000 |
| every state at 0x136c | False | 0 | 3 |

Include startup failures in the first row, blocked picks and skip in
the second, and all paid outcomes including packing and final halt in
the third. The fourth has no reachability premise. Preserve the actual
saved index and payment count across the retry. For example,
[AfterWrite.finish](../../src/SignLogCapResume2752.lean) spends 0,37
*inside* the paid row given Windows, pc, base, index range, memory
equalities and ready on active reentry. Installed code windows alone
give none of the entry or continuation invariants.

LogCap.bounds pays for a moving scan limit. The initial allowance in
each ledger is entry + 2²⁵ scans + one attempt + 14 times
(attempt − 2²¹ scans) + finish. This gives 139844304 blocks and
48837822880 ordinary cycles including finish slack, hence 67017582400
cycles. Local.terminates and Local.not_unfinished remove interpreter
exhaustion pointwise. They still allow non-successful terminal states.

## Completeness, A4, A5 and cutoff

Use [completeness_of_lost_key_run](../../src/Uniform2754CompletenessLostKeyRun.lean)
at S. Its four inputs separate as follows.

1. **TRANSFER** keygen totality as above.
2. **MISSING** S11. For every h, sk, m, generated pk and returned sig
   prove successful verification, including on lost keys. Use
   [verify_sign](../../src/IssuedSignatures.lean), V and
   [IssueWire.verify](../../src/SignIssueWire2752.lean) transported
   by SignerLog.verify_issued. The wire and verifier are unchanged.
   [Capped issuance](SignLogCapIssuance2752.md) needs the actual boot,
   selected path, retry history and final bytes against that pk.
   Index remaining fuel by 2²⁵−i and slots by 15−j. Keep i as the
   absolute salt offset and check the moving guard even with fuel left.
   Where that note writes images2752 use S throughout.
3. **TRANSFER** A4. [LostBound.keygenTie_lost_bound](../../src/Top2752LostBound.lean)
   holds for each sk at 717/2¹⁴². KeygenTie.plan.lost tests the same
   narrowed tree miss as capPlan.lost by unfolding both plans.
   It contains no signing call. Use this theorem directly even when
   a convenience constructor requests the underlying draw witnesses.
4. **MISSING** A5. Instantiate [cap_tail_le](../../src/SignLogCapTail2752.lean)
   with sub = S. Unfold CostBound.joint to obtain precisely the event
   lost = false and absent signing output, in order under one oracle,
   at most 1/2³⁹⁵ per fixed sk,m. This needs CapStageModel,
   HasCappedRows for every mark, and CapActualCover for this same run.
   On bramcohen/w8-cap-active, src/SignLogCapActiveTail2752.lean gives
   physical_stages and reduces the other two to PhysicalRows for each
   covered finite domain and BootPaths for each sk,m. Carry those
   declarations over with their capped submission definition. The
   reductions leave the physical witnesses to supply.

The total is bounded by 717/2¹⁴² + 2²⁵⁶/2³⁹⁵ = 725/2¹⁴² < 2⁻¹²⁸.
Only A5 is summed over messages. This route has no signing moment
premise for completeness.

**LogCutoff does not transfer.** On bramcohen/w12-log-cutoff,
docs/reduction/LogCutoff2752.md prices absence on the 26-payment
schedule. Its completed continuation can still find a result after
the capped run has already rejected. For instance at j = 14 the
next scan index must be below 2²², and the fifteenth failed payment
ends the run regardless of i. Neither old fuel exhaustion nor an
interpreter timeout is necessary. Use the capped stopping argument
above for guard exits. Local excludes interpreter exhaustion if
proved. It cannot establish that every other absent result on a good
key is accounted for by the stopped model.

## Reader and retained inputs

* **TRANSFER** [logWin and logDomain](../../src/Uniform2752ReaderLog.lean)
  by rebuilding with S. For each adversary first form D as the union
  of Bank.book, InstallGame.domain (machinePrograms S) a, all request
  (σ sk) j, all lifted footprints of S.everyMessageSucceeds sk and
  any extra preparation coordinates. The indices are finite. This
  supplies domain, sites and covers by inclusion. Choose the actual
  σ before this union and prepare the reader on this D.
* **TRANSFER conditional on completeness**.
  [retained_transfer](../../src/Uniform2752ReaderLogAssembly.lean)
  now bounds logWin by FAILURE + biasFactor times installed S at
  these sites. Do not substitute a retained trial prepared for a
  different program or silently enlarge a domain after conditioning.
  **MISSING** the corresponding installed-to-grid comparison for S.
  Parameter-only counting and price inequalities can be reused at
  unchanged parameters. The actual transcript, service and last
  writer have to match the capped retries, guard exits and issued bytes.
* **TRANSFER in the row specifications**. On bramcohen/w12-short-display,
  docs/reduction/ReaderShortListsLog2752.md treats both log versions.
  Fixed cells, carry and short-list estimates apply with the same
  separated operands and headers. **MISSING** a closed instance of
  preparedReader or physicalReader for S at each required a,Q.
  Supply all three UpperFacts and OwnerFacts, RowsPremise including
  joint support, tags representing the draw, usability and fullness,
  paid panels and GridBounds for each fallback choice. A fixed
  mask estimate alone does not identify the installed service.
* **TRANSFER only under equality**.
  [LogReader.ofRecord](../../src/Uniform2752ReaderLogRecord.lean)
  needs RowFactors for the chosen key record as well as
  images2752 = S. Constant rows admit a constant record by picking
  any representative secret and proving independence of both inputs.
  RowsPremise alone is weaker. If Images2752 selects the same
  SignerLog.image, the submission equality is reflexive. With the
  legacy signer it is **MISSING** and false by the code lengths.
  Equal sizes permit using the same adversary type but do not
  identify the experiment. Bind images2752 to S or instantiate the
  final security argument directly at S.
* [security_images2752](../../src/Uniform2752SecurityImages2752.lean)
  also takes numerical bounds and a raw keygen query floor. Those
  premises are independent of the signer, the latter by keygen_run.
  They remain required alongside the reader. The floor concerns
  calls, so a cycle upper bound cannot supply it.

## Reproduction

Run the [integer and image check](scripts/LogCapAlignment2752.py)
with python3 -I -B. It reads the split image if present. For the
80-word comparison pass the capped SignLogCode2752.lean and the
pre-split SignLogImage2752.lean as its two arguments. The digest
covers instruction words only. Program selection and proof premises
are separate checks.

The planned order is the split first, then selection of SignerLog.image
in Images2752 while preserving Signer.image in legacy2752. After both
changes run

    python3 -I -B docs/reduction/scripts/LogCapAlignment2752.py --require-rebind

This requires both source definitions to select the capped image and
checks the legacy selection. Without the flag the script also accepts
and labels the pre-split and intermediate states. Use --src to point
at another source directory. The positional image comparison is
independent of that selection check. This is a regression check on
literal definitions. At the final definitions the Lean equality
follows by unfolding both submissions and reflexivity.
