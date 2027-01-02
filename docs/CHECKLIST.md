# Checklist for the 2,752-byte submission

> **Live theorem checklist (root status):** [docs/lean/CHECKLIST.md](lean/CHECKLIST.md) | **Progress series:** [docs/lean/PROGRESS.md](lean/PROGRESS.md) (generated from [docs/lean/checklist.toml](lean/checklist.toml) and verified by `python3 -B tools/checklist.py --check`). Progress is tracked strictly over checked Lean leaves.

**The certificate and the submission gates remain open.** The target is one
Lean term of type `ShrincsGolf.Certificate Alias29.U2752.images2752 502029`
in a package that passes the [competition](https://github.com/Layr-Labs/shrincs.golf)
verifier. Four joint claims under 6.2.2 still need paper proofs for
milestone C. Milestone D requires an independent audit of those proofs
and of a replacement for the late bill. The existing late proof
uses about 520 MB of private modules, so [step 6.3](reduction/StepCensus2752.md#6-retained-interior-and-late-bills)
needs a smaller proof for the 32 MiB package. The remaining Lean inputs
must be validated together on the submitted images and the package
measured from a clean start.

| Question | Current evidence | What closes it |
|---|---|---|
| Is the candidate fixed? | [Images2752](../src/Images2752.lean) defines the three programs and proves admission. | Use that exact submission in every field. |
| Is the proof complete? | [Assembly2752Limits](../src/Assembly2752Limits.lean) gives a conditional certificate. | Supply the key generation, signing, average cost and security arguments with no open premises. |
| Do the components work together? | `low21` and the packed VM run supersede the earlier integration probes. | Check every required declaration and its axioms, then build the final root on the target images. |
| Does the package fit? | The source forecast depends on which suppliers remain. Cached runs leave the time gate indeterminate. | Count the actual files and measure clean build, export, replay and peak memory. |

## Candidate and certificate

The target is a stateless hash-based signature with a layered-ring few-time
signature and hypertrees. Each signature occupies **2,752 bytes**. The three
RV64 images occupy **190,832 bytes** in total. The source gate measures the
files submitted to the Lean verifier separately.

| Program | Image on `main` | Bytes |
|---|---|---:|
| Key generation | `Keygen.Image2752.image` | 2,856 |
| Signing | `SignerLog.image` | 72,984 |
| Verification | `Verifier.image` | 114,992 |

The [image definitions](../src/Images2752.lean) distinguish `images2752` from
`legacy2752`. They share the key generator, verifier and layout. The signer
differs. A proof about the sign program must use the correct image or provide
a theorem that transports the required property.

### Eight certificate fields

- [x] **Admission.** `images2752_signature`, `images2752_bytes` and
  `images2752_admission` in [Images2752](../src/Images2752.lean) fix the
  signature length and check program sizes and buffer layout.
- [ ] **Completeness.** Supply the key generation and signing paths, agreement
  with verification and the bound on honest failure for every secret key.
  See [the honest execution argument](../src/Assembly2752Limits.lean).
- [ ] **Compression budgets.** Supply the key generation and signing cost
  bounds for the concrete programs. Check the hypotheses of
  [KeyEvidence and AverageEvidence](../src/Assembly2752.lean).
- [x] **Verification cycles.** [`limits_proved`](../src/VerifierLimits2752.lean)
  bounds every verification run by 502,029 cycles, including rejecting runs.
- [x] **Verification cycle limit.** The same [theorem](../src/VerifierLimits2752.lean)
  proves the numerical comparison. At 200 cycles per signature byte the
  allowance is 550,400.
- [x] **Verification compression limit.** [VerifierBudget2752](../src/VerifierBudget2752.lean)
  and [VerifierLimits2752](../src/VerifierLimits2752.lean) establish the
  verification limit of 2,257 compressions.
- [ ] **Termination.** The verifier bound is available. Supply the key
  generation and signing bounds for every run, including failure paths,
  below the cycle limit of `2^36`.
- [ ] **Security.** The final assembly needs 22 inputs.
  Supply 14 for the reader, four for the low bill and four for the heavy
  bill to close
  [`images2752_security`](../src/SecurityClose2752.lean) on the target
  submission. Check that the final type is exactly `images2752.Security`.

### What the security assembly still consumes

[SecurityBands2752](../src/SecurityBands2752.lean) supplies the key generation
floor and offers two interfaces to the same security conclusion. The bills
interface needs a reader for each admissible adversary and query count,
a low bill of at most 10,375 μG and a high bill of at most 713.58 μG.
The bands interface expands the low bill into retained, joint and late
bounds. Do not count the two interfaces as separate obligations.

- [ ] Connect the physical reader, query order, nonce and verifier release
  to the quantified reader input. See [RootWitness2752](reduction/RootWitness2752.md).
- [ ] Supply the numerical bounds, including their table and comparison
  premises, to the chosen interface. The [end-to-end argument](reduction/EndToEnd2752.md)
  maps the suppliers to their consumers.
- [ ] Apply [`images2752_certificate`](../src/Assembly2752Limits.lean) to the
  four closed inputs. Its `_of` variant can use security conditional on
  completeness because the assembly proves completeness from the same
  evidence. Check the final declaration and its axiom report.

## Integration route

**Superseded jobs.** The queue records `int3m`, `int3n`, `exact7`,
`exactpatch`, `sheet7` and `minctl2` as withdrawn. The replacement work
uses `low21` at `bb78665fdc` for 25 low-side probes and the packed VM
run for the package. Check the replacement results separately. A
withdrawal gives no verdict on the proof.

### Earlier integration snapshot

The two superseded integration jobs used [`d567274d44`](https://github.com/bramcohen/shrincsplus-ring-golf/commit/d567274d446ca8cf5e1454e2cc4c305627e170eb).
The 41 distinct roots targeted overlapping dependency trees. The manifests
contain 8,520 and 8,970 modules respectively, with 8,296 in common and
9,194 in the union. These counts exclude preloaded dependencies. A probe
can exercise imports alone. Check for the actual compiled declaration and
its axiom report before treating a root as proved.

**Image boundary.** The [earlier integration revision](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d567274d446ca8cf5e1454e2cc4c305627e170eb/src/Images2752.lean)
uses `Signer.image` and totals 190,664 image bytes. This is the image set
called `legacy2752` on `main`. The A5 integration line carries the switch to
`SignerLog.image`.

- [ ] Include A5 in the packed submission before final validation. Recheck the signer,
  its consumers and the certificate against the same `images2752` definition.

### The 41 roots in the superseded jobs

A range includes both endpoints. For the scalar rows substitute each listed
cell for `{cell}` in `ProductScalar{cell}Cuts2752`.

| Job | Count | Root modules |
|---|---:|---|
| `int3m` | 1 | `Uniform2752HeavyBillParts` |
| | 6 | `Uniform2754ChainBinsPlane0` through `Uniform2754ChainBinsPlane5` |
| | 7 | `Uniform2754SmallAll` and `Uniform2754SmallReplay0` through `Uniform2754SmallReplay5` |
| | 1 | `SecurityBands2752` |
| | 6 | Scalar cells `11_16`, `12_16`, `13_32`, `14_32`, `16_16`, `17_16` |
| **Subtotal** | **21** | |
| `int3n` | 10 | Scalar cells `8_16`, `9_32`, `18_32`, `19_32`, `21_16`, `22_16`, `23_32`, `24_32`, `26_16`, `27_16` |
| | 1 | `SecurityClose2752` |
| | 3 | `Uniform2752FinalPTopsFixed`, `Uniform2752FinalPTopsFixedUA`, `Uniform2752FinalPTopsMask` |
| | 2 | `Uniform2752ReaderLogPrice`, `Uniform2752ReaderLogRecord` |
| | 2 | `Uniform2752SecurityInputs`, `Uniform2752SecurityInputsBands` |
| | 2 | `Uniform2752TopInputsComposed`, `Uniform2752FinalPProductScalarAllV2` |
| **Subtotal** | **20** | |

### Checks specific to the earlier integration revision

- **Width split.** [`9ab6d45d7`](https://github.com/bramcohen/shrincsplus-ring-golf/commit/9ab6d45d79903e2f32c3689a9c28a87c7468848d)
  splits the `WidthRun26` fit checks for B2 through B7 into 9, 20, 31,
  32, 25 and 21 row blocks. The 138 intervals cover rows 0 through 80
  once per group. Verify the row proofs, the joins into slices and the
  original consumer statements, including the separate wide checks.
- **Paired high words.** [PairedHighDirect](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d567274d446ca8cf5e1454e2cc4c305627e170eb/src/Uniform2754PairedHighDirect.lean)
  reuses `P2.z11` and `P2.z10` instead of recomputing the two packed
  words. The medium generator derives its first word from `P2.z11` and
  a literal suffix. Check the consumers of both generators. An equality
  between aliases alone does not check the table values.

- `hH1` reduced to script inputs ([Uniform2752HeavyBillParts.lean](../src/Uniform2752HeavyBillParts.lean)): the both side is proved with no hypotheses (`both_le`, 99.6 μG), and `hH1_of_inputs` needs only the four large-note rows (595.6 ≤ 713.6 μG). Every number in it matches its script; the two rows that had no replay now have [one](reduction/scripts/Uniform2752LargeRowsReplay.py).

## Stage counts

The [ready list](reduction/ReadyList2752.md) gives independent Lean transcription tasks and open mathematical obligations.

The [step census](reduction/StepCensus2752.md) is the detailed
work list. Each row below counts all numbered steps in that section, including
parents. A step can be a statement or a required input. A checked implication
can still have open premises. Counting modules, probes or checked boxes gives
a different total.

The [A5 signer census](reduction/StepCensusA52752.md) covers all 530
section 7 IDs and adds 101 finer steps. Its 631 rows use separate source
snapshots. The totals and stages below follow the main census only.

| Section | 0 | 1 | 2 | 3 | 4 | 5 | 6 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0. Scope | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 1 |
| 1. Security and its inputs | 0 | 0 | 0 | 0 | 199 | 132 | 482 | 813 |
| 2. Physical cache and menu | 0 | 0 | 10 | 0 | 132 | 189 | 0 | 331 |
| 3. Heavy bill | 0 | 0 | 24 | 0 | 271 | 197 | 25 | 517 |
| 4. Measure and lookup | 0 | 0 | 0 | 0 | 458 | 129 | 0 | 587 |
| 5. Nonce, injection and verifier release | 0 | 0 | 0 | 0 | 450 | 218 | 4 | 672 |
| 6. Retained, interior and late bills | 0 | 0 | 17 | 1 | 361 | 73 | 271 | 723 |
| 7. Image and signer | 0 | 0 | 7 | 0 | 123 | 356 | 44 | 530 |
| 8. Payment and ring read | 0 | 0 | 0 | 0 | 62 | 92 | 0 | 154 |
| 9. Comparisons between trials | 0 | 0 | 0 | 0 | 96 | 14 | 0 | 110 |
| 10. Source size | 0 | 0 | 28 | 0 | 195 | 7 | 0 | 230 |
| 11. Checking time | 0 | 0 | 24 | 0 | 195 | 3 | 1 | 223 |
| 12. Peak memory | 0 | 0 | 18 | 0 | 195 | 3 | 0 | 216 |
| **Total** | **0** | **0** | **128** | **1** | **2,738** | **1,413** | **827** | **5,107** |

[Stages](PROCESS.md#stages) run from 0 (stub), 1 (approach), 2 (estimate),
3 (paper written) and 4 (independent audit) to 5 (Lean written) and
6 (Lean validated on `main`). For a measurement, stage 6 means the run
has been checked. A branch build alone cannot promote a proof to stage 6.

**Five proof steps block milestone D.** Of the 4,982 proof steps,
four are at stage 2 (6.2.2.10–13), one is at stage 3 (6.3),
2,738 are at stage 4, 1,413 at stage 5 and 826 at stage 6.
Of 125 measurement rows, 124 are at stage 2 and one is at stage 6. The 54 supplier checks and 71 submission checks
include shared and parent measurements. They need not each run separately.

## Submission gates

### Source size

| Gate | Evidence | Limit | Status |
|---|---|---:|---|
| Source size | [ForecastSplit2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f7cc838a29ec65f5d9c950fef316dc48747c5e58/docs/reduction/ForecastSplit2752.md) assigns 0 B to verified as-built files, 1,920,786 B to written but unintegrated files and 32,361,423 B to projected or unresolved charges. The [writing plan](reduction/WritingPlan2752.md#priority-table) ranks potential savings. | 33,554,432 B | **34,282,209 B forecast, 727,777 B over** |
| File count | `pack41` gives 957 entries. | 1,000 entries | **43 entries spare.** Checking time remains uncertified. |
| Checking time | The [writing plan](reduction/WritingPlan2752.md#reading-the-time-ranges) gives conditional CPU ranges. | Under 36,000 wall seconds | Clean build, export and replay pending. |

The forecast counts a file as verified as built only when its full raw
charge, name, size and digest match the earlier 41-root manifest. Discounted
charges can include existing code. The unresolved amount therefore
cannot measure how much Lean remains to write.

**The separate census forecast is 35,357,969 bytes, or 1,803,537 bytes
over the 32 MiB cap.** It assumes that `allreplay1`, `sheet1` and
`cacheall1` all pass and that their replacements work together in the
final import graph. All three checks remain pending. The high-side
`sheet1` build is running. The low-side `allreplay1` and combined cache
`cacheall1` builds are queued.

| Full-route census scenario | Forecast bytes | Bytes over 33,554,432 |
|---|---:|---:|
| Both supplier sets omitted, before accounting for replacements | 35,110,484 | 1,556,052 |
| Both original supplier sets retained | 36,421,478 | 2,867,046 |
| Both written replacements included | **35,357,969** | **1,803,537** |

The census calculation in `SheetCosts2752` at `a5f17f5ab1` prices the
`replayQ` and `scheduled109` replacements together. The original suppliers
occupy 1,900,829 raw bytes. The low side uses 238,701 bytes and the high
side 121,037 bytes, counting shared support once. Caller edits save 906
bytes, leaving 358,832 raw bytes. Applying the census factor
`(341/467) × (4411/4670)` to that total gives 247,485 forecast bytes
after rounding. Adding this to 35,110,484 gives the census estimate.
The width split and packed words earn no further saving in this calculation.

- [ ] Materialize the selected imports, generated sources, adapters,
  `Solution.lean` and `claim.json` from a clean checkout. Count each shared
  file once and retain a digest per deployed file.
- [ ] Check the [packaging limits](reduction/PackageLimits2752.md) together.
  Total source must be at most 33,554,432 bytes (32 MiB), with at most
  1,000 entries including directories. Each file must fit in 8,388,608 bytes
  and `claim.json` in 512 bytes.

### Checking time and memory

**Time is indeterminate. A clean rerun is pending.** Cached logs omit work
required in a fresh build. Adding times across overlapping jobs also counts
some work twice. Neither calculation establishes the time gate.

- [ ] On the same packaged revision, measure elapsed time on two CPUs from
  a clean start through build, export and successful fresh kernel replay.
  The [measurement protocol](reduction/MeasurementProtocol2752.md) requires
  an elapsed time below 36,000 seconds. Keep phase times, exit status and the
  cache record with the result.
- [ ] Measure aggregate peak memory in that run, including mapped files
  and concurrent workers. Require at most 24 GiB, no swap and no
  out-of-memory kills. A single module's peak cannot settle this gate.
- [ ] Check the exported theorem against the exact target, inspect its axiom
  dependencies and require successful comparator replay. Record the final
  source, time and memory evidence against the same manifest.

## Maintaining this checklist

Use the [project process](PROCESS.md) and the [step census](reduction/StepCensus2752.md)
to find a statement, its consumer and its evidence. Send new work to the
project lead for triage. Keep the relevant row and its supporting note in
sync with the code. Edit current facts in place and cite evidence for each
checked item. Git retains the history.

For build and contribution instructions see the [repository guide](../README.md)
and [contribution rules](../CONTRIBUTING.md), with [a starting prompt for AI agents](CONTRIBUTING_AGENTS.md). The [reduction index](reduction/README.md),
[glossary](GLOSSARY.md), [carried arguments](CARRIED_ARGUMENTS.md) and
[generated table inventory](../tables/README.md) give the supporting detail.