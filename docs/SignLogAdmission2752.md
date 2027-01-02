# Admission and unchanged programs for the failure-log signer

[SignLogAdmission2752.lean](../src/SignLogAdmission2752.lean) uses the
[redesigned signer image](../src/SignLogImage2752.lean) in
`Alias29.U2752.SignerLog.sub`. The signature remains 2,752 bytes.
`sub_admission` checks the fixed layout and the individual program
size limits. `sub_bytes` sums code and data across the three programs.

| Program | Bytes |
|---|---:|
| Keygen | 2,856 |
| Failure-log signer | 72,984 |
| Verifier | 114,992 |
| **Total** | **190,832** |

## Evidence that carries over

- `keygen_run` and `verify_run` identify the full oracle programs with
  those of [`images2752`](../src/Images2752.lean). Thus outputs, cycles
  and compression counts agree for the same inputs, including failed
  verifier runs.
- `keygen_moment` uses the [direct keygen moment](../src/HonestDirectMoments.lean)
  to remove the downstream signing computation before substituting
  the unchanged program.
- `key_local` transports the entry steps, tree simulation and final
  path for each key. `keyEvidence` retains the original plan, fallback,
  budgets and query table.
- `verify_cycles`, `verify_compressions` and `verify_path` reuse the
  verifier bounds and execution paths. `verify_issued` reuses acceptance
  for the same wire, digest query and validity predicate.

## Reaching the first scan

[Startup.with_data](../src/SignLogFirstScan2752.lean) starts at
`0x1114` with the selected tree, relocated records, completed count
tables and the two stored tokens. It checks one seed query and
reaches the first live scan with an empty failure history and the
saved tree, count tables and payload in `VisitData.inv`.

At this scan both the index and PAID are zero. The installed
[cap helper](../src/SignLogCapResume2752.lean) sets the scan limit to
`2^25`, and the [guard](../src/SignLogCapGuard2752.lean) admits this
state. The index 26 in `Live'` comes from the shared invariant
`history.length + k = 26`. The [retry test](../src/SignLogCapSlots2752.lean)
on this image requires PAID below 15.

The [narrowing loop](../src/SignLogNarrow2752.lean) takes 3,589
ordinary steps. The [seed and header](../src/SignLogFirstScanSeed2752.lean)
take 19 ordinary steps, one HASH, ten stores and setup instructions,
then 33 reload and test steps. From the second count return, this
totals 3,652 instructions, 3,781 cycles and one compression. The
interpreter equality and the fixed segment end at the same state.

The loader initializes the count word at `0x58200` to zero. It
lies in the gap between bitmap regions. The caller must show that
the earlier startup code preserved this word through the second
count return. This interval preserves it through scan admission.

## Remaining inputs to the certificate

`SignerLog.certificate_of_paths` specializes [the generic assembly](../src/Assembly2752.lean).
It takes `KeyEvidence images2752 A`, `MachineEvidence sub Salt Body ordinary`,
`AverageEvidence sub` and `sub.Security`. In particular the signing trace,
cycle bound, issued buffers, average cost and failure bounds must be
established for the redesigned submission. This theorem leaves those
inputs explicit and makes no claim that the two signers return the
same signatures.
