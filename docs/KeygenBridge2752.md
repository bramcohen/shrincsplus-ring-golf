# Keygen from branchwise recovery

[KeygenTie.evidenceOfRecovery](../src/Top2752KeygenBridge.lean) produces
[KeyEvidence](../src/Assembly2752.lean) for the submitted 2,752-byte
image, conditional on `RecoveryRun`. This is the simulation of
[recover](../src/Top2752Recovery.lean) starting at the last frame on
a reachable retry. It must include both terminal outcomes and preserve
the output pointers. The [recovery induction](reduction/KeygenRecovery2752.md)
describes that remaining machine proof.

[The leaf walk](../src/HT3LeafSimKeygen.lean) and
[initial seek](../src/Top2752InitialSeek.lean) run first.
`first_reached` applies the [priced first pass](../src/Top2752ScanRoot.lean)
and carries its actual oracle outcome alongside the
[retry state](../src/Top2752ScanRetry.lean). The recovery proof can
therefore specialize any first-pass path invariant on this very branch.
A successful first pass takes the existing picked exit directly.

| Part of the scan | Step allowance | Block allowance | Cycles beyond 130 per block |
| --- | ---: | ---: | ---: |
| Leaves through setup | 29,276,211 | 380,723 | 37,602,250 |
| First pass | 2,027,799,506 | 59,570 | 8,111,198,024 |
| Recovery | 6,913,925,534 | 117,080 | 27,655,702,136 |

With entry, exit, the three final blocks and halt included,
`scan_total` gives a uniform ceiling of 35,876,961,407 cycles.
That leaves 32,842,515,329 cycles below the limit. The block allowances
here bound individual executions. The separate moment field of
`KeyEvidence` follows from the existing [model](../src/Top2752KeygenTie.lean)
and the exact footprint of the lifted tree.
