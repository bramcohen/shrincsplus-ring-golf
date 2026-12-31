# Paired import pilot preregistration

Main at 694d149eae4f29ead38bd86b076c416da6baa681 contains only five of the seven W22.I3 entries. Compare that control to the five-header variant with this identical list on both sides.

```
Alias29PortProb Expand Uniform2752CoupledExchange Uniform2752PlayerPathCount Uniform2752SpillTail Uniform2752MarkedTail Uniform2752ReaderExchange
```

For the complete seven-entry comparison, both sides must also contain ReaderPMCopies2752 and ReaderPMTuple2752. Use unchanged source blobs 2f5af19b89156b37e77f6ce19a9fe98805681512 and 63c59809de7bcff8bee847d523d506fced2b60b9 from f39df76ba for this control. Use this list.

```
Alias29PortProb Expand Uniform2752CoupledExchange Uniform2752PlayerPathCount Uniform2752SpillTail ReaderPMCopies2752 ReaderPMTuple2752 Uniform2752MarkedTail Uniform2752ReaderExchange
```

Every entry has exactly one import, Mathlib. The proposed treatment replaces it by two ordinary imports, Mathlib.Tactic followed by Mathlib.Data.Nat.Bitwise, at +39 bytes each. The final two probes are unchanged clients, with just Uniform2752SpillTail and Uniform2752CoupledExchange respectively as their imports. Both therefore lose the umbrella. No downstream repairs from W22.I12 are in these probe closures. No theorem statement or proof change. A successful pilot says nothing about clients outside this list.

## Predictions fixed before editing

Use treatment minus control. From W22.I3 at 0a92e9c62 use the pooled component contrasts as predictions for each individual launch. Predict −0.31 user s, −0.22 system s, −0.53 CPU s and −2913959936 bytes peak RSS per process. This last quantity is the difference of the pooled RSS medians, not an aggregate peak. The new paired experiment tests whether those confounded contrasts transfer.

| ID | Stage | Owner | Risk | Evidence | μG | ΔB | User s | System s | CPU s |
|---|---:|---|---|---|---:|---:|---:|---:|---:|
| W22.I14 five entries and two clients | 2 | astra-w22 | high | W22.I3 | 0 | +195 | −2.17 | −1.54 | −3.71 |
| W22.I15 seven entries and two clients | 2 | astra-w22 | high | W22.I3 | 0 | +273 | −2.79 | −1.98 | −4.77 |

These are overlapping experiments. Credit neither to the schedule. Primary queues the two arms at equal priority. Keep dependencies, worker configuration and probe order fixed. Pair successful actual compilations by module. Report individual user, system, CPU and RSS differences, sum CPU across matched modules and take the median paired RSS difference. Preserve elapsed, page reclaims and faults if available. Record order and cache status. Exclude cache hits without fresh timing and flag incomplete pairs, errors or missing clients explicitly. Do not count failed checks as savings. Inspect axiom outputs where present. No additional declarations or diagnostic commands are part of the comparison.

## Measurement copy for cache hits

A read-only check of the queue cache before comparison found entries for the five shared controls and both clients. The launcher can link an existing object without recording a new per-module timing. For W22.I15 use matched copies of the clean control and treatment with the identical trailing line comment on all seven entries in each arm. This changes the source trace in both arms and propagates to both unchanged clients. The header contrast, predictions and scoring remain exactly as registered. Check the manifest state for every probe. Use the seven-probe subset for W22.I14 only if requested. Exclude the synthetic import wrapper from both totals. Do not clear caches.
