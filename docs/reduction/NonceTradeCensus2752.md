# Cost changes for the nonce, source and Product work

This index backfills the resource estimates outside the section 5
proof census. All rows are conditional measurement estimates at
stage 2, including where a separate supporting argument is written
on paper. The stage 3 labels in NonceIndent2752 refer to the
argument only. References are on bramcohen/astra-w22-nonce unless
indicated. Byte and time columns are changes, with a negative sign
for savings. Zero seconds means no time credit.

| ID | Scope and proposal | Stage | Owner | Risk | Evidence | μG | Δ B | Δ s |
|---|---|---:|---|---|---|---:|---:|---:|
| W22.N9 | 5.10.2.3 group nonce files | 2 | astra-w22 | med | NonceBundle2752 62fcb4bf7 | 0 | −66415 | −80 proxy |
| W22.N10 | G3.3 remove rank constructor after N9 | 2 | astra-w22 | med | NonceRankPrune2752 09513678a | 0 | −3529 | 0 |
| W22.N11 | G3.3 repair splice callers after N10 | 2 | astra-w22 | med | NonceSpliceClosure2752 69ec742f1 | 0 | −4000 | 0 |
| W22.Nspace | 10.4.5 S internal spaces | 2 | astra-w22 | med | NonceSpacing2752 9a50903ef | 0 | −153852 | 0 |
| W22.ND | 10.4.5 S internal names | 2 | astra-w22 | high | NonceNames2752 fcd5ddcb4 | 0 | −41714 | 0 |
| W22.HP | 10.4.5 S trim profiling | 2 | astra-w22 | med | NonceHeaders2752 348288344 | 0 | −35000 | 0 |
| W22.HC | 10.4.5 S noncomputable sections with O | 2 | astra-w22 | med | NonceHeaderOrder2752 b9e1cbe4a | 0 | −9386 | 0 |
| W22.AH | 10.4.5 S old Alt branches | 2 | astra-w22 | med | NonceAltBranches2752 475e630e9 | 0 | −14000 | 0 |
| W22.DB19 | 10.4.5 S obsolete namespaces | 2 | astra-w22 | high | NonceDeadBranches2752 eba423c02 | 0 | −12000 | 0 |
| W22.IN1 | 10.4.5 S indentation | 2 | astra-w22 | high | NonceIndent2752 c8cd36270 | 0 | −108904 | 0 |
| W22.PS | Product stride alternative to RS | 2 | astra-w22 | high | NonceProductStride2752 657f0d44e | 0 | +12000 | 0 |
| W22.PD | Product dense sums within PC | 2 | astra-w22 | high | NonceProductDense2752 0e28f3032 | 0 | +8000 | 0 |

For W22.SH1 through W22.SH5, W22.SR and W22.IN2 use the seven
[post-bypass rows](NonceSignerRuns2752.md) at 793738c32, updating
7.10.1.7 after 7.10.1.12. They replace the earlier four-root estimates.

Keep G3.3 separate from S. Use the revised S amounts and exclusions
in GateVerdict2752 at 57ef9441c on bramcohen/astra-w23-census.
Do not add a row already present in that balance. IN1 and DB19
need repricing for overlap on the final retained declarations.
For Product use the combined budget of ReaderCombined2752 at
0b121828e on bramcohen/astra-w21-measure if adopting PC.
It already covers PD and uses RS instead of PS. No standalone
timing sensitivity is a measured reduction in Lean.
