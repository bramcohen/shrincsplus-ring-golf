# Final assembly of images2752.Security (2,752)

Base: `bramcohen/int3-signerlog` at `d475851dc8`, which is int3m `d567274d44` plus the
`SignerLog.image` switch. Census rows are from `docs/reduction/StepCensus2752.md` on main. Stages
follow the census: 4 means the paper is audited, 5 means the Lean is written, and 6 means the Lean
is validated.

## Goal

[SecurityClose2752](../../src/SecurityClose2752.lean) `images2752_security` takes four inputs: `R`,
`hM1`, `hH1` and `hkg` (census 1). The rank-step instance is discharged by
`rankStepHoldsNarrow_fact` in `Uniform2752FinalPProductRankSlicesAll` (1.6.1). The module
[Uniform2752FinalAssembly2752](../../src/Uniform2752FinalAssembly2752.lean) composes every
proved producer below. It states each leftover gap as one field of a `Prop` structure, so that the
number of named inputs can be read off the statement.

## Proved producers (no inputs left)

| Input | Producer | Census |
|---|---|---|
| hkg | `KeygenFloor.hkg` (Uniform2752KeygenPrefix) | 1.4, stage 6 |
| image identity for R | `SignerLog.sub_eq : sub = images2752 := rfl` (SignLogImage2752) | 1.5, stage 6 |
| late (for hM1) | `lateSum2752 : lateSum ≤ 1144` (Uniform2752LatePort) | 6.3, stage 6 |
| hM1 from retain, joint, late | `images2752_low_bill_of_bands` (LowBalance2752) | 6.4, stage 6 |
| hH1 from four estimates | `LargePort.heavy_of_retained` (Uniform2752LargeRetained), through `heavy_of_pointwise` at `p := direct`, which instantiates `Physical direct` and `Arithmetic direct` | 3.5, stage 6 |
| R from a LogReader | `LogReader.ofRecord … SignerLog.sub_eq.symm` (Uniform2752ReaderLogRecord) | 1.1.2, stage 5 |
| LogReader from premises | `ReaderCharge.Log.physicalReader` (Uniform2752ReaderLogAssembly) | 1.1.1, stage 5 |

## Remaining gaps

hM1 side, in the structure `LowGaps` (3 fields):

| Field | Statement | Census | Stage | Branch with work |
|---|---|---|---|---|
| `rows` | `CommonPairRows`: `commonPairRow t ≤ pairCap t` at the 26 charged loads | 6.1.1 | 5 | astra-w23-source 275c88ebb6 |
| `terminal` | `dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906/10^6` | 6.1.2–6.1.4 | 4–5 | astra-w23-source 275c88ebb6 |
| `joint` | `2^20 · totalCost exactRows ≤ 2530580843`; producer `Bands.joint_of_kernel` needs a kernel and schedule with `pos`, `dom`, `Sound` and `Certified` | 6.2.1–6.2.4 (6.2.2 high risk) | 4 | astra-w22-interior f403bea406 (support) |

hH1 side, in the structure `HeavyGaps` (4 fields, the premises of `heavy_of_retained`):

| Field | Statement | Census | Stage | Branch with work |
|---|---|---|---|---|
| `sweepRetained` | 78 live rows with q ≥ 46, including `sweepCharge` | 3.1 | 4 | none |
| `firstRetained` | 51 live rows with q < 46, j < 26, with `spillS` | 3.2 | 4 | w11-physical-supplier 2c1b0c3c05 (3.2.3) |
| `middleRetained` | 51 live rows, j ∈ [26, 36) | 3.3 (3.3.2 high risk) | 5 | astra-w20-heavy aa5d12e5ad |
| `finalDate` | 408 date cells with j ∈ [36, 44) | 3.4 | 5 | astra-w20-heavy aa5d12e5ad |

R side, in the structure `ReaderGaps a Q` for each admissible `a` and `Q` (13 fields: the
premises of `physicalReader` plus the record factors):

| Field | Census | Stage | Branch with work |
|---|---|---|---|
| `domain : logDomain a ⊆ D` | 1.1.1.3 | 4 | none |
| `ft`, `fs`, `fb` (UpperFacts at levels 3, 2, 1) | 1.1.1.5–7 (high risk) | 5 | astra-w17-reader-calls a4561e2197 |
| `fo` (OwnerFacts) | 1.1.1.8 (high risk) | 5 | astra-w19-r3o 37e1044fca |
| `rows : RowsPremise` | 1.1.1.9 | 4 | none |
| `T`, `rep`, `hu`, `full` (one tag law) | 1.1.1.11 (high risk) | 4 | none |
| `panels` | 1.1.1.12 | 4 | none |
| `bounds : GridBounds` | 1.1.1.13 (high risk) | 5 | astra-w22-nonce 90e738c019 |
| `transfer : logWin a Q ≤ FAILURE + …` | 1.1.1.14 (high risk) | 4 | none |
| `factors : RowFactors` | 1.1.1.10 | 4 | none (`fixedFactors` for constant rows) |

Total: 20 named inputs (3 + 4 + 13). Eleven census rows are high risk.

## Source closure

`SecurityClose2752` reaches 121 modules that are only in the private tree (17.7 MB). With their
private dependencies the count is 613 modules (340 MB). The lead's port plan batch2 already handles
all 121:

- 15 are recovered or added (0.59 MB).
- 61 drop out through redirects to `Shrink*` replacements.
- 45 drop out through the redirect of `Uniform2754ChainRimAccepted` to `ShrinkTrimComplete2752`.

On int3m the alias, outside, q6 and review parts of batch2 are applied. The chain, rim and fusion
parts are not: they add 758 modules of about 7.95 MB and need 641 redirect edits. Until that port
lands, a build of this module reports private-only imports above 0.
