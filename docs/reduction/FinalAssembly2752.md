# Final assembly of images2752.Security (2,752)

Base: `bramcohen/int3-port3` at `88c684c62e`, which is int3m `d567274d44` plus the
`SignerLog.image` switch (`d475851dc8`) plus the batch2 chain, rim and fusion port. Census rows are from `docs/reduction/StepCensus2752.md` on main. Stages
follow the census: 4 means the paper is audited, 5 means the Lean is written, and 6 means the Lean
is validated.

## Goal

[SecurityClose2752](../../src/SecurityClose2752.lean) `images2752_security` takes four inputs: `R`,
`hM1`, `hH1` and `hkg` (census 1). The rank-step instance is discharged by
`rankStepHoldsNarrow_fact` in `Uniform2752FinalPProductRankSlicesAll` (1.6.1). The module
[Uniform2752FinalAssembly2752](../../src/Uniform2752FinalAssembly2752.lean) composes every
proved producer below. It groups the leftover inputs into three structures, `ReaderInputs`,
`LowInputs` and `HeavyInputs`, and the closing theorem `images2752_security_of_inputs` derives
`images2752.Security` from those three. When an input is proved, its field is filled by that
lemma and drops out of the structure.

## Proved producers (no inputs left)

| Input | Producer | Census |
|---|---|---|
| hkg | `KeygenFloor.hkg` (Uniform2752KeygenPrefix) | 1.4, stage 6 |
| image identity for R | `SignerLog.sub_eq : sub = images2752 := rfl` (SignLogImage2752) | 1.5, stage 6 |
| hM1 from retain, joint, late | `images2752_low_bill_of_bands` (LowBalance2752) | 6.4, stage 6 |
| hH1 from four estimates | `LargePort.heavy_of_retained` (Uniform2752LargeRetained), through `heavy_of_pointwise` at `p := direct`, which instantiates `Physical direct` and `Arithmetic direct` | 3.5, stage 6 |
| R from a LogReader | `LogReader.ofRecord … SignerLog.sub_eq.symm` (Uniform2752ReaderLogRecord) | 1.1.2, stage 5 |
| LogReader from premises | `ReaderCharge.Log.physicalReader` (Uniform2752ReaderLogAssembly) | 1.1.1, stage 5 |

## Remaining gaps

hM1 side, in the structure `LowInputs` (4 inputs):

| Field | Statement | Census | Stage | Branch with work |
|---|---|---|---|---|
| `rows` | `CommonPairRows`: `commonPairRow t ≤ pairCap t` at the 26 charged loads | 6.1.1 | 5 | bramcohen/astra-w23-source 275c88ebb6 |
| `terminal` | `dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906/10^6` | 6.1.2–6.1.4 | 4–5 | bramcohen/astra-w23-source 275c88ebb6 |
| `late` | `lateSum ≤ 1144`; proved by `lateSum2752` (Uniform2752LatePort), whose closure reaches 290 private-only modules (215 in excluded-src, 75 in recovered-src, about 16.5 MB), so it is held as an input until they are ported | 6.3 | 6 | main |
| `joint` | `2^20 · totalCost exactRows ≤ 2530580843`; producer `Bands.joint_of_kernel` needs a kernel and schedule with `pos`, `dom`, `Sound` and `Certified` | 6.2.1–6.2.4 (6.2.2 high risk) | 4 | bramcohen/astra-w22-interior f403bea406 (support) |

hH1 side, in the structure `HeavyInputs` (4 inputs, the premises of `heavy_of_retained`):

| Field | Statement | Census | Stage | Branch with work |
|---|---|---|---|---|
| `sweepRetained` | 78 live rows with q ≥ 46, including `sweepCharge` | 3.1 | 4 | none |
| `firstRetained` | 51 live rows with q < 46, j < 26, with `spillS` | 3.2 | 4 | w11-physical-supplier 2c1b0c3c05 (3.2.3) |
| `middleRetained` | 51 live rows, j ∈ [26, 36) | 3.3 (3.3.2 high risk) | 5 | bramcohen/astra-w20-heavy aa5d12e5ad |
| `finalDate` | 408 date cells with j ∈ [36, 44) | 3.4 | 5 | bramcohen/astra-w20-heavy aa5d12e5ad |

R side, in the structure `ReaderInputs a Q` for each admissible `a` and `Q` (14 inputs: the 13
premises of `physicalReader` plus the record factors):

| Field | Census | Stage | Branch with work |
|---|---|---|---|
| `domain : logDomain a ⊆ D` | 1.1.1.3 | 4 | none |
| `ft`, `fs`, `fb` (UpperFacts at levels 3, 2, 1) | 1.1.1.5–7 (high risk) | 5 | bramcohen/astra-w17-reader-calls a4561e2197 |
| `fo` (OwnerFacts) | 1.1.1.8 (high risk) | 5 | bramcohen/astra-w19-r3o 37e1044fca |
| `rows : RowsPremise` | 1.1.1.9 | 4 | none |
| `T`, `rep`, `hu`, `full` (one tag law) | 1.1.1.11 (high risk) | 4 | none |
| `panels` | 1.1.1.12 | 4 | none |
| `bounds : GridBounds` | 1.1.1.13 (high risk) | 5 | bramcohen/astra-w22-nonce 90e738c019 |
| `transfer : logWin a Q ≤ FAILURE + …` | 1.1.1.14 (high risk) | 4 | none |
| `factors : RowFactors` | 1.1.1.10 | 4 | none (`fixedFactors` for constant rows) |

Total: 22 named inputs (14 + 4 + 4), of which `late` is already proved. Eleven census rows are high risk.

## Source closure

Before the port, `SecurityClose2752` reached 121 modules that exist only in the private tree. The
branch `int3-port3` applies the chain, rim and fusion tables of batch2 (758 modules added or
recovered, about 7.95 MB, and 42 import redirects). On that branch the closure of
`SecurityClose2752` is 8,734 modules with no private-only imports.
