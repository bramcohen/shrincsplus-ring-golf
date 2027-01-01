# MemoryScan2752: estimated Linux peak per module

Closure of `SignLogCompleteAssembly2752` at `46692781bd`: 10,902 modules found under `src/` (Load15..21 Stage* skipped, 10,824 scored).
Script: `tools/memscan/estimator.py` (plus `closure.py`, `triage.py`, `make_report.py`). Everything below comes from repo data only.

## Method
- Estimated peak = load size of the imports + 20 MB x kernel seconds.
- Load size: fitted from transitive import source bytes against the lowest recorded peaks in `build_timings.csv` (load-dominated modules): `1223 + 1444*ln(1 + MiB)` MiB.
- Kernel seconds: `wall_s` from `build_timings.csv` where a row exists (1,624 modules). Otherwise a log-log fit on a static heaviness score (counts of `by_decide`, `decide`, `rfl`, `interval_cases`, raised `maxRecDepth`/`maxHeartbeats`, large literals).
- Measured Linux values from `LinuxMemory2752.md` override the estimate (8 modules).
- Same-shape analogies (stated in the basis column): each `Alias29CheckNN<letter>` module takes the median of the measured same-letter modules; `Uniform2754PairedHighStep2..8` take the measured `Step9` value and `StepU16`/`StepU32` the measured `StepU64` value (identical source shape: 24 `decide +kernel` theorems over `scalarRunHit 16 9 73 (expand w10)`, same limits, only the stage number differs).

## Caveats
- Source size does not predict danger: the 8 measured heavy modules have 1-4 KiB sources and no timing row. Modules marked `source-only` are the weakest estimates.
- Analogy rows are upper-side guesses until measured.

## Result
- Above 14 GiB: 103 modules, of which 34 above 20 GiB. Imports alone above 12 GiB: none (largest import load 6.6 GiB).


### Above 20 GiB

| module | est GiB | basis |
|---|---|---|
| Uniform2754PairedHighStep9 | 38.0 | measured(Linux) |
| Uniform2754PairedHighStep8 | 38.0 | analogy: same source shape as measured Step9 |
| Uniform2754PairedHighStep7 | 38.0 | analogy: same source shape as measured Step9 |
| Uniform2754PairedHighStep6 | 38.0 | analogy: same source shape as measured Step9 |
| Uniform2754PairedHighStep5 | 38.0 | analogy: same source shape as measured Step9 |
| Uniform2754PairedHighStep4 | 38.0 | analogy: same source shape as measured Step9 |
| Uniform2754PairedHighStep3 | 38.0 | analogy: same source shape as measured Step9 |
| Uniform2754PairedHighStep2 | 38.0 | analogy: same source shape as measured Step9 |
| Uniform2754PairedHighStepU16 | 26.1 | analogy: same source shape as measured StepU64 |
| Uniform2754PairedHighStepU32 | 26.1 | analogy: same source shape as measured StepU64 |
| Uniform2754PairedHighStepU64 | 26.1 | measured(Linux) |
| Alias29Check28B | 23.3 | measured(Linux) |
| Alias29Check07C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check08C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check09C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check10C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check11C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check12C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check13C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check14C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check15C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check16C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check17C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check18C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check19C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check20C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check21C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check22C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check23C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check24C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check25C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check26C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check27C | 20.8 | analogy: same-letter measured sibling(s) 20.7 GiB |
| Alias29Check28C | 20.8 | measured(Linux) |

### Between 14 and 20 GiB

| module | est GiB | load GiB | kernel s | basis |
|---|---|---|---|---|
| Alias29Check07D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check08D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check09D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check10D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check11D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check12D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check13D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check14D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check15D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check16D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check17D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check18D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check19D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check20D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check21D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check22D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check23D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check24D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check25D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check26D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check27D | 16.6 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.6 GiB |
| Alias29Check28D | 16.6 | 1.4 | 68 | measured(Linux) |
| Alias29Check07B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check08B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check09B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check10B | 16.6 | 1.4 | 66 | measured(Linux) |
| Alias29Check11B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check12B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check13B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check14B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check16B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check17B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check18B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check19B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check20B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check21B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check22B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check23B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check24B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check25B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check26B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check27B | 16.6 | 1.4 | 66 | analogy: same-letter measured sibling(s) 16.3/16.6/23.3 GiB |
| Alias29Check07E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check08E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check09E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check10E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check11E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check12E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check13E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check14E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check15E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check16E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check17E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check18E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check19E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check20E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check21E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check22E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check23E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check24E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check25E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check26E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check27E | 16.4 | 1.4 | 68 | analogy: same-letter measured sibling(s) 16.4 GiB |
| Alias29Check28E | 16.4 | 1.4 | 68 | measured(Linux) |
| Alias29Check15B | 16.3 | 1.4 | 66 | measured(Linux) |
| ReserveStep | 15.4 | 2.7 | 655 | timing |
| ReserveCompare | 15.3 | 2.7 | 650 | timing |
| FlowFixed | 15.2 | 2.7 | 641 | timing |
| LatestWide | 15.2 | 2.3 | 658 | timing |

### Unmeasured, worth measuring (source-only, top 25 by estimate)

| module | est GiB | static score |
|---|---|---|
| SignLogCompleteAssembly2752 | 7.9 | 32 |
| SignLogOwnerPhysicalRows2752 | 7.9 | 26 |
| SignLogOwnerComplete2752 | 7.9 | 21 |
| SignLogS11Owner2752 | 7.8 | 21 |
| SignLogS11Complete2752 | 7.8 | 22 |
| SecurityClose2752 | 7.4 | 16 |
| Uniform2752FinalAssembly2752 | 7.3 | 5 |
| SignLogComplete2752 | 7.2 | 2 |
| Uniform2752FinalPProductRankSlicesAll | 7.2 | 7 |
| Uniform2752SecurityInputsNarrow | 7.2 | 8 |
| Uniform2752ColumnsTBoundsCells | 7.0 | 1743 |
| Uniform2754ChainRadiusProofJointOwnerFlag22 | 6.9 | 263 |
| Uniform2754ChainRadiusProofJointOwnerBookMenu | 6.9 | 256 |
| SignLogA5SignPick2752 | 6.9 | 200 |
| Uniform2754ChainRadiusProofJointHighScaleProof22 | 6.9 | 271 |
| SignLogA5SignDown2752 | 6.9 | 166 |
| Uniform2754ChainRadiusProofJointRoll22 | 6.9 | 278 |
| Uniform2752RetainBridge | 6.9 | 143 |
| Uniform2754ChainRadiusProofJointPacked22Small | 6.9 | 1000 |
| Uniform2754ChainRadiusProofJointPacked22Big | 6.9 | 1000 |
| SignLogA5SignSeek2752 | 6.8 | 135 |
| Uniform2754ChainRadiusProofJointNeck22Proof | 6.8 | 832 |
| Uniform2752ReaderPhysical | 6.8 | 42 |
| Uniform2754ChainRadiusProofJointWide22 | 6.8 | 176 |
| Uniform2752RetainAssembly | 6.8 | 56 |
