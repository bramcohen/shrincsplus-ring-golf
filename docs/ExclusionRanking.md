# Which exclusions block the most imports?

Snapshot: `0ce99bd6`, after the warm books landed in [#46](https://github.com/bramcohen/shrincsplus-ring-golf/pull/46).
This is an import inventory for [checklist §4.4](CHECKLIST.md), not a Lean build or a
ranking of what is needed for the final theorem.

**79 of 201 families** are the only missing family for at least one existing module.
Together they account for 1,371 such modules. The biggest group is PairedLowRun (700).
WarmProofBulk stands out for its size: 35 modules point only to this 3,599-byte table
among exclusions, about 10 modules per KiB. Its replacement cost is unknown.

## How to read the ranking

- **Gain** counts existing source modules, not new files. Count a module once if it has
  at least one missing table, all its missing tables belong to this family and it has
  no other unknown local imports. A module needing two families counts for neither.
  A zero does not imply an unused table. This scans all of `src/`, not just the roots.
- **Packages** partitions the gain by the external imports visible through existing
  sources. Lean includes Init and Std. Other labels name additional packages.
  These are lower bounds on requirements. **Gain is an upper bound** for a restoration
  that only adds the missing files: their own imports are not visible yet.
- **Bytes** sums original sizes in [EXCLUDED.csv](../tables/EXCLUDED.csv) for the
  entire family, including unreferenced files. Family names come from the
  [index](../tables/README.md), not an inferred prefix. They can differ from the
  broader task names and scopes in the [gate plan](Uniform2754GatePlan.md).

## Evidence for restoration

| Family (omit Uniform2754) | Evidence on this revision |
|---|---|
| PairedLowRun, PairedLowProfile | Lean generation proposed, not verified. See [T1 and T2](Uniform2754GatePlan.md) for the evaluator, retained masks and kernel checks. The 700 are not evidence that Run works without Profile. |
| ChainPrefixProofDeckB | Partial generator. [TerminalSeven](../generators/Uniform2754TerminalSeven.py) reproduced DeckB5N3 against [the manifest](../data/Uniform2754TerminalSeven.sha256), not all 11 tables. Restoring just that one in the test below added **zero** complete modules despite six apparent single-table dependents. Its own closure reaches ten other exclusions. |
| ChainPrefixProofSimple | Three single blockers, Simple4U16, U32 and U64, each with 18 dependents. No verified public producer or Lean replacement identified. |
| ChainWarmProofMiniLate, ChainRepairCatalogue, ChainWarmProofBulk | Single-table families with 41, 40 and 35 dependents. No verified public producer or Lean replacement identified. Consumer imports alone do not specify the missing definitions. |
| Alias29ContactsPairGatherPool, PairedHighQ, ChainWarmProofTraceLagHornerAnyQ and MenuQ | No reproduction established here. The Horner families contain multiple tables: MenuQ8 alone accounts for 16 of 24, not all 24. |
| ChainRimHistU | [RimBatch](../generators/Uniform2754ChainRimBatch.py) reproduced all 38 missing files. The [book elaborator](../src/Uniform2754ChainWarmProofTraceGenerate.lean) already computes row numbers and multiplicities; the slot witnesses also need the packed per-word indices and the slice proofs. |
| Alias29ColumnSplit, Alias29Signing (full names) | Scripts present, inputs missing: [projection](../generators/alias29_column_projection.py) reads RedProjGen and RedProjGame, [signing](../generators/alias29_signing.py) reads UniformSum. No claim of reproducibility from a clone. |

“No verified producer” does not mean no producer exists. A generator name in the CSV
is header metadata; it is neither necessary nor sufficient for reproduction.

**Joint blockers for direct fees.** In a temporary copy of `bd398338` with the
[missing imports regenerated](../data/README.md#generated-sources-for-missing-imports),
`Uniform2754ChainLateProofDpDirectFees` still reached three excluded tables:
`Uniform2754HighSourceOrbitPrices`, `Uniform2754HighSourceRollingArchive` and
`Uniform2754HighSourceRollingSparseBook`. Of 16,330 sources, 243 were blocked
only by tables in this set: 37 by all three, 200 by the rolling pair and six by
one table alone. This is an upper bound on the gain, not a build result.
No public generator is known for the three tables. The [list packer](../generators/recovered/primaryStates/ed36/Uniform2754ChainFootprintLists.py)
checks the two rolling tables as inputs; it does not generate them.

### Two checks with real outputs (temporary copies only)

1. Put [Alias29Alphabet.lean](../src/Alias29Alphabet.lean) and the two
   `generators/Uniform2754ChainRim{Batch,HistGen}.py` scripts in a scratch directory.
   Run `python3 Uniform2754ChainRimBatch.py --write` there with NumPy. All 47 slot
   files matched [the hashes](../generators/warm_trace_books.sha256). Nine were
   already present. Adding just the 38 absent files to a clean snapshot raised
   `python3 tools/buildable.py --all` from 6,326 to 6,380: 38 restored and
   16 existing modules, including TraceLink. The combined closure of the 54
   has 2,346 local modules, 87 Mathlib imports and four VCVio imports. Even the
   nine existing wrappers labelled Lean acquire package dependencies through
   their slot files.
2. Run `python3 generators/Uniform2754TerminalSeven.py "$scratch"` with an empty
   output directory. All 18 outputs matched its manifest. Add only
   `Uniform2754ChainPrefixProofDeckB5N3.lean` to the preceding tree. Compare
   `--all` again and run `python3 tools/build.py --missing-tables Uniform2754ChainPrefixProofDeckB5N3`
   to see the extra dependencies. Neither check elaborates the generated modules.

## All families, highest gain first

| Family | Tables | Bytes | Gain | Packages visible now |
|---|---:|---:|---:|---|
| Uniform2754PairedLowRun | 198 | 41,626,468 | 700 | Lean: 700 |
| Uniform2754ChainPrefixProofDeckB | 11 | 378,482 | 59 | Lean: 59 |
| Uniform2754ChainPrefixProofSimple | 3 | 96,420 | 54 | Lean: 54 |
| Uniform2754ChainWarmProofMiniLate | 1 | 137,214 | 41 | Lean: 41 |
| Uniform2754ChainRepairCatalogue | 1 | 80,796 | 40 | Lean: 40 |
| Uniform2754ChainWarmProofBulk | 1 | 3,599 | 35 | Lean: 35 |
| Alias29ContactsPairGatherPool | 25 | 532,367 | 34 | Lean: 30, Mathlib+VCVio: 4 |
| Uniform2754PairedHighQ | 38 | 19,160,411 | 31 | Lean: 31 |
| Uniform2754ChainWarmProofTraceLagHornerAnyQ | 3 | 351,395 | 28 | Lean: 28 |
| Uniform2754ChainWarmProofTraceLagHornerMenuQ | 4 | 210,447 | 24 | Lean: 24 |
| Uniform2754ChainRimHistU | 38 | 909,103 | 16 | Lean: 9, Mathlib+VCVio: 7 |
| Uniform2754PairedLowProfile | 4 | 52,887,928 | 14 | Lean: 14 |
| Uniform2754ChainWarmProofSevenPackedCore | 1 | 21,531 | 13 | Lean: 13 |
| Alias29Blocks | 1 | 39,430 | 12 | Lean: 4, Mathlib+RiscvZkvm+VCVio: 8 |
| Uniform2754ChainCompactWindowBank | 1 | 51,002 | 12 | Lean: 4, Mathlib: 4, Mathlib+VCVio: 4 |
| Uniform2754PairedHighMediumRun | 1 | 104,025 | 12 | Lean: 12 |
| Uniform2754ChainWarmProofQ | 1 | 10,250 | 11 | Lean: 11 |
| Uniform2754PairedHighRun | 1 | 127,459 | 11 | Lean: 11 |
| Uniform2754ChainWarmProofSixCore | 1 | 15,357 | 10 | Lean: 10 |
| Uniform2754ChainWarmProofFiveMenus | 1 | 20,773 | 10 | Lean: 10 |
| Uniform2754ChainWarmProofSixMenus | 1 | 36,656 | 10 | Lean: 10 |
| Uniform2754ChainWarmProofSevenMenus | 1 | 62,160 | 10 | Lean: 10 |
| Alias29Sections | 1 | 124,257 | 10 | Mathlib+RiscvZkvm+VCVio: 10 |
| Uniform2754ChainPrefixProofMiddle | 1 | 112,909 | 9 | Lean: 9 |
| Uniform2754FullPrice | 1 | 9,808 | 8 | Mathlib+VCVio: 8 |
| Uniform2754PairedHighKernel | 1 | 24,510 | 8 | Lean: 8 |
| Uniform2754RimArithmeticScaleBank | 4 | 154,016 | 8 | Mathlib: 8 |
| Uniform2754RimArithmeticDefReducedAtoms | 1 | 427,726 | 8 | Mathlib: 8 |
| Uniform2754ChainRadiusProofJointShiftLightDueMenus | 1 | 4,320 | 7 | Lean: 7 |
| Alias29ContactsPairCapQuote | 1 | 6,764 | 7 | Mathlib+VCVio: 7 |
| Uniform2754PairedHighMass | 1 | 17,988 | 7 | Lean: 5, Mathlib: 2 |
| Uniform2754ChainRadiusProofJointShiftLightFiveFlat | 1 | 19,840 | 7 | Lean: 7 |
| Uniform2754OutsideTripleDepleteTable | 1 | 25,989 | 7 | Mathlib+VCVio: 7 |
| Alias29Images | 1 | 75,742 | 6 | Mathlib+RiscvZkvm+VCVio: 6 |
| Alias29ColumnSplit | 1 | 3,550 | 5 | Lean: 5 |
| Uniform2754ChainWarmProofTraceLagTri | 2 | 8,708 | 5 | Mathlib: 5 |
| Uniform2754ChainWarmProofFour | 1 | 8,821 | 5 | Lean: 5 |
| Uniform2754OutsideTripleOverlapUnits | 1 | 151,912 | 5 | Lean: 5 |
| Uniform2754ChainPrefixProofLeanOnly | 5 | 264,911 | 5 | Lean: 5 |
| Uniform2754OutsideTripleInteriorPacked | 1 | 445,163 | 5 | Lean: 1, Mathlib+VCVio: 4 |
| Alias29Signing | 1 | 5,663 | 4 | Mathlib: 4 |
| Uniform2754HighSourceOrbitPrices | 1 | 4,171 | 3 | Lean: 3 |
| Uniform2754RimArithmeticDefCompress | 1 | 20,342 | 3 | Lean: 2, Mathlib: 1 |
| Uniform2754ChainWarmProofFiveTightCore | 1 | 44,488 | 3 | Lean: 3 |
| Uniform2754HighEndpointTicks (restored in [#461](https://github.com/bramcohen/shrincsplus-ring-golf/pull/461)) | 1 | 52,306 | 3 | Lean: 1, Mathlib: 2 |
| Uniform2754OutsideTripleFutureTable | 1 | 58,771 | 3 | Lean: 1, Mathlib+VCVio: 2 |
| Uniform2754SmallBase | 1 | 88,597 | 3 | Lean: 3 |
| Uniform2754HighSourceRollingSparseBook | 1 | 137,499 | 3 | Mathlib+VCVio: 3 |
| Uniform2754PairedLowQ | 2 | 360,070 | 3 | Lean: 3 |
| Uniform2754OutsideTripleInteriorWidth | 1 | 7,814 | 2 | Lean: 2 |
| Uniform2754ChainWarmProofFourRates | 1 | 31,681 | 2 | Lean: 2 |
| Uniform2754OutsideTripleDepleteWholeTable | 1 | 58,797 | 2 | Lean: 1, Mathlib+VCVio: 1 |
| Uniform2754OutsideTripleExceptionTable | 1 | 64,049 | 2 | Mathlib+VCVio: 2 |
| Uniform2753Tail | 1 | 1,499 | 1 | Lean: 1 |
| Uniform2754ChainPrefixProofOpenMinimum | 1 | 3,532 | 1 | Lean: 1 |
| Uniform2754ChainRadiusProofJointEnvelope | 2 | 5,936 | 1 | Lean: 1 |
| Uniform2754ChainLateProofTicks | 1 | 7,567 | 1 | Lean: 1 |
| Uniform2754OutsideTripleLoadBandTable | 4 | 9,093 | 1 | Mathlib+VCVio: 1 |
| Uniform2754ChainGuardSeeds | 1 | 11,106 | 1 | Lean: 1 |
| Uniform2754ChainOrderedProofNativeExtraOut | 5 | 15,592 | 1 | Lean: 1 |
| Uniform2754ChainWarmProofFourCore | 1 | 17,638 | 1 | Lean: 1 |
| Uniform2754ChainScalarProofRank | 1 | 20,172 | 1 | Mathlib+VCVio: 1 |
| Uniform2754ChainPrefixProofIndexPilot | 1 | 21,044 | 1 | Lean: 1 |
| Uniform2754CarrierGuardContact | 1 | 27,168 | 1 | Lean: 1 |
| Uniform2754ChainScalarProofGroups | 1 | 49,217 | 1 | Lean: 1 |
| Uniform2754OutsideTripleEdgeTable | 1 | 55,901 | 1 | Lean: 1 |
| Uniform2754ChainWarmProofSevenPackedAt | 4 | 88,468 | 1 | Lean: 1 |
| Alias29PortPairTab | 1 | 90,143 | 1 | Mathlib: 1 |
| Uniform2754PairedLowM | 1 | 136,110 | 1 | Lean: 1 |
| Uniform2754OutsideTripleInteriorFuturePacked | 1 | 278,766 | 1 | Lean: 1 |
| Uniform2754RimArithmeticEndReducedPages | 6 | 858,662 | 1 | Lean: 1 |
| Uniform2754WorkerProfileFitRows | 521 | 871,771 | 1 | Lean: 1 |
| Uniform2754LateRateBankB | 6 | 989,359 | 1 | Lean: 1 |
| Uniform2754PairedLowUpper | 1 | 1,195,570 | 1 | Lean: 1 |
| Uniform2754RimArithmeticDefCenter | 1 | 2,034,791 | 1 | Lean: 1 |
| Uniform2754RimArithmeticReducedStripe | 6 | 2,077,756 | 1 | Lean: 1 |
| Uniform2754ChainCompactRows | 6 | 2,423,672 | 1 | Lean: 1 |
| Uniform2754RimArithmeticEndExact | 1 | 2,672,884 | 1 | Mathlib+VCVio: 1 |
| Uniform2754CarrierSlackTable | 1 | 5,149,464 | 1 | Mathlib: 1 |
| Uniform2754RimArithmeticStreamPart | 1 | 890 | 0 | — |
| Alias29ColumnMixed | 1 | 949 | 0 | — |
| Alias29ColumnMerge | 1 | 992 | 0 | — |
| Uniform2754ChainCompactHighWrapper | 1 | 1,209 | 0 | — |
| Uniform2754ChainPrefixProofPooledFourOffer | 1 | 1,312 | 0 | — |
| Alias29ColumnUpdates | 1 | 1,377 | 0 | — |
| Alias29ColumnOverlay | 1 | 1,958 | 0 | — |
| Uniform2754ChainRepairGapTrimPlan | 1 | 3,066 | 0 | — |
| Uniform2754ChainRepairGapClipPlan | 1 | 3,153 | 0 | — |
| Uniform2754HighLoadGapPlan | 1 | 3,229 | 0 | — |
| Uniform2754ChainCompactHighQ | 3 | 3,307 | 0 | — |
| Uniform2754ChainRadiusProofJointNeck | 1 | 3,793 | 0 | — |
| Uniform2754PairedLowRaisedPrice | 1 | 4,028 | 0 | — |
| Uniform2754ChainRadiusProofJointFront | 1 | 4,493 | 0 | — |
| Uniform2754OutsideTripleInteriorNumber | 1 | 5,416 | 0 | — |
| Uniform2754ChainPrefixProofOpenWeighted | 1 | 5,650 | 0 | — |
| Uniform2754ChainRadiusProofJointShiftLightFiveMenus | 1 | 6,133 | 0 | — |
| Uniform2754ChainRadiusProofJointFrontAll | 1 | 6,259 | 0 | — |
| Uniform2754RimArithmeticReducedFourth | 1 | 6,459 | 0 | — |
| Uniform2754ChainLateProofProfiles | 1 | 7,649 | 0 | — |
| Uniform2754RimArithmeticScaleThree | 1 | 8,517 | 0 | — |
| Uniform2754ChainLateProofSwitch | 1 | 8,626 | 0 | — |
| Uniform2754PairedLow | 1 | 8,648 | 0 | — |
| Uniform2754ChainCompactHighAudit | 3 | 8,999 | 0 | — |
| Uniform2754ChainWarmProofTraceLagWidth | 1 | 9,384 | 0 | — |
| Uniform2754ChainRadiusProofJointPilot | 1 | 10,192 | 0 | — |
| Uniform2754ChainRadiusProofJointSpecial | 1 | 10,860 | 0 | — |
| Uniform2754ChainRadiusProofJointShiftLightSixMenus | 1 | 11,727 | 0 | — |
| Uniform2754ChainWarmProofTracePilot | 1 | 11,772 | 0 | — |
| Uniform2754RimArithmeticEndReducedFour | 1 | 12,286 | 0 | — |
| Uniform2754PairedHighTerminal | 1 | 12,617 | 0 | — |
| Uniform2754PairedHighProbe | 1 | 13,303 | 0 | — |
| Alias29EndTools | 1 | 13,732 | 0 | — |
| Uniform2754RimArithmeticStreamTotal | 1 | 16,616 | 0 | — |
| Uniform2754ChainRadiusProofJointShiftLightSixPacked | 1 | 17,818 | 0 | — |
| Uniform2754RimArithmeticReducedStripeSaved | 1 | 18,033 | 0 | — |
| Uniform2754RimArithmeticReducedE | 2 | 18,900 | 0 | — |
| Uniform2754PairedHighMenu | 1 | 19,133 | 0 | — |
| Uniform2754ChainOrderedProofNativeExtraTail | 1 | 19,367 | 0 | — |
| Uniform2754ChainWarmProofMini | 1 | 19,655 | 0 | — |
| Uniform2754PairedHighBudget | 1 | 19,815 | 0 | — |
| Uniform2754PairedHighCaps | 1 | 20,268 | 0 | — |
| Uniform2754ChainOrderedProofNativeRates | 2 | 21,191 | 0 | — |
| Uniform2754ChainOrderedProofNativeChart | 1 | 21,941 | 0 | — |
| Uniform2754CarrierGuardCells | 1 | 22,332 | 0 | — |
| Uniform2754RimArithmeticScaleOne | 1 | 23,323 | 0 | — |
| Uniform2754PairedHighStarts | 1 | 24,850 | 0 | — |
| Uniform2754RimArithmeticScaleSides | 1 | 26,022 | 0 | — |
| Uniform2754RimArithmeticEarlyTotal | 1 | 26,706 | 0 | — |
| Uniform2754ChainRadiusProofJointShiftLightQuote | 3 | 27,988 | 0 | — |
| Uniform2754RimArithmeticScaleCenter | 1 | 28,002 | 0 | — |
| Uniform2754ChainScalarProofFront | 1 | 28,124 | 0 | — |
| Uniform2754ChainRepairLayoutBins | 1 | 34,154 | 0 | — |
| Uniform2754ChainRadiusProofJointAllPrices | 1 | 34,989 | 0 | — |
| Uniform2754PairedHighBoundary | 1 | 35,921 | 0 | — |
| Uniform2754ChainOrderedProofNativeExtraBack | 10 | 36,234 | 0 | — |
| Uniform2754PairedLowStarts | 1 | 36,709 | 0 | — |
| Uniform2754ChainRadiusProofJointShiftLightSixRec | 4 | 46,743 | 0 | — |
| Uniform2754RimArithmeticScaleTwo | 1 | 47,629 | 0 | — |
| Uniform2754RimArithmeticScaleStreamBank | 1 | 49,598 | 0 | — |
| Uniform2754ChainScalarProofAtoms | 1 | 51,565 | 0 | — |
| Uniform2754ChainDetailedData | 1 | 54,229 | 0 | — |
| Uniform2754ChainDetailedMean | 1 | 54,260 | 0 | — |
| Uniform2754ChainCompactPilot | 1 | 58,848 | 0 | — |
| Uniform2754RimArithmeticReducedL | 8 | 63,521 | 0 | — |
| Uniform2754ChainWarmProofTraceRootRates | 1 | 63,578 | 0 | — |
| Uniform2754ChainWarmProofFiveTightPrice | 1 | 64,024 | 0 | — |
| Uniform2754ChainPrefixProofIndexFlow | 1 | 65,263 | 0 | — |
| Uniform2753SidesG | 28 | 66,846 | 0 | — |
| Uniform2754RimArithmeticReducedStripeEarly | 1 | 71,278 | 0 | — |
| Uniform2754ChainRadiusProofJointBase | 1 | 74,750 | 0 | — |
| Uniform2754RimArithmeticScaleEarlyBank | 1 | 76,870 | 0 | — |
| Uniform2754RimArithmeticScaleStage | 1 | 77,480 | 0 | — |
| Uniform2754RimArithmeticOneData | 1 | 77,759 | 0 | — |
| Uniform2754OutsideTripleOverlapLeft | 1 | 80,484 | 0 | — |
| Uniform2754OutsideTripleOverlapRight | 1 | 80,493 | 0 | — |
| Uniform2754RimArithmeticDefAB | 1 | 92,152 | 0 | — |
| Alias29SearchCost | 1 | 103,391 | 0 | — |
| Alias29EndResult | 96 | 110,175 | 0 | — |
| Uniform2754RimArithmeticEndReducedData | 6 | 113,247 | 0 | — |
| Uniform2754RimArithmeticEndData | 1 | 124,602 | 0 | — |
| Uniform2754RimArithmeticEndIntervalOutput | 1 | 125,956 | 0 | — |
| Uniform2754HighSourceOrbitFirstLoad | 5 | 128,640 | 0 | — |
| Uniform2754RimArithmeticReducedBank | 4 | 136,145 | 0 | — |
| Uniform2754HighSourceRollingBook | 1 | 137,229 | 0 | — |
| Uniform2754ChainCompactStoreRoot | 1 | 162,175 | 0 | — |
| Uniform2754HighSourceRollingArchive | 1 | 170,218 | 0 | — |
| Uniform2754RimArithmeticScaleReducedJobs | 3 | 181,636 | 0 | — |
| Uniform2754ChainRimGuide | 1 | 188,862 | 0 | — |
| Uniform2754CarrierGuardExact | 1 | 197,209 | 0 | — |
| Uniform2754U | 3 | 204,840 | 0 | — |
| Uniform2754ChainWarmProofTraceLagHornerThermogramPilot | 1 | 206,113 | 0 | — |
| Alias29EndTails | 1 | 214,644 | 0 | — |
| Uniform2754RimArithmeticScaleAdaptiveJobs | 4 | 224,039 | 0 | — |
| Uniform2754RimArithmeticReducedStripeLate | 4 | 235,282 | 0 | — |
| Uniform2754RimArithmeticEndLag | 1 | 307,807 | 0 | — |
| Uniform2754ChainPrefixProofTrace | 3 | 309,015 | 0 | — |
| Uniform2754RimArithmeticDefOneBank | 1 | 327,157 | 0 | — |
| Uniform2754RimArithmeticDefShutSideBank | 1 | 327,713 | 0 | — |
| Uniform2754RimArithmeticDefShutTargetBank | 1 | 327,922 | 0 | — |
| Alias29EndWide | 26 | 337,315 | 0 | — |
| Uniform2754SmallQ | 28 | 629,323 | 0 | — |
| Uniform2754RimArithmeticDefDoubleBank | 1 | 636,365 | 0 | — |
| Uniform2754SmallPlane | 6 | 756,967 | 0 | — |
| Alias29Cost | 8 | 785,942 | 0 | — |
| Uniform2754RimArithmeticFusionDepotLate | 1 | 1,815,489 | 0 | — |
| Uniform2754RimArithmeticEndIntervalGrid | 2 | 1,896,032 | 0 | — |
| Uniform2754RimArithmeticEndLastValues | 1 | 2,034,251 | 0 | — |
| Uniform2754ChainLateProofH | 7 | 2,205,165 | 0 | — |
| Uniform2754RimArithmeticEndLagValues | 1 | 2,409,648 | 0 | — |
| Uniform2754RimArithmeticDefOneValues | 1 | 2,410,205 | 0 | — |
| Uniform2754RimArithmeticDefDoubleValues | 1 | 2,410,816 | 0 | — |
| Uniform2754RimArithmeticDefShutSideValues | 1 | 2,412,600 | 0 | — |
| Uniform2754RimArithmeticDefShutTargetValues | 1 | 2,413,555 | 0 | — |
| Uniform2754PairedLowMatrix | 1 | 2,665,339 | 0 | — |
| Uniform2754RimArithmeticScaleAdaptiveSupport | 9 | 2,666,787 | 0 | — |
| Uniform2754WorkerPriceTableRows | 24 | 2,939,378 | 0 | — |
| Alias29EndBundle | 49 | 3,195,231 | 0 | — |
| Uniform2754RimArithmeticFusionDepotEarly | 1 | 3,860,564 | 0 | — |
| Uniform2754ChainCompactStore | 10 | 11,432,541 | 0 | — |
| Uniform2754RimArithmeticFusionEarly | 37 | 15,324,930 | 0 | — |
| Uniform2754RimArithmeticFusionLate | 482 | 308,335,088 | 0 | — |

## Reproduce the family rows

Run at the repository root on the stated revision (Python 3.11, no Lean required).
For a single-table ranking, group by the table name itself instead of its family.

```sh
PYTHONPATH=tools python3 - <<'PY'
import csv, re
from collections import Counter, defaultdict
from pathlib import Path
from build import all_modules, header_imports, src_path
from buildable import build_graph
from schedule import topo

with open('tables/EXCLUDED.csv', newline='') as f:
    sizes = {r['module']: int(r['bytes']) for r in csv.DictReader(f)}
family = {}
for part in Path('tables/README.md').read_text().split('\n### ')[1:]:
    for name in re.findall(r'^\| (\w+) \| [\d,]+ \|', part, re.M):
        if name in sizes:
            assert name not in family
            family[name] = part.splitlines()[0]
assert family.keys() == sizes.keys()
deps, blocked, unknown = build_graph(all_modules(), set(sizes))
packages = {}
gain = defaultdict(Counter)
for m in topo(deps, deps):
    roots = {i.split('.')[0] for i in header_imports(src_path(m).read_text())}
    for d in deps[m]:
        roots.update(packages[d])
    packages[m] = roots & {'Mathlib', 'VCVio', 'RiscvZkvm'}
    if m in unknown or m not in blocked:
        continue
    tables = blocked[m]
    groups = {family[t] for t in tables}
    if len(groups) == 1:
        gain[groups.pop()]['+'.join(sorted(packages[m])) or 'Lean'] += 1

counts = Counter(family.values())
total = Counter()
for name, group in family.items():
    total[group] += sizes[name]
for group in sorted(counts, key=lambda g: (-gain[g].total(), total[g], g)):
    c = gain[group]
    packages_used = ', '.join(f'{p}: {c[p]}' for p in sorted(c)) or '—'
    print(f'| {group} | {counts[group]} | {total[group]:,} | {c.total()} | {packages_used} |')
PY
```
