# Fresh queue timings from the import pilot batch

The 20261231T042812 primary jobs on 4fd523b6f86c7a495f31254fd762e377de77f5c6 passed. Each compiled one target and used an imports-only wrapper without a timing. The manifest lists that wrapper as build. Exclude it. Times below are seconds for the named Lean process. RSS is the maximum resident set in bytes.

| Target | User | System | CPU | Real | RSS | Cached dependencies |
|---|---:|---:|---:|---:|---:|---:|
| WholePilotB003 | 98.77 | 4.96 | 103.73 | 120.99 | 6919290880 | 19 |
| WholePilotB032 | 51.92 | 5.75 | 57.67 | 90.14 | 7196590080 | 857 |
| WholePilotB009 | 516.14 | 13.76 | 529.90 | 552.05 | 6250086400 | 9 |

The paired comparison awaits orig003, 17 targets at e6ad88d472fca62d7e73fd7456cfba3821a1605c. Subtract the 17-target sums from the merged user, system and CPU. Compare maximum per-process RSS, without summing peaks. The sum of process elapsed seconds is distinct from elapsed time when original jobs overlap. Do not use queue service minutes as process timings.

## Reproduction

Run scripts/NonceFreshTiming2752.py under isolated Python with the queue builds directory and a fresh output TSV. It loads the clock parser from NoncePairMeasurement2752.py. The optional third argument overrides the UTC job-name cutoff 20261231T042812. For earlier jobs it also includes fresh log files modified since that instant, marked earlier. This captures long-running jobs that straddle the boundary. Use only status timed for successful measurements, requiring state build, one clock record, RSS, matching source hash and object. A failed process can still have time and peak data. Keep it separate. Rows for cached, blocked, absent or incomplete logs carry no success credit.

The first table snapshot SHA256 is dae3f3c3d85bebae2657b46b7cbab9012196f32332ad0e2d3e5d63faa3f1f545. In addition to the three bundles it contains one measured dependency of amineowner6 and its failed SignLogOwnerRing2752 process at 16777510912 B. Thirteen earlier jobs supply 1232 successful and 21 failed records. Rerun for new results. Archive changes can change this digest.

Run scripts/NonceFreshIncrement2752.py with the I16 REPORT at 04cc3692e, the new timing TSV and a fresh incremental path. This snapshot adds 38 exact matches to the previous 305, leaving 7885 unknowns. The additional clipped sum is 3.62 seconds. Increment SHA256 1ce4173eb3d1dfb63d9085ed7b57a660db01a8b26e80a6bbc08569d256b1187f. Later increments produced against the same frozen I16 reference replace this increment rather than accumulating. No change to the census projection here.

W22.I21 | Fresh process timing coverage | stage 2 | astra-w22 | high extrapolation risk | this note | 0 μG | 0 incremental B | 0 incremental CPU s.

## Control and axiom audit

At e6ad88d47 each of the 17 original files differs from its parent only by the final probe marker. Removing those markers and applying the recorded section wrapper order with a first-use external import union reconstructs WholePilotB003 at 4fd523b6f byte for byte. This verifies the source comparison before considering timing. The job logs contain all 147 expected axiom reports. Of these, 79 require none, 3 use propext, 4 use propext and Quot.sound, and 61 use all three standard axioms. No other axiom was reported. Run scripts/NonceFreshAxioms2752.py with the queue builds directory and a fresh output path for the module, declaration and axiom table, SHA256 b3641cf1ffc7573ac89f57a75f469354da24e7c92421aef4f7f8335255ca043e.

Compare CPU with the two prior predictions in WholePilot2752 at 4fd523b6f. The larger TR7 estimates of 42.10, 86.34 and 147.88 differ from observed B003, B032 and B009 by +61.63, −28.67 and +382.02 seconds respectively (actual minus predicted). B009 consumed 5.11 times B003 CPU despite 36% of its source size. Treat these as selected cases. They do not estimate population rates.

## Frozen FullScope comparison

Sum the frozen body prices for field seven of WB.360.tsv, counting each of the 129 original members once. Compare with the merged process using the FullScope clipping rule, max(user − 3, 0) + max(system − 6.4, 0). For gross CPU add one 9.4 s launch per bundle to the prediction. Differences are measured minus predicted in seconds.

| Bundle | Members | Predicted body | Clipped body | Body difference | Predicted CPU | CPU | CPU difference |
|---|---:|---:|---:|---:|---:|---:|---:|
| B003 | 17 | 116.09 | 95.77 | −20.32 | 125.49 | 103.73 | −21.76 |
| B032 | 40 | 73.32 | 48.92 | −24.40 | 82.72 | 57.67 | −25.05 |
| B009 | 72 | 440.35 | 520.50 | +80.15 | 449.75 | 529.90 | +80.15 |
| Total | 129 | 629.76 | 665.19 | +35.43 | 657.96 | 691.30 | +33.34 |

B003 and B032 used less than 6.4 s of system time, explaining the distinction between body and gross differences. The 5.07% combined gross overrun partly cancels sizable individual errors. It is unsuitable as a general adjustment factor. Only paired measurements can separate the observed cost of merging from pricing error.

Run scripts/NonceFreshScope2752.py with WB.360.tsv, the FullScope price file and the timing TSV. It checks the frozen input digests and member coverage. All 129 price blobs match the original source blobs at 4fd523b6f, and all three timed hashes match the corresponding merged sources at that revision. Output SHA256 a88cc70366f865705f72c4cf9104a0400b0367293e11b15dc50cf490a3d7b772. This updates W22.I21 without changing census charges.

## Original module controls

The 17 orig003 targets at e6ad88d47 have a frozen body prediction of 116.092438 s and a gross prediction of 275.892438 s. The expected merged saving from 16 fewer launches alone is 150.40 s. Report measured original CPU minus 103.73 s for the observed saving. Subtract 150.40 s from that saving to test the launch-only prediction.

The 40 untimed40b targets at 70f8e96ee have a frozen body prediction of 470.859236 s and a gross prediction of 846.859236 s. Alias29Eval5206 and Alias29Eval5207 occur in both control sets. This gives 55 distinct original modules. Retain both measurements of the two repeats for within-module variation. Count each original only once for coverage.

For each target the probe source equals the corresponding frozen price blob followed by the job-specific suffix, including one preceding line break for untimed40b. This establishes body identity without claiming an exact source digest match to the historical blob. Run scripts/NonceFreshControls2752.py with price and the timing TSV. The first table snapshot gives SHA256 d95acaf3c231c92959a13228feaf00b303171cfe7f9d4a017e743e49ab027ce3 with no controls timed yet. The script reports cost differences only for measured targets and sums only complete sets. Check queue status separately before accepting a pair.

## Paired kernel timing protocol

W22.I22 | Kernel share measurement | stage 2 | astra-w22 | high extrapolation risk | paired profiler logs | 0 μG | 0 incremental B | 0 incremental CPU s.

The standalone measurement revision 4b076c6c5501c4bf0e8d46a11bdd672ed4c30480 must never be merged or used as evidence of proof acceptance. Its parent 476ba3f8dbcbc04c7524d234b3771dd2a982f54b is the full profiler control. Both use the same profiler settings. The probe adds only a unique comment and a command disabling kernel type checking after the imports. Lean 4.33.1 Lean/AddDecl.lean routes affected declaration additions through the unchecked path. Identical axiom reports would give a consistency check on declarations, without certifying a proof.

Run scripts/NonceFreshKernel2752.py with the builds directory and the timing table. It checks both source transformations relative to 4fd523b6f. Require a single successful timed target per revision and bundle with matching hashes and completed queue metadata. Report CPU as user plus system. Let F and P denote full and probe CPU. Report F − P, (F − P)/F, and F − P − 0.30F. Use the ratio of sums for the pooled share. Include negative differences. This estimates the effect of turning off the check on the entire process, including launch and profiler overhead in the denominator. Run variation can affect the difference. Compare F separately with the unprofiled original. Do not substitute the unprofiled original for F.

Compare all axiom report lines with multiplicities, also recording order. Refuse unexpected axioms and incorrect report counts. The first run on timing table 9c7c2a12f7cf292db467935196b8da1299f1726c1cb68adda785cd3a702e4e29 verified the two transformations in all three bundles and read all 147 original reports. No profiler pair recorded at that snapshot. Output SHA256 53aa504b6d57ccbebde3b58c7d82d1e6a1e0682c204b4af5c23726b345fcc598.

For W22.I21 the same timing snapshot gives 63 additional exact matches over I16, replacing the earlier 38 above. The clipped sum is 28.48 s with 7860 unknowns. Increment SHA256 883c187c0dca1d8a06afee3fcffc142e16a012d417e044d1158c4be05ceb1aa5. The completed amineowner6 job had two timed dependencies, nine blocked modules and two failures, SignLogOwnerRing2752 and SignLogInstalledRows2752. Exclude both failures.

## Full profiler controls

The three P-20261231T051304-primary-prof jobs passed at 476ba3f8db. All 147 axiom reports matched the original unprofiled reports line for line in order. CPU difference is full profiler CPU minus unprofiled CPU. The last two columns are cumulative Lean profiler timers in seconds.

| Bundle | User | System | CPU | Real | RSS bytes | CPU difference | Elaboration | Type checking |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| B003 | 105.64 | 6.56 | 112.20 | 118.26 | 7157219328 | +8.47 | 113 | 113 |
| B032 | 65.84 | 8.07 | 73.91 | 106.99 | 7149453312 | +16.24 | 62.8 | 13.7 |
| B009 | 558.47 | 21.01 | 579.48 | 627.17 | 6395379712 | +49.58 | 616 | 694 |

Combined full CPU was 765.59 s versus 691.30 s unprofiled. This comparison includes run variability. Lean 4.33.1 Elab/Tactic/Decide.lean calls mkAuxLemma synchronously in doKernel. AddDecl.lean profiles checking when adding declarations. A single operation can contribute to nested timers. B009 accumulated more checking seconds than elapsed seconds. Do not add these timers or use them to infer a CPU share.

Timing SHA256 dccebfcae22c4f6606469bb7e6de65f6a0fa5c74c4242188c2afe56b610fed19. NonceFreshKernel2752.py output 44b0392352f6ab226db884fad58b4694fb36ea05234d938e51b500b5558ce24f with all full controls and no skip probes. Increment e67789a642cb3d931330577350ebc47bcbd4238d1b91cdbe730e2b9684bf9c6c replaces previous snapshots with 86 additional exact matches over I16, 31.62 clipped seconds and 7837 unknowns. Exclude capsplit4, which failed with a memory exception in Uniform2752FinalPProductScalarCellsE at 16777461760 B and 1253.27 CPU s.

## I14 import pair

Both 052829 primary I14 jobs passed. The direct entries replaced the umbrella Mathlib import by Mathlib.Tactic and Mathlib.Data.Nat.Bitwise. Both clients kept identical source. All seven processes in each arm built fresh. Twelve emitted axiom reports matched by module and text. Pair script output SHA256 c949a5c85a17b8d190a297439e9305b78805af7fd635b2d556a72ea377398c65. Timing snapshot ec653a3bcd1ce4eb80c823b995477d7037f1d1feff91c55442110f8a6ffa53d6. Reproduce with the I14 command in Handoff_W22_2752.md.

| Arm | User | System | CPU | Sum real | Max process RSS B |
|---|---:|---:|---:|---:|---:|
| Control 76bdfb28c | 19.76 | 33.25 | 53.01 | 140.82 | 5882593280 |
| Treatment 5c40f162c | 11.44 | 15.96 | 27.40 | 115.38 | 2993356800 |

W22.I14 | stage 2 | astra-w22 | high extrapolation risk | seven matched processes | 0 μG | +195 B | −25.61 CPU s.

The five direct entries saved 18.82 CPU s and the unchanged MarkedTail and ReaderExchange clients saved 3.60 and 3.19 CPU s. The measured total saving exceeded the 3.71 s preregistered value by 21.90 s. Median paired RSS fell by 2889236480 B, slightly below the predicted 2913959936 B reduction. Four of the seven elapsed times increased. Keep the measured reduction specific to these launches. I15 overlaps this experiment.

## I15 import pair

Both 052829 primary I15 jobs passed. ReaderPMCopies2752 and ReaderPMTuple2752 were the two additional direct entries beyond I14. All nine modules compiled fresh in both arms. All 21 axiom reports agreed by module and text. Pair script output SHA256 7dbb34765f8884a987d47e1c4506fe24d0897e827794d04dcd4c7e1629c0060e. Timing snapshot 95286c1af13ee08a322d73fd4898ddb3737e849186bf88afad213f87adec25a0. Reproduce with the I15 command in Handoff_W22_2752.md.

| Arm | User | System | CPU | Sum real | Max process RSS B |
|---|---:|---:|---:|---:|---:|
| Control 39a4764db | 25.55 | 44.77 | 70.32 | 307.21 | 5882740736 |
| Treatment 91b41509b | 15.00 | 21.18 | 36.18 | 77.34 | 2995273728 |

W22.I15 | stage 2 | astra-w22 | high extrapolation risk | nine matched processes | 0 μG | +273 B | −34.14 CPU s.

The direct entries saved 25.36 CPU s. The two unchanged clients saved 8.78 s. All nine CPU and elapsed differences were negative. The median paired RSS reduction was 2889646080 B. On the same seven modules the measured reduction was 27.31 CPU s in I15 and 25.61 s in I14. The additional two entries contributed 6.83 s. Thus subtracting the two headline savings overstates the two extra modules by 1.70 s. Do not add both pilots or apply per-process savings to untested bundles.

The corresponding I21 increment SHA256 755e0ff5eb7bbf481edcc46f3fabfb39799664f339e10d96d8c33e7b759bb64d replaces earlier increments with 126 additional exact matches, 2134.25 clipped seconds and 7797 unknowns.

## Minifier controls

W22.I26 | stage 2 | astra-w22 | high extrapolation risk | ten selected sources | 0 μG | −191448 raw B in sample | CPU unmeasured, zero credit

At f9d2b4ebb5fd92237ad64dcdc8a64a9801c2627b the ten mintest1 targets occupy 127663 B including ten 22 B probe lines, or 127443 B without them. Their parent cbe2fa0a92 agrees byte for byte with main 7eb47ddeb on these files. The baseline is 318891 B. Seventeen of the 21 original axiom queries disappear. The corresponding theorem or definition headers are absent in the same source files on a textual check. This does not prove that removing those declarations is safe.

| Module | Original B | Test B with marker | Queries before | After | Historical CPU s |
|---|---:|---:|---:|---:|---:|
| Alias29Fees | 17452 | 940 | 2 | 0 | unknown |
| Alias29Sections | 124257 | 18738 | 2 | 0 | unknown |
| Alias29Images | 75742 | 66170 | 2 | 0 | unknown |
| Alias29WaveGaps | 11191 | 948 | 3 | 1 | unknown |
| Short2755 | 11692 | 1124 | 3 | 0 | unknown |
| Match_CodeWBase | 32211 | 7366 | 0 | 0 | unknown |
| Alias29Blocks | 39430 | 28845 | 2 | 0 | unknown |
| Uniform2754FinalPStrong | 1122 | 1139 | 0 | 0 | 14.69 |
| Uniform2754PairedLowVector | 1135 | 380 | 0 | 0 | unknown |
| Uniform2752FinalPProductCell17_16Data | 4659 | 2013 | 7 | 3 | 8.50 |

The retained queries are forecast28, step_ok_all, hOe17_16 and receipt17_16. The last three have two historical records each reporting propext, Classical.choice and Quot.sound. The 8.50 s median comes from 8.16 and 8.84 s. For FinalPStrong only one exact record had the required manifest. No axiom comparison is possible in a module with zero retained queries.

Run scripts/NonceMinTest2752.py with the mintest1 job's source repository, queue builds directory and fresh output path. Supply a fourth argument naming a separate control job to use it instead of historical records. The script checks complete reports including multiline lists by full declaration name, preserves multiplicities, and compares only retained names. The report stores times in centiseconds and RSS in bytes. The initial historical snapshot has SHA256 241df6b66b52656250fccea01ea52a71ba3d14d3004a197b013f3320a27d913f. Require completed job status before using process records as a paired result.

### Dropped query audit and matched control

The control bramcohen/astra-w22-mincontrol at 959def9a3463801e01f2e5fbb136530dc1d9458b appends precisely the same 22 B line to the same ten modules on parent cbe2fa0a92. The script now requires the exact control SHA and byte-identical marked sources in control mode. Its historical output is unchanged.

Each dropped axiom command names a unique original declaration in the same file. The following 14 theorems and three definitions were removed. No retained declaration lost its query in these ten sources.

| Source | Removed theorems | Removed definitions |
|---|---|---|
| Alias29Fees | paid_search, all_fees | |
| Alias29Sections | sign_CODE_check_hmsg_at, verify_CODE_check_hmsg_at | |
| Alias29Images | admission, sizes | |
| Alias29WaveGaps | shorten, forecast73 | |
| Short2755 | packed, level, moment_lt | |
| Alias29Blocks | run0, run5 | |
| Uniform2752FinalPProductCell17_16Data | roundOffers_Oe17_16 | cellTableV2_17_16Of, cellTableV2_17_16, cellTable17_16 |

Sixteen identifiers have no remaining whole-word occurrence in their corresponding minified files. The one remaining occurrence of sizes is the field initializer in candidate. It is distinct from the removed theorem Alias29.Images.sizes. This is a source audit. A zero-query module supplies no evidence of equality between built axiom reports.

## B003 matched result

W22.I21 | stage 2 | astra-w22 | high extrapolation risk | 17 original processes against one merged process | 0 incremental μG and B | −27.52 CPU s in this pair

Both jobs passed. Every target compiled fresh. The two manifests have exactly the same 19 cached dependency triples of module, source digest and trace. The axiom reports match as multisets of 21 complete lines. The source reconstruction above checks the relationship between the 17 marked originals and the bundle.

| Job | User | System | CPU | Sum real | Max process RSS B | Clipped CPU |
|---|---:|---:|---:|---:|---:|---:|
| 060136 orig003 | 115.27 | 15.98 | 131.25 | 180.68 | 4326129664 | 67.92 |
| 042812 pilotB003 | 98.77 | 4.96 | 103.73 | 120.99 | 6919290880 | 95.77 |
| Merged minus originals | −16.50 | −11.02 | −27.52 | −59.69 | +2593161216 | +27.85 |

Measured gross CPU fell 20.97%. Dividing the net saving by 16 eliminated processes gives 1.72 s per process in this case. The launch-only prediction overstates the saving by 122.88 s. All 17 original system times were below the 6.4 s clipping threshold. The amount subtracted by clipping fell from 63.33 to 7.96 s, a difference of 55.37 s, partly offset by the 27.85 s increase in clipped CPU. These are accounting identities. They do not isolate actual startup cost. The largest original RSS came from Alias29Eval4207, which also had the largest gross CPU at 16.57 s. Sum real does not measure parallel completion time.

Timing snapshot 55c5a3f25117a220fce88b68a18e99ac5bf5e9c8914dc6f731e6eaf825bc6ad2. Control report df5799414c02d4c08e6ae397d5e8916b81e08e2259acac85d21e57337614e2b2 includes 30 provisional untimed40b records excluded from this comparison. I16 incremental report 0f49d0b0622bb045f64b4600da6ad833a2f2966baef5b55e12c8ffa37db06052 gives 163 new exact matches, 3047.27 clipped seconds and 7760 unknowns.

## Two kernel-share denominators

At primary's request use both the profB and pilotB references. For each bundle let K be measured ktcB CPU. NonceFreshKernel2752.py reports 1 − K/F using the matching profiler control F, then 1 − K/U using the earlier unprofiled control U. The latter comparison changes two settings. Use it as a sensitivity check. Preserve signed differences and compare the axiom lines to both references. Do not combine clipped CPU with gross CPU.

| Bundle | F | U | K for 30% of F saved | K for 30% of U saved |
|---|---:|---:|---:|---:|
| B003 | 112.20 | 103.73 | 78.540 | 72.611 |
| B032 | 73.91 | 57.67 | 51.737 | 40.369 |
| B009 | 579.48 | 529.90 | 405.636 | 370.930 |
| Pooled | 765.59 | 691.30 | 535.913 | 483.910 |

The last two columns are thresholds, not observations. For the selected sample the pooled estimate is 1 − sum(K)/765.59 and the sensitivity result is 1 − sum(K)/691.30. B009 contributes about 76% of the matched control CPU, so include individual shares with the pooled value. Do not average the three percentages equally. A failed job or changed axiom report requires separate review before any forecast update.

The matched minifier control is P-20261231T075148-primary-minctl1. Use that job ID as argument four of NonceMinTest2752.py.

### Queue rejection of mintest1

The job entered the queue's bad directory before any build manifest or process log was produced. It supplies no timing, proof or axiom evidence. The matched report with minctl1 still queued has SHA256 0c1f5372806782243ba13a4d2b78a5bfa810bfcbcefe5bd0b8c71efa8b22646b and zero pairs. No CPU difference is available.

Rechecking the queue's staged source snapshot of 6259 files produced 17 scanner hits and 15 distinct flagged files across the scanner and queue regular expression. None of the ten probes was flagged directly. Twelve macro lines occur in Alias29PreBlocks, Alias29PreTools, Alias29SrBatch, Alias29SrBatchUBlk, Alias29SrSort, Alias29TreeLeafBase, Alias29TreePoly, Alias29TreeStep and Uniform2754ChainWarmProofTraceWildCore. All nine files are on the W17 rewrite list. Five substring matches in AdaptivePoissonDom come from the identifier relab. Five further expression matches are prose in MixedChainRounds, Uniform2754ChainRepairPhysicalPiece, Uniform2754HighSourceOrderedEventBox, Uniform2754HighSourceTurnExact and Uniform2754LightSleepyPascal. Any revised submission requires its own source check and queue result.

## Measured isolated probes

W22.I22 | stage 2 | astra-w22 | high extrapolation risk | isolated timings only | 0 incremental μG and B | CPU effects below replace placeholder assumptions in these samples only

The unchecked jobs are measurements only. Uppercase F uses the same profiler settings, U uses the original unprofiled build and K is the isolated measurement process. Time columns use seconds and RSS is bytes. A positive difference means CPU saved. Each completed row had identical axiom lines in order across the three arms, and identical cached module names, source hashes and traces. NonceFreshKernel2752.py checks the cache triples before pooling.

| Bundle | K user | K sys | K CPU | K real | K RSS | F − K | Share of F | U − K | Share of U | Reports |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| B003 | 2.48 | 2.57 | 5.05 | 19.45 | 3029221376 | 107.15 | 95.499% | 98.68 | 95.132% | 21 |
| B009 | 4.19 | 1.79 | 5.98 | 14.88 | 1789657088 | 573.50 | 98.968% | 523.92 | 98.871% | 66 |
| B032 | 62.48 | 7.94 | 70.42 | 110.64 | 7034667008 | 3.49 | 4.722% | −12.75 | −22.109% | 60 |
| Pooled | 69.15 | 12.30 | 81.45 | 144.97 | 7034667008 | 684.14 | 89.361% | 609.85 | 88.218% | 147 |

All three jobs completed successfully at the pinned measurement revision. Pooled real is a sum and pooled RSS is a maximum. The 89.361% matched estimate exceeds the 30% placeholder by 59.361 percentage points, or 454.463 CPU seconds in this sample. B032 shows the danger of extending the pooled estimate beyond this mix. It used 70.42 of the 81.45 remaining CPU seconds. The 16.24 s difference between its two controls exceeds its matched 3.49 s saving. The negative mixed result is sensitive to profiling and run variability. Give separate weights to execution-heavy and ordinary proof workloads when transferring this measurement to a forecast. Neither the unchecked runs nor agreement of their reports establishes proof validity.

Timing table SHA256 5e66b30242157e7c40e83d8afa53fd2bf7f2baa223c168e6cbb57022b7b68878. Complete comparison SHA256 56338c30d4189143804bad10b54ca3fd3c75413eebc45438d5027559686732df. All nine pairwise checks of report multiplicities and order returned true.

## Stratified follow-up

W22.I27 | stage 2 | astra-w22 | high extrapolation risk | 13 paired probes | no incremental μG, B or CPU credit

Design and module lists are in KernelStrata2752.md on bramcohen/astra-w22-strata at 3e77e9ed8e6297b29e762475914b7e78e7fad858. Fetch bramcohen/astra-w22-strata-measure-only at 5a6c407d7a5dbe2c290e1bf5b60402e8667ce20a for the input objects without merging it. Use scripts/NonceKernelPairs2752.py with the queue builds directory as the sole argument. The script reads only completed jobs for the pinned SHA and requires a separate successful fresh target in each arm. It verifies the paired payloads, manifests, dependency trace and source triples, timing records, object presence, strict per-process 8000000000 B cutoff and all axiom report counts and multisets. It retains signed shares. A missing or excluded pair suppresses the combined estimate.

The initial report SHA256 is 6acef9eacf909feb15a8379f45cdc5e042e515adafff690675048393821292f7 with no results. Parser regression on the three earlier plain pilots reproduced their timing tuples, dependency counts 19, 857 and 9, and axiom counts 21, 60 and 66. A synthetic 30% share in all 13 pairs returned 30% in every class and both aggregates. The route-byte calculation uses the original 112971588 B class inventory. Neither this calculation nor the unweighted sample CPU ratio substitutes for measured route CPU weights.

### Coverage for class weighting at 10:08 UTC

W22.I27 | stage 2 | astra-w22 | high extrapolation risk | 0 incremental μG, B or CPU credit

Run KernelCoverage2752.py with the I27 route classification, 05:30 archive and fresh timing table. It retains successful single-process timings matching the module name and source digest, with a matching manifest, and deduplicates overlapping extracts by job and module. Each measured module contributes its median CPU seconds across observations. Summing the individual minima or maxima gives 154844.54 or 163256.38 seconds. These describe dispersion from repeated observations of 2184 modules. Imported objects, machine load and build conditions may differ even for identical sources.

| Class | Timed / total | Timed raw B | Class B covered | Sum median CPU s | Measured CPU weight |
|---|---:|---:|---:|---:|---:|
| K | 1174 / 4030 | 15786389 | 28.54% | 119411.380 | 75.331% |
| T | 3208 / 10571 | 16903723 | 36.67% | 34237.785 | 21.599% |
| D | 48 / 84 | 6714301 | 72.25% | 1892.925 | 1.194% |
| G | 267 / 1342 | 489984 | 21.55% | 2974.525 | 1.876% |
| All | 4697 / 16027 | 39894397 | 35.31% | 158516.615 | 100% |

K accounts for 48.96% of selected bytes and 75.33% of observed CPU. The latter weight applies only to the timed subset. Leave the other 11330 modules unestimated here. Use the forecast owner's class-specific projections for the entire route.

Fresh table SHA256 6ca46706042c2ce49eb6b026ea5136f4f191152c180923d73854981868423162. Coverage stdout SHA256 e59d0b02f2f833da9a3ce72052b10293a2714bf3b2127f8fc6b7ab3ba585b48a. For the separate I21 comparison against I16 the same timing table gives 632 new exact matches, 7291 remaining and 3251.04 clipped s, replacing earlier increments. Increment SHA256 6ad27711dd8bef5629b31a3e702b4e81d9e0bed87c5f74a7ee1bc7298d396c3b.

## Completed 40 original controls

W22.I21 and I27 | stage 2 | astra-w22 | high extrapolation risk | 0 incremental μG, B or CPU credit

The untimed40b job at 70f8e96ee passed all 40 targets. The probe marker checks above pass. Target user 2022.75 s, system 186.53 s, CPU 2209.28 s, summed wall 2521.89 s. Largest target RSS 9243099136 B in Alias29ContactsPairSmall4W2. The gross prediction of 846.859236 s was low by 1362.420764 s. Clipping launch costs separately gives 1973.86 s against the predicted body 470.859236 s.

| Selected targets | Count | Gross prediction s | CPU s | Actual minus prediction s |
|---|---:|---:|---:|---:|
| Alias29Check27A and 28A, C, D, E | 5 | 98.590028 | 1197.48 | 1098.889972 |
| Other Alias29Check | 13 | 273.932549 | 472.43 | 198.497451 |
| Remaining controls | 22 | 474.336659 | 539.37 | 65.033341 |

Five probes account for 80.657% of the net underestimate. In particular Check27A and Check28A cost 226.03 and 232.01 CPU s despite their 790 B original sources. I27 labels both as glue. Each has one kernel decision for six theorem headers. Neither short length nor low evaluation density rules out expensive work. G1 has zero counted evaluations in all four files. Do not apply G1 as an unqualified estimate to the 35 G files with evaluations (34332 B including 22 Alias29Check files). Preserve the original strata for reporting and flag this subgroup separately. Timing alone does not identify which phase consumed that CPU.

The two repeated Eval5206 and Eval5207 probes cost 10.86 and 10.96 CPU s versus 10.43 and 10.47 in orig003. They still count once each for original module coverage.

Timing table SHA256 fd58a5ddf7c5409af71a8a194a6276e018c87fca50a65bdfe32aa64469f54805. NonceFreshControls2752.py stdout 4a44222af0c0e6196af5215fb213e14288e32c4bbd99a4e84bf5a3c090f43dc1. I16 increment 8d6a8b4d0e093d2af222955eb33a040ac192e8887379c9dd4132160a38ccdec9 replaces previous increments with 713 extra exact matches, 7210 remaining, 3268.01 clipped seconds.

### Check against the dependencies of the same job

Run KernelControls2752.py with the frozen price table, timing table, I27 route labels and control stdout above. Report SHA256 5ce8547f26e6c9aeaeda767c6f03ebc6e004fc8324d9ac59eb4664e342ef7e47. All 408 timed dependencies match the route digest and price blob. The 40 controls use marker checks. One priced target, Uniform2754PairedLowProfile28B9H4, differs from the route blob and stays outside class totals at 5.05 CPU s. The comparison uses the frozen price throughout.

| Timed subset | Modules | CPU s | Gross prediction s | Actual minus prediction s |
|---|---:|---:|---:|---:|
| Dependencies with Alias29Check prefix | 31 | 3174.44 | 601.933939 | 2572.506061 |
| Other dependencies | 377 | 3044.06 | 4325.681023 | −1281.621023 |
| All dependencies | 408 | 6218.50 | 4927.614962 | 1290.885038 |
| Targets and dependencies with Alias29Check prefix | 49 | 4844.35 | 974.456516 | 3869.893484 |
| All other timed processes | 399 | 3583.43 | 4800.017682 | −1216.587682 |
| All timed processes | 448 | 8427.78 | 5774.474198 | 2653.305802 |

The six additional A files in G (07, 08, 09, 10, 14, 15) cost 553.54 s versus 114.637020 s. Along with 27A and 28A this is 1011.58 s on eight files versus 152.884394 s. Other G dependencies cost 230.27 s versus 401.396414 s. Prioritize separate accounting for the retained Check modules, conditional on which survive later source changes. The groups were identified after seeing the controls and share imports. These observations do not estimate a population-wide multiplier. Cached prerequisites and wrapper overhead are excluded.
