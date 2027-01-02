# Time gate for the 2,752-byte certificate

The 34,500 s planning target covers clean build, exports and fresh kernel replay. The [venue limit](https://github.com/Layr-Labs/shrincs.golf#verification-workflow-and-build-caches) is 36,000 s on two CPUs with 24 GiB. The target leaves 1,500 s below that limit. The project lead reports 34,056 s for the leader’s venue run, 444 s below the planning target. A separate older Linux arm64 VM run on the accepted `be1a028e` snapshot measured 7,673 s build, 173 s export and 13,617 s replay from two-second process and cgroup samples.

The working candidate is the conditional bundle at `e1c68838ba258e771e3325586e015ccac6b15418`. It has 31,446,627 staged bytes and 478 Lean files, measured by staging Mode S2 with packer `a5fa905a9326bfa8a8d15156b19e82035efe9158`, seed 2. The emitted-file digest is `82772168895133f3db18f5be0839a823394fb2ea7376eb9e6f67b6074603827f`. The closed `Uniform2752Certificate2752.images2752_certificate` supplier is missing. The conditional security assembly needs `R`, `low` and `high`, and the conditional certificate additionally needs `sign_moment` and `sign_local`. These inputs are gaps in the complete delivery. [Package measurement](https://github.com/bramcohen/shrincsplus-ring-golf/issues/560#issuecomment-8293136627).

## Observed work and budget

| Area | Original suppliers observed / retained | Measured host process CPU s | Estimated replay CPU s on observed subset | Proposed venue wall allocation s |
|---|---:|---:|---:|---:|
| Reader | 214 / 1,810 | 8,971.35 | 3,804.41 | 17,000 |
| Signer and keygen | 1,143 / 1,846 | 11,241.25 | 841.46 | 6,200 |
| Ledger | 10 / 271 | 110.10 | 20.92 | 3,000 |
| Interior and rim | 0 / 210 | Unmeasured | Unpriced | 4,300 |
| Shared, unclassified and export | 1,870 / 6,068 | 16,245.82 on original builds | 1,201.94 before exporting | 2,000 |
| Reserve | — | — | — | 2,000 |
| Total | 3,237 / 10,205 | 36,568.52 partial | 5,868.73 partial | 34,500 |

The archived timing reader from [PR #606](https://github.com/bramcohen/shrincsplus-ring-golf/pull/606) matched source digests, historical manifests and traces. From 483 manifests it found 7,999 eligible macOS process observations for 4,645 original suppliers before filtering on the retained flat set. The measured column sums per-supplier median CPU from those archive samples. The replay proxy subtracts a 3 s floor from median user CPU before applying the observed stratum shares, with 53.65% for the pooled group. The ten High pairs checked against this bundle differ in their source after removing the option line. Their measured delta helps calibrate the model for similar suppliers. It does not time current packed replay. See [KernelPairForecast2752](KernelPairForecast2752.md) and the [rated suppliers](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8293287001).

The budget targets are a planning split. The measured CPU includes work which the packaged build can defer to replay. It should not be added to the replay proxy. The sample excludes unobserved proofs. It also contains the launch and import overhead of separate original files. Earlier partial and full-route models price older inputs and use different estimates. They remain separate evidence.

## Import and memory screens

The exact staged source graph has 2,425 direct import edges over 478 modules. Removing 1,433 graph-transitive edges leaves every source’s reachable dependency set unchanged. This yields zero eliminated candidate object loads. Three warm import-only samples per fixture with pinned Lean 4.33.1 and macOS process timing gave median CPU of 0.43 s for Init, 0.69 s for the cached row supplier and 1.66 s for Lean. If each packed launch costs one fixture-equivalent, 478 launches occupy an estimated 103–397 wall s on two saturated CPUs. Exact packed loading remains unmeasured and the estimate is already inside the build phase. [Import evidence](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8293219996).

There are zero matched Linux memory observations for the ranked top 30. Exact original matches on macOS put FullLowShape4 at 11.67 GiB peak RSS, Shape5 at 10.90, Shape3 at 8.78 and Shape2 at 8.27, from the maximum successful process observation per supplier. Peak for the two packed concurrent builds and the comparator need independent measurement. [Memory evidence](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8293309178).

## Two-job build and serial replay

The source map from [PR #609](https://github.com/bramcohen/shrincsplus-ring-golf/pull/609) reproduces the exact staged digest and matches all 479 output files byte for byte. It attributes 30,390,941 emitted bytes to 10,223 original suppliers. The 3,237 suppliers with matching source observations contribute 10,868,837 of those bytes. The largest observed replay estimates are E039 at 1,908.09 s across 32 of 64 suppliers and E430 at 1,131.85 s across 11 of 18. These rank proof-checking pilots and include the full original donor cost even when only part of the body survives.

Each node of the build graph is one emitted Lean source. Taking every node at unit cost gives a path of 70 nodes and a two-slot schedule of 240 unit intervals for 478 nodes. The weighted central path includes 58 nodes, led by E039 (1,652.36 s), E430 (981.42 s), E443 (314.79 s), E454 (132.19 s) and E447 (130.64 s). [Module ranking and dependency path](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8293491352).

| Estimated host-scale scenario | Two build slots s | Serial replay proxy s | Subtotal before export s |
|---|---:|---:|---:|
| Lower-quartile missing bodies | 4,137 | 6,249 | 10,386 |
| Median missing bodies | 4,283 | 6,724 | 11,006 |
| Upper-quartile missing bodies | 5,020 | 9,188 | 14,208 |

For each observed supplier, the build weight subtracts the 3 s import floor and the replay component from median historical user CPU. When a supplier lacks measurements, group donor costs by family and emitted body-size class, using a size-only group if the family bin has fewer than eight donors. Use the first, second or third donor quartile as the missing body estimate. Sum the bodies by owner and charge one 1.66 s import/start allowance per emitted module. Topological dynamic programming gives the span. Longest remaining path first provides a two-slot simulated schedule with no extra memory admission rules. Replay adds the observed and imputed one-core work once for each represented supplier.

The subtotal applies to the conditional artifact and uses macOS CPU proxies, absent-body imputations and jobs that can overlap freely. It provides no venue conversion, export allowance or price for the missing closed proof. It does not establish headroom to 34,500 s. The older [full-route forecast](KernelPairForecast2752.md) uses a wider scope and a different model. Split independent checks for the build lane only after confirming a shorter measured path, and price any actual replay reduction separately.

## Acceptance measurement

Run a clean venue verifier with exactly two CPUs and the pinned toolchain after the closed theorem is present. Record the emitted-file digest, the source and dependency manifests, queue start and finish for each compile, full process CPU and RSS, and the exports and comparator wall time separately. Record peak cgroup memory and swap throughout. Compare each run on the original and proposed artifact with the same proof statements and allowable axioms. Check the complete 36,000 s time gate only on the exact exported closed theorem.

## Regeneration and kernel-on staging

The source scan of the combined bundle at a466b0d9b90d1145c0b0153420559362e3935010 found zero banned tokens and zero kernel-bypass options in the 15,484 present tracked sources. Mode S2 added 580 kernel-bypass directives during staging. Mode S1 emitted the same package after omitting those directives. It measured 54,394,179 bytes across 583 entries and still exceeded the size gate. Use Mode S1 for kernel-on build measurements. The older split between build and replay is a historical model for its own artifact and must be remeasured for the kernel-on package. [Source-gate and paired staging measurement](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8295563495).

The sieve regeneration variants share the same data and appear as alternatives in the time ledger. Measurements below used Lean 4.33.1 on arm64 Linux with one Lean thread per process. The paired Data5Rows probes used identical cached prerequisite objects, clean target outputs, and a cgroup with two CPUs, 24 GiB and zero swap. Elapsed times are GNU time results for completed probes. The 3,600 s invocation cap provides the censored lower bound for the integrated variant.

| Work | Measured elapsed | Time-forecast treatment |
|---|---:|---|
| Data5Rows, literal parent a466b0d9b90d1145c0b0153420559362e3935010 | 3.34 s | Matched data-only baseline |
| Data5Rows, integrated generator 116bc0ac0b94a1faa9d805c0a6f47b11df8aec06 | 3,600 s cap, right-censored | Approximately +3,597 s wall on this module |
| Data5Rows, alternative generator fdbe724fb0ee386d03eaf0c0b26ded172b7425da | 2.33 s after a 3.19 s generator build | Charge the shared generator once. Hold a zero planning delta for this data-only probe. |
| Certificate widthMask, 198 exact inputs | 5.70 s literals, 4.37 s regenerated | Zero added decoder time at planning precision |
| Bundle decMask, 198 exact inputs | 4.47 s literals, 2.68 s regenerated | Alternative width-mask row. Count one decoder row. |
| Certificate rankFields, six exact inputs | 6.91 s literals, 1.42 s regenerated | Zero added decoder time at planning precision |

The isolated width and rank comparisons put both treatments in a single module under the same imports. Separate Lean modules checked every regenerated value by reflexivity. The dependent proof work and the packed replay require separate estimates. The 116bc0ac0b sample adds approximately 3,597 s wall on one data-only module at the cap. Its ordinary-bin controls did not run after that timeout. The rest of this variant, including the full 4,300 s interior and rim allocation, remains unpriced. [Censored result](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8296298115). [Sieve and rank timing evidence](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8295614582) [Certificate width decoder](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8295520979) [Bundle width decoder](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8295569373).

Two more fdbe724f data-only probes completed. Literal and regenerated wall times were 18.16 and 8.60 s at q=0, and 4.89 and 5.08 s at q=19. Across the three sampled rows the elapsed increments were −9.56, −1.01 and +0.19 s. I allocate an estimated 3–10 s for fdbe724f family regeneration at planning precision, including its shared generator. I use the observed largest positive elapsed difference as a sensitivity, and take zero speedup credit. The full Data0 pair is recorded below. [Paired row evidence](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8295736172).

| Later regeneration groups | Measured literal wall s | Measured regenerated wall s | Estimated added serial build s |
|---|---:|---:|---:|
| RS-21, five ledger definitions | 1.59 | 1.85 | 0.26 |
| RS-21, 1,266 base-90 numerals | 15.94 | 34.04 | 18.10 |
| RS-25, 17 first-book rows and the sweep ratio table | 75.85 | 21.02 | 0 |
| RS-26, nine zero-run numerals | 77.43 | 12.48 | 0 |
| RS-30, warm digits, signer code and late product data | 13.79 | 9.32 | 0 |
| Certificate paired boundary/mass/row literals, 129 calls | 12.59 | 15.84 | 3.25 |

The later rows use paired isolated data definitions, with one thread and the same Lean 4.33.1 environment. The estimate adds approximately 22 s of serial decoder work to the regeneration ledger for RS-21 and the paired tables. The certificate's six packed RankCache fields and the bundle's alternative zero-run encoding overlap. A build includes one encoding for those fields. The dependent proof checks, memory-constrained scheduling and packed kernel replay require separate observations. [RS-21, RS-25 and RS-26 measurements](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8295941319) [RS-30 and paired data measurements](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8295964692).

The full alternative Data0 timing pair has completed against the literal parent. At a466b0d the literal module took 2,615.52 s wall and 2,489.95 s CPU. At fdbe724f the regenerated module took 2,507.03 s wall and 2,379.46 s CPU. Peak RSS was 7,069,888 and 7,011,844 KiB respectively. Both met the 11 GiB process screen and exceeded the 1,800 s planning target. This one pair adds no full-family time-savings credit.

The 609a99d rim arithmetic replacement also completed four matched kernel-on module pairs.

| Module | Measured parent wall s | Measured regenerated wall s | Measured CPU increase s |
|---|---:|---:|---:|
| ScaleSides | 158.32 | 256.92 | 96.60 |
| ScaleCenter | 91.71 | 241.50 | 147.94 |
| ScaleOne | 24.58 | 52.08 | 27.71 |
| ScaleDuo | 116.71 | 137.40 | 22.56 |

I add 295 CPU s for these four edited suppliers. Their measured serial wall increase is 296.58 s. For a planning estimate, two build slots could distribute this to approximately 148–297 wall s, depending on the critical path. Candidate process peaks were all below 3.55 GiB. The other 17 rim changes and packed replay remain unpriced. [Completed kernel-on pairs](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8296134878).

The RS-40 LateDirect replacement built both sampled frame modules and their
32-module prerequisite closures with kernel checking on. GNU time measured
CPU increases of 4.34 s for Frames7 and 13.46 s for Frames28. Their peak RSS
increased from 1,592,396 to 1,600,128 KiB and from 1,596,156 to 1,602,768 KiB.
A separate Tables-only pair measured a 5.05 s CPU increase and a peak RSS
increase from 825,044 to 1,192,972 KiB. The planning ledger allocates 22.85 CPU s
for these measured regeneration costs. The full closure took 490.62 and
332.77 CPU s in the two runs. Unchanged prerequisites varied materially, so I
give no family-wide speedup credit. The other 20 frame modules and packed
replay remain unmeasured. [Tables-only pair](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8296409800)
[Completed frame pairs](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8296600232).

RS-33 adds no `decValT` execution in the tracked closure. The seven new calls
lie outside both reduced roots. The RS-43 and RS-44 regeneration edits are
also outside those roots at bundle 2cb6ad174fc5acab1938b7bd9471c03c752ab2ff,
so the direct time ledger assigns them zero. [Reach checks](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8296547380).

The four Late22 replacements at fd9c27ff721fab7e5b86e1c5c6ff03b93525a128 and
the literal versions both passed in their 13-module Linux closures. The
four edited modules measured 118.40 to 97.01 s of serial wall time and
117.84 to 96.37 s of process CPU time. Peak process RSS for the edited
modules was 1,293,452 to 1,294,016 KiB. The largest positive CPU difference
among the four was 0.74 s, so the planning ledger adds 1 estimated serial
CPU second. The other prerequisite timings varied between the two runs.
[Completed kernel-on pairs](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8296905120).

The following measurements isolate data regeneration on arm64 macOS using
Lean 4.33.1, one thread and BSD time. For a shared decoder, the regenerated
total includes one compile of its module.

| Data group | Measured literal CPU s | Measured regenerated CPU s | Estimated added serial CPU s |
|---|---:|---:|---:|
| LateWeighted Costs and Moments, 187 calls | 29.88 | 16.50 | 0 |
| InteriorBandTicks, 75 calls | 28.31 | 11.95 | 0 |
| LateWeightedShare, 50 recipe lists | 21.38 | 3.43 | 0 |
| RS-58 Nat numerals and Params banks | 5.10 | 5.41 | 1 |
| PairedLowProfile17/28B7/9, 837 calls | 4.35 | 4.82 | 1 |

The RS-58 Params timing uses the layout repair merged at
a3d2054b8cc674f88edcbda2550be2e799a9fddd. The preceding bundle's instance
failed to parse with the pinned Lean. The repaired isolated module
elaborated the original 132 encoded banks. The PairedLowProfile inputs
were matched numerically against the aligned old literals. These pairs
provide no schedule savings credit. The dependent proof builds and replay
remain separate measurements.
[LateWeighted Costs and Moments](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8296775772)
[InteriorBandTicks and LateWeightedShare](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8296945511)
[RS-58](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8296837161)
[PairedLowProfile](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8296991119).

All seven RS-28 aggregation data-only pairs passed at 4a2c4889
on arm64 Linux. Their measured serial wall times were 86.67 s literal and
36.37 s regenerated, with process CPU of 86.17 and 36.02 s. These
probes omit only the final tab_ok theorem. All seven full modules also
passed with tab_ok and kernel checking on.

| Full supplier | Measured literal CPU s | Measured regenerated CPU s | Measured regenerated peak RSS KiB |
|---|---:|---:|---:|
| AggData0 | 495.87 | 101.67 | 5,072,140 |
| AggData1 | 78.46 | 60.01 | 3,476,580 |
| AggData2 | 72.89 | 67.20 | 4,080,756 |
| AggData3 | 72.04 | 96.01 | 4,679,356 |
| AggData4 | 141.12 | 119.11 | 4,978,964 |
| AggData5 | 79.94 | 73.09 | 5,139,336 |
| AggData6 | 95.00 | 181.43 | 5,124,764 |
| Seven-module sum and peak | 1,035.32 | 698.52 | 5,139,336 |

The complete source family measured 336.80 fewer serial CPU seconds.
The two slower modules, Data3 and Data6, add 110.40 CPU s combined. The
conservative time ledger rounds the measured increases to 111 estimated
serial CPU s. Full packed replay and venue scheduler time are unmeasured.
[All seven full comparisons](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8297834378)
[All seven data pairs](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8297299767).

FrontAll22 built in 51.45 s literal and 43.55 s regenerated on the same
Linux toolchain, with 51.03 and 42.66 CPU s respectively. Peak process RSS
was 2,130,704 and 2,167,164 KiB. The build ledger charges zero added time
for this observed module. [Matched FrontAll22 builds](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8297095311).

The 58 regenerated data definitions in the twelve reached LowTables
modules measured 47.97 s literal and 5.39 s regenerated CPU, including the
one-time decoder compile. This isolated arm64 macOS test uses the
three-field record layouts and the historical Row name. It establishes
an isolated decoder allowance of zero at planning precision. The
integrated imports, kernel proofs and packed replay remain separate.
[LowTables data timing](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8297196474).

At b613edcc the SignLogCode delta-image builder and literal parent both
elaborated from the exact code-body definitions with the unchanged
ImageStreamChunks dependency. A kernel reflexivity proof identified their
full code lists. The isolated arm64 macOS pair measured 1.01 and 1.18 CPU s,
with wall time 3.18 and 6.10 s. The ledger adds 1 estimated serial CPU s
for this supplier. [Image equality and timing](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8297974202).

The reverted MinimalTable generation at ec9ea4a2 was measured on two
complete suppliers with kernel checking enabled. Table5 consumed 97.73
and 114.99 CPU s, with peak RSS 8,795,152 and 8,795,944 KiB. Table0
consumed 90.34 and 111.56 CPU s, with peak RSS 8,714,260 and 8,712,784 KiB.
The two samples add 38.48 measured CPU s together. The current bundle
retains literal suppliers, so the reverted change contributes zero to
the current time forecast.
[Paired kernel-on diagnostics](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8298025424).

The second InteriorBandTicks codec, at 46d4f934, produced kernel-equal
data for all 75 earlier tables. Including the standalone decoder build,
the measured arm64 macOS pair took 23.18 to 21.59 s wall and 9.85 to
10.57 CPU s. The ledger adds 1 estimated serial CPU second for this
codec revision. [Exact table comparisons](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8298275837).

At b3f58998, the SweepWaveBooks data pair used 27.52 and 32.59
measured CPU s on arm64 macOS, with the same cap inputs. The
SweepSelectionCert ratio pair used 1.50 and 8.25 CPU s and passed a
kernel equality check for all 166 data rows. The two observed data
increases sum to 11.82 CPU s. The ledger rounds that to 12 estimated
serial CPU s. The subsequent cc69f994 revert restores the literal
ColumnsTargets and RetainedFrontGaps sources. The reverted Gaps
regeneration was still running at a measured 356 s elapsed sample.
Its literal data body built in 2.54 s. The diagnostic was stopped
after the revert, and the current ledger assigns zero added time to
that reverted body. Full proof builds and packed replay remain open.
[Sweep and ratio pairs](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8299028383)
[Gaps diagnostic and revert](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8299072054).

The following data-only probes used Lean 4.33.1 on arm64 macOS, one thread,
kernel checking enabled, and BSD time. The fixtures used the original
declaration bodies with the data types and pure helpers they require.
The ExitData and Weights alternatives were compiled as individual data
declarations.

| Source and data group | Measured literal CPU s | Measured regenerated CPU s | Estimated added serial CPU s |
|---|---:|---:|---:|
| fa682edc, 35 calls in Isolated, PairTable, PairNumbers and TopAllowanceRows | 5.24 | 4.78 | 1 |
| 9531309c, 8 CompactWindowBank rows | 10.65 | 2.36 | 0 |
| 9b6dcd1a, 7 RootGuardCertTables lists | 2.13 | 1.55 | 0 |
| 9b6dcd1a, 21 calls in ExitData, Weights and HeavyFinalWeights2752 | 3.27 | 2.90 | 0 |

The fa682edc allowance rounds up the largest observed module increase
of 0.22 CPU s. The later fixtures passed kernel reflexivity checks
for all eight compact-window rows, seven root-guard lists, twenty exit
and weight lists, and 51 rational HeavyFinal entries. These timings
carry zero schedule savings. The HeavyFinalDate2752 supplier at
9b6dcd1a still needs the removed finalWQ_eq theorem that connects the
table to W. The fixture only checks equality with the earlier table.
[fa682edc data pairs](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8299126081)
[Compact-window equality](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8299251792)
[9b6dcd1a data pairs](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8299295896)
[HeavyFinal proof gap](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8299260698).

## Full-scope v13 venue forecast

The donor model's median is **40,084 s** on the venue's two CPUs,
before the RP-1 supplier correction and the separate serial RS-11
reserve below. The corrected central planning scenario is **53,940 s**,
19,440 s over the 34,500 s planning target. The leader benchmark
measured 34,056 s. The proposed closing-set cuts require their own
timing.

| Estimated venue wall s | Low | Median | High |
|---|---:|---:|---:|
| v13 control, two-slot kernel-on build | 3,053 | 10,933 | 38,047 |
| v13 control, serial comparator replay | 9,098 | 25,286 | 60,730 |
| Thin reader build and replay | 79 | 474 | 2,586 |
| Remaining inputs and support build and replay | 255 | 2,290 | 16,670 |
| Both exports and challenge overhead | 350 | 1,100 | 2,600 |
| Total, rounded after summing | 12,836 | 40,084 | 120,633 |
| Headroom to 34,500 s | 21,664 | −5,584 | −86,133 |

The measured v13 control uses tree
`a80c31406a1ac0cedaba417ca2b813b6d831dc0d`
(#623 `f490388a89` and bundle `b3f589989c`) and packer
`8d62cda3ff2124a9b26f7bf76a2dd6fb7d263c97`.
The hash of sorted emitted SHA256 and relative-path lines is
`85b48e3f79f417e5d7b100528797cd73524f506bacc54d8587d7abc0a2542d6d`.
A recount measured 39,602,894 B and 575 Lean files. Reproducing the
R4 shake measured 14,168 retained Lean modules and 53,021,680 B.
The separate THIN route uses the earlier measured 260,540 B overlay
increment carried forward as an estimate and an estimated 839,734 B
reserve, for a total of 40,703,168 B. The matched empty WITH_LENGTH
alternative is a separate size line.
[Matched v13 artifacts](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8299129801)
[Thin reader measurement](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8298303869)
[Size scope and reserve](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296159457).

The source comparison matches 2,542 R4 suppliers to the historical
checked-donor blobs. The other 11,626 use the first, second or third
quartiles in donor bins keyed by family, source size and explicit
kernel markers. Sparse bins pool donors. The estimated macOS user
work after removing original startup is 8,962 / 17,677 / 26,973 s
for elaboration bodies and 10,246 / 20,409 / 31,208 s for kernel
work. The estimates include the whole donor body when the packer
retains only part. The source match leaves transitive wall times
unverified.

Of the 575 emitted Lean files, 574 carry `debug.skipKernelTC true`.
For a kernel-on forecast, charge elaboration and kernel work in the
build phase, one 1.66 s host launch/import allowance per emitted
Lean file, and a fresh serial comparator kernel replay. Estimated
two-slot utilization is 97% / 90% / 80%. The phase model has no
measured packed critical path. Price the thin overlay at 1× / 2× /
4× baseline body work per packed byte and the reserve at 1× / 3× /
8×. The median reserve provides an estimated 344 s for
ReachedEstimates, 665 s for ReaderInputs beyond THIN, 655 s for
CertificateSources, 5 s for venue glue, and 621 s for the ten missing
tables and support. The reserve figures are independent of the
observed build and replay work.

The same leader commit `a252721c5fdefe2be26a63fa883734f3ff8259b1`
ran in 34,056 s on the venue. The arm64 reproduction on a
contended host measured 9,541 s for the Solution build, 1,928 s
for Solution export and at least 24,494 s in comparison and replay
before the verifier's time limit stopped it. The measured sum
of module durations was 5,700 s on the venue and 18,300 s on the
VM. Use 0.31 / 0.50 / 0.85 as the build transfer sensitivities
from that ratio. Use 0.80 / 1.05 / 1.39 for serial replay.
The high replay factor rounds the leader's whole venue run
divided by the VM's censored replay duration. It is a scenario
input for this candidate. The macOS-to-VM phase factors are
0.78 / 0.82 / 1.00 for elaboration and 1.11 / 1.18 / 1.40 for
kernel work. The export sensitivities use the local phase timings
as a reference. The result is a planning forecast.
[Venue benchmark](https://github.com/Layr-Labs/shrincs.golf/actions/runs/53008042986)
[Work and phase calculation](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8299548314).

The pinned verifier rejects the current oversized control before
Lean starts. A separately labeled diagnostic with the frozen
artifact, clean target outputs, two CPU affinities, 24 GiB and
no swap can measure the candidate's build, export and conditional
replay costs on the VM. The replay result depends on reaching that
phase with a buildable conditional target. Transfer of the
candidate's replay to the venue remains unmeasured. The complete
certificate still needs its own acceptance run.
[Pinned policy check](https://github.com/Layr-Labs/shrincs.golf/blob/19d1716df021e4cc2d7de82d2dd4c61ca6a3da9b/verifier/verify.py#L189-L226).

### Required RP-1 supplier restored

On the same source tree, restoring the finalPrice reference to
Fusion.completed34_by_rows is required for the proof. An in-memory
R4 rerun measured 14,235 modules and 53,375,232 B, an increase of 67
modules and 353,552 B. The matching guarded v13 control measured
39,862,790 packed B, 259,896 B above the preceding control. With the
same THIN transfer and reserve, the corrected size scenario is
40,963,064 B. The empty WITH_LENGTH overlay has its own scenario.

| Estimated venue wall s after the repair | Low | Median | High |
|---|---:|---:|---:|
| Corrected control build | 3,056 | 10,956 | 38,351 |
| Corrected control replay | 9,102 | 25,332 | 61,210 |
| Thin reader | 79 | 471 | 2,589 |
| Remaining input reserve | 254 | 2,279 | 16,692 |
| Both exports and challenge overhead | 350 | 1,100 | 2,600 |
| Total, rounded after summing | 12,841 | 40,140 | 121,442 |
| Headroom to 34,500 s | 21,659 | −5,640 | −86,942 |

The same donor model estimates 4 / 32 / 213 more host elaboration
CPU seconds and 4 / 37 / 246 more host replay proxy seconds. These
differences price the needed repair alone. The RP-1 route changes
still need matched timings before changing the forecast.
[Matched corrected control](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8299512287)
[Corrected phase calculation](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8299620781).

### Serial RS-11 reserve

The frozen v13 control places all 32 retained `buildBinsRows` calls
in `ShrincsGolfCandidate/P31.lean`. The emitted calls use
`eval% z1d` with arguments 0 through 31. The observed R4 donors and
imputations had priced this group at only 0.32 host elaboration
CPU seconds at the median. The second build slot can build other
packs during P31. The individual calls in P31 remain sequential.

The q=5 source matches the earlier 116bc0ac0b integrated probe
by blob. The generator body is identical and the newer helper
adds a separate good_of_9 theorem. The q=5 invocation reached
its measured 3,600 s limit on arm64 Linux with Lean 4.33.1 and
kernel checking enabled. The unit reported 3,465.59 CPU s,
including the short literal control and helper compilation.
Use an estimated 3,450 CPU s as a rounded proxy for the censored
work of this call. An independently observed q=9 build was
still in the evaluator. Completed times for the 32 calls in
the packed file remain open.
[Integrated q=5 probe](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8296298115)
[q=9 observation](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8299980201).

| Estimated venue planning s with serial reserve | Low | Central planning | High stress |
|---|---:|---:|---:|
| Calls priced at the censored proxy | 1 | 8 | 32 |
| Single-file RS-11 reserve | 1,070 | 13,800 | 93,840 |
| Total, rounded after summing | 13,910 | 53,940 | 215,282 |
| Headroom to 34,500 s | 20,590 | −19,440 | −180,782 |

The 8-call and 32-call rows are sensitivity assumptions. They apply
the existing build transfer factors of 0.31, 0.50 and 0.85 to
single-process CPU work. The planning table reserves the whole
incremental job in series with the preceding schedule, so it
leaves the actual overlap with other packs open. The high stress
row gives no upper bound on elapsed time. First time P31 with its
frozen dependencies and a clean target build.
[Packed trace and numeric correction](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8300112853).

The first kernel-on P31 diagnostic on the frozen six-module packed
closure reached P0 and failed in 16.28 measured wall seconds.
The pinned Mathlib has no `Mathlib.Data.Finset.Ox` module. A check
of external import names in the emitted control identified four
unresolved names across 13 lines. The P31 target remains untimed.
[First prerequisite failure](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8300145186).

The integrated generator also reached the 900 s invocation cap in
data-only probes at q=0 and q=19. The q=0 Linux run measured 906.80 s
wall and 873.55 CPU s with 959,904 KiB peak process RSS. The q=19
macOS run measured 900.05 s wall and 704.50 CPU s with 823,246,848 B
peak process RSS. Both used the exact c405ed2e row expressions,
Lean 4.33.1, one thread, and kernel checking. Neither run reached
the downstream proofs. The Linux q=19 timing record was lost
during a shared VM reboot. These samples strengthen the case for
measuring the completed package directly. They do not provide
completed invocation times for the serial reserve.
[q=0 timing](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8301045212)
[q=19 timing](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8302051271).

All 32 row-list outputs of the fdbe724f alternative match the historical
literal declarations at a466b0d9. Lean 4.33.1 checked every list equality
by reflexivity on the common c405ed2e prerequisites. The 32 data-only
runs measured 34.60 CPU seconds for the literals and 55.91 for the
alternative on arm64 macOS, excluding the shared generator build and
the equality checks. Peak process RSS was 841,908,224 and 848,052,224 B.
These results apply to the alternative generator. The frozen v13
artifact still uses the integrated generator priced above.
[All 32 equality checks](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8302163868).

The complete q=19 module checked with the historical literal data
and with the alternative generator using the same prerequisites
and nine kernel checks. The measured arm64 macOS process CPU was
189.97 and 196.45 s respectively. Peak process RSS was 7,736,852,480
and 7,739,342,848 B. The alternative's rows_good theorem reports
propext and Quot.sound.
[Matched full module](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8302349189).

The exact 39,602,894 B control was reproduced through the R6 stage
with a matching source digest. The unmodified leader verifier at
a252721c, affined to two arm64 Linux VM CPUs, measured 4.15 s wall
and 3.06 CPU s before rejecting it on the 32 MiB size limit. The
run created no Lean project. The conditional v13 candidate still
needs an eligible, buildable artifact for phase timing.
[Pinned verifier result](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8302443254).

The separate calibration on the accepted leader's exact submission
used the same unmodified verifier, two VM CPUs, its 24 GiB cgroup
limit and zero swap. GNU time measured 5:15:24 wall, or 18,924 s,
before the Linux kernel killed the comparator in a global OOM event
at 13:19:18 UTC. The verifier reported `rejected` after that exit.
Its log had already reported `Build completed successfully (3901
jobs)` for Solution. The Solution `.olean` mtime was 09:17:52 UTC,
compared with verifier start at 08:03:54 UTC. Those file and process
timestamps measure about 4,438 s for setup, challenge export and
the Solution build. The first observed `Building Solution` marker
was 08:28:49 UTC; output buffering may delay that marker. The
remaining roughly 14,486 s included Solution export and comparator
replay before the kill. The run recorded no separate export-complete
timestamp. Five-second cgroup samples recorded about 23,002 CPU s,
24 GiB peak memory, and zero swap by the end. The kernel journal
named `task=comparator` and `global_oom`.

This is a right-censored post-build duration. No acceptance verdict or
completed VM-to-venue transfer factor follows. The official venue
leader result was 34,056 s, whereas this VM run supplies only an
18,924 s lower bound under concurrent host load. The candidate
forecast above remains estimated without speed credit.
[Censored leader calibration](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8310583170).
