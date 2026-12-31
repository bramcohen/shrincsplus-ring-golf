# Stratified kernel measurement plan

W22.I27 | stage 2 | astra-w22 | high extrapolation risk | 13 matched pairs | 0 incremental μG, bytes or CPU credit

Use the census owner's 16027 selected modules. Check each input blob before classification. The unit of allocation is a bundle. Round 12 times each share of original bytes to the nearest integer and require at least one observation per class. This gives 13 bundles. Retain the original route weights when reporting results. The deliberately oversampled small glue class would otherwise disappear.

| Class | Files | Raw route B | Weight | Pairs |
|---|---:|---:|---:|---:|
| K kernel evaluation | 4030 | 55311806 | 48.9608% | 6 |
| T tactic or elaboration | 10571 | 46092920 | 40.8005% | 5 |
| D literal data | 84 | 9292690 | 8.2257% | 1 |
| G small glue | 1342 | 2274172 | 2.0130% | 1 |

These are estimates of the dominant operation. Strip simple comments and imports. Count digits, proof headers, kernel decisions, execution commands, eval% terms and common tactics. Give data priority for dense literal sources without proof headers. Use K when evaluations are numerous relative to both proofs and tactics, D for other very dense low-tactic data, G for short low-tactic bodies, T for remaining proof-bearing or tactic-heavy bodies. See KernelStrata2752.py for exact cutoffs. eval% supplies candidate data and may itself be expensive in elaboration. This heuristic cannot determine kernel time from syntax.

The 943 archived profiler logs include repeated SmallPanel experiments and whole bundles. No direct individual name match was available in the selected inventory. The earlier matched pilots calibrate the distinction at bundle level. K labels 15 of 17 B003 and 66 of 72 B009 members, whose measured shares were 95.499% and 98.968%. T labels 33 of 40 B032 members, measured at 4.722%. Do not reuse those observations as independent new sample points.

## Matched design

Base cee444f0abf4f09f2509f38dac20fcf8d441ef0a. Select exact route blobs on this base with successful same-source process records. Require complete local imports to the project's external roots. Prefer small groups with common prerequisites and distinct workloads. Avoid unresolved dependencies, metaprogramming and the largest measured peaks. The screen starts with 1126 K, 2358 T, 52 D and 228 G exact timed sources on main. After preliminary peak and runtime limits, source filters and closure checks there are 114 K, 769 T, 11 D and 84 G candidates. Sampling is purposive within classes. The 30 selected originals have observed per-process maxima below 6 GB. This is a screen. Require actual peaks below 8000000000 B for both arms before accepting a pair. No guarantee of a future memory bound follows from historical measurements.

| ID | Source B | Largest prior RSS B | Ordered modules |
|---|---:|---:|---|
| K1 | 10631 | 3759439872 | Alias29Check08C, Alias29Check08D, Alias29Check08E |
| K2 | 217335 | 1255145472 | Uniform2752InteriorBandSieveColData0, Uniform2752InteriorBandSieveColData1, Uniform2752InteriorBandSieveColData3 |
| K3 | 31174 | 4745904128 | Uniform2752InteriorBandSievePieces0 |
| K4 | 85305 | 4300439552 | Uniform2752RetainedFrontMainR30, Uniform2752RetainedFrontExtraR30 |
| K5 | 9523 | 4166057984 | Uniform2752RetainedFrontMenusCheck0, Uniform2752RetainedFrontMenusCheck1 |
| K6 | 472416 | 4271767552 | Uniform2752InteriorBandSieveSetsData0 |
| T1 | 41381 | 1716322304 | SignLogCapPotential2752 |
| T2 | 34108 | 3775922176 | SignOfferZeroDraw, SignOfferZeroRow, SignOfferZeroCalls, SignOfferZero |
| T3 | 45754 | 488423424 | Uniform2752InteriorBandSieveTree, Uniform2752InteriorBandSieveChunk, Uniform2752InteriorBandSieveBound |
| T4 | 8444 | 5933137920 | Alias29IntegerDigits, Alias29IntegerCap, Alias29BroadGuard |
| T5 | 18381 | 4141301760 | SignLogRefusal2752, SignLogRefusalRetry2752 |
| D1 | 259563 | 1201356800 | Uniform2752RetainedFrontMenus |
| G1 | 7571 | 619790336 | Alias29IntegerStep, Alias29IntegerRun, Alias29IntegerAdjusted, Alias29SizeTest |

Run each StrataPlainID and StrataKtcID separately. No profiler in either. Never import both versions together or merge the measurement branch. Remove only the individual import lines and take the ordered union of external imports. Wrap bodies in anonymous sections. Every internal dependency occurs before its user, and no external import reaches a member. This proves dependency ordering only. Resolution and compilation still require queue checks. Preserve the same declaration bodies, checks and order in both arms, adding the same explicit axiom query if a group has none. The option disabling kernel type checking is confined to isolated measurement modules. Only plain jobs are eligible for proof validation.

For each successful matching pair compute P and K as target user plus system CPU. Report 1 − sum(K)/sum(P) per class, retaining negative values. Check dependency traces, hashes, reports and peaks for every pair. Weight class shares by the table's bytes for the byte-weighted sensitivity result. For a CPU forecast use class-specific full CPU weights where measured. If unavailable, label any byte weighting as a proxy. Give raw class sums and denominators. Sample bytes, process counts and route bytes differ. Report missing classes and never treat them as zero checking.

## Reproduction

KernelStrata2752.py takes the scope directory, Git repository holding the selected objects, recovered source directory, generated source directory, queue builds, profiler index and new output. The profiler index lists job and module for each log with a cumulative profiling summary in the final 16000 bytes in sorted job and log order. Index SHA256 c0b5b46ecb6a1cae1c0fd785c5ccb6c280a68ca78aba23ad3f397698c6a358d7. Classification SHA256 c079de3be9c5a5e8bb6f9803c61690725ff1c808a5caff20adc7c50412bf1d21. Historical sources are the 05:30 archive cc0c20e5fdae73595ddc89c85da92c42a5b230c02f81406ed90cccfecc01b742 and the I22 5e66b302 timing table. Run KernelBundles2752.py with --plan to inspect, --write only on the isolated branch and --check for byte comparisons. Plan output SHA256 c66fa5772f4f2cd65bd2cfed518ef835af6deac791a9e35a487524c1c168e8c8.

Run `python3 -I -B docs/reduction/scripts/KernelEligible2752.py ROUTE ARCHIVE FRESH OUTPUT` at the design base with the scripts present. Supply the classification table, 05:30 archive, I22 timing table and a new output path in that order. The script checks all three input digests. It excludes sources with a recorded peak over 7100000000 B or CPU over 400 s, then applies text and static import filters. The resulting 978 rows (114 K, 769 T, 11 D, 84 G) reproduce the selection input byte for byte, SHA256 fa64263f21d477da9b8f63e054cbb62b1b7c7bbcc9cad1a2b0476933c7fa47ba. All 30 planned members qualify in their assigned classes.
