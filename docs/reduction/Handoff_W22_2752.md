# W22 handoff to W23

Queue inventory frozen 2026-12-31 06:04 UTC, followed by primary's withdrawal request. Main ba77e73e238c6e12f276bce4e08786de37de61dc. All branch names below take the prefix `bramcohen/`. Fetch the cited refs before replay. Keep development kernel checking and all axiom probes enabled. Use the queue for Lean, including import checks. Do not wait on builds. Send paper arguments for audit before transcription. This handoff adds no resource credit.

## First actions

1. Take **astra-w23-census 09e8e20a4c801c643479e3ba4314b4ef98561cca** as the packaging forecast. KTC is adopted once. Do not merge my parallel forecast 113718a8f. W22.I20 evidence is 47d4472a5 on astra-w22-kernel-cost. W23 and I agree on 70130507 B, 107543 build CPU s, 46090 export and 46090 replay, 199723 total CPU and 155895 wall seconds. The central gaps are 36576075 B and 119895 wall seconds. Use W23's variable 45/30/15% kernel share for the three scenarios. Replace with the profiler results. Apply the setting only in the packager after imports in every output file, never to development sources. No packager change is delivered here. Confirm full comparator replay. Independent late failure remains possible.
2. Keep W2's reader repairs at the next integration pin. Main already cites 9837027a0 in 5.8.2.1–3. **astra-w22-reader-evidence2 c7fbbc5e6** adds the later evidence to 5.8.2, 5.8.2.1, 5.8.3.7, 5.8.5 and 5.8.6. Incorporate those references if missing, retaining the FS tags. Do not take the older evidence patch 6bc602dcf. W2's source is **w2-a5-integrate 3ad7f2a43c69674b7e5419c7a5b88b8a6d04c57c** atop 9837027a074918ef01eaf88186fce13782e4461f. Earlier Start, Absorb and Lower fixes add 202 B. Removal of unused variables at ReaderPassingMachine and dependent binder fixes at ReaderVerifierRelease add another 218 B net. Count each once. W2 reports follow3 failed, 18 direct errors. The repairs are candidates until the next integrated check.
3. Primary owns the four priority import jobs below. Compare when notified. No import pilot resulted in a measured saving at handoff. Do not send duplicate jobs.
4. No legacy W22 jobs kept. Recheck the eventual shared pin. The principal unfinished Lean work in section 5 is the common population and the receipt comparison, followed by release. Paper coverage is not an integrated proof.

## Import experiments

Job prefix `P-20261231T052829-primary-`. All four were incoming at the snapshot. Complete each branch below by prefixing `bramcohen/astra-w22-`.

| Job suffix | Branch suffix | Commit |
|---|---|---|
| i14ctl | i14-control | 76bdfb28ccaf311e8152ef0aa2ba9258ec07018f |
| i14trt | i14-treatment | 5c40f162c0d18bb20f99984863e74cf39dc0bc14 |
| i15ctl | i15-control | 39a4764db080d88c9719f63dbd5cc9c81593da43 |
| i15trt | i15-treatment | 91b41509b154e30859b59be3581e7c0e1badea9c |

I14 probes Alias29PortProb, Expand, Uniform2752CoupledExchange, Uniform2752PlayerPathCount, Uniform2752SpillTail, Uniform2752MarkedTail and Uniform2752ReaderExchange. I15 adds ReaderPMCopies2752 and ReaderPMTuple2752 before the last two. These two absent on 694d149ea were restored identically from f39df76ba. Clients import only SpillTail or CoupledExchange respectively. Each arm differs from its reference by an identical trailing marker within each pair. The 32 traces were distinct and absent at dispatch. The only within-pair differences are replacing the full Mathlib header with Mathlib.Tactic and Mathlib.Data.Nat.Bitwise. Do not run clean variants 733562c30, 60ab3d7a1 or interim a23aaa0fb. Their control cache behavior differs.

Use the committed copy of pairmeasurement.py. Set B to the private queue builds directory and S to docs/reduction/scripts. The report needs the checked-out Git objects. With both logs available run

```
P="$B/P-20261231T052829-primary-"
python3 -I -B "$S/NoncePairMeasurement2752.py" "${P}i14ctl" "${P}i14trt" 76bdfb28c 5c40f162c
python3 -I -B "$S/NoncePairMeasurement2752.py" "${P}i15ctl" "${P}i15trt" 39a4764db 91b41509b
```

Check the job result and all error logs even if all modules have objects. Preserve #print axioms lines, report missing coverage, and distinguish per-process RSS from total memory. The script flags incomplete pairs with exit 2. Its timing arithmetic and cache exclusion were tested on synthetic inputs. NonceMathPilot2752 at cf03cf80d on astra-w22-import-pilot preregistered treatment minus control of −0.31 user and −0.22 system seconds and −2913959936 B RSS per process. Total −3.71 CPU s at +195 B or −4.77 at +273 B. Overlapping comparisons, neither additive nor suitable for direct extrapolation to a merged build.

For a broader trial first target Expand and Alias29PortProb together. W22.I12 on Frontier.189 has 164 affected launches against 10 for the best singleton. Use **NonceMathClients2752 e82999175** for eight downstream repairs with five extra imports, +362 B total. The 6181 exact clients out of 6182 omit Assembly2752Limits. Explicit references miss syntax and instances. Every Frontier plan already reaches Mathlib.Tactic via Alt131 (I13). Do not spend effort removing it just at the pilot sites. The I5 9.91-second no-Mathlib contrast had only seven late controls and is not the cost of narrowing an umbrella. No credit from I6–I8 in either schedule.

## Legacy Lean and paper trail

Use astra-w22-nonce **90e738c0195777e986eaf1cb963e93fb1a1bce1a** for the historical notes and scripts. Its src tree is unchanged after 16bdc0301. Do not merge this whole branch. Other source tips are astra-w22-interior f403bea40660a78a4d21b4f717e3270cf14d0258, astra-w22-a5reach f07aeb3b33ea2e3fecdb67890148234fc7256a37 and astra-w22-s11 16470c1ec7eccd6b5316efc73e08b9196cf62907. Preserve history, including ee54b8322 per primary. Uniform2752NonceRow at 113fa4d2c was withdrawn and restored at 4da62e8f1. Use the CellRow development instead.

At primary's request I withdrew every remaining legacy job. No active consumer needs these historical versions. The four primary-owned jobs are untouched. The pre-withdrawal private queue snapshot queue22.tsv has 234 jobs, 248 probe rows, no running W22 job. Columns give job ID, full commit, module, source blob and identical direct source tips. 140 rows match nonce alone, seven nonce and s11, two s11 alone, 61 a5reach and 38 interior. Equal direct source does not validate the dependencies. Rebuild the index from the queue root Q, parent of B, with `python3 -I -B "$S/NonceHandoffQueue2752.py" "$Q" NEW`. It follows all three metadata directories through the last old submission, subtracting markers earlier than the snapshot. Regeneration depends on preserved marker timestamps. SHA256 ec91dfb2a9ec2fc85e4fe6e4f9ef9e83676c195d3af58052f61e6ee8513f435e. Do not infer success from a done filename or an object alone. Use the original queue IDs to trace versions only.

Before that snapshot I withdrew six obsolete jobs, nsource, nrung, nownerwalk, nownerfront, nreceipts and nretain12. Superseding changes are 479fbbf68, 1ae07335b, ab6206f1e and c981202d8. At the next integrated check include the unchanged companions SignLogA5FirstAppend2752, SignLogA5ChildPair2752, SignLogA5MatchPair2752, SignLogA5MenuProbe2752, SignLogRingReadStart2752 and Uniform2752NonceSignedPopulation. Avoid one-off resubmissions of obsolete snapshots.

On ba77e73e2 the 643 W22 child rows in §5 have 421 stage 4, 218 stage 5, four stage 6. Use the current StepCensus evidence over older local row numbers. For §5.1 keep one installed finite population, preserving decoded ticket identity through transport (NonceCensus2752, NonceJointAudit2752 and NonceProjectionAudit2752). For §5.2–5.6, follow NonceCount2752 and NonceRun2752, especially the grid population extensions b15134d40 and 12c774beb. Keep marked-fibre and launch hypotheses at their actual scope. For §5.7 compare receipts through the same catalog and ticket. For §5.8 check W2's integrated pin before rewriting verifier interfaces. For §5.9 count the pre-exchange population, not an arbitrary post-exchange marginal. The local accounts in §5.10–12 do not settle global measurements. Never count coverage stages as success on the final submitted closure.

## Timing, resource and import evidence

The following private aliases are supplied via relay. No local paths belong in a public commit. W is W22 scratch, J is W20 scratch, Q is the queue root, B is Q/builds, U is the upstream library path list, F is W23's frozen scope directory, and M is the lead minifier directory. The private handoff22.zip in W freezes the 22 essential data and script files, including queue22.tsv, both Whole scripts, the signer manifest and timing reports. Its SHA256 is 2e2f898e4b582cb440b9e1460ed714405c19f998cd98d718a3637a92c0eacc22. It omits source copies and the queue archive. Regenerate ub from Git. Treat this as a private snapshot, never as a submission or Git artifact. Scripts live in docs/reduction/scripts on the indicated refs and run under `python3 -I -B` from the repository root. Preserve historical extracts. Current queue directories grow and a changed digest means a new observation, not a replay.

### Inventory and archive

Use **astra-w22-archive c8f0ec3a865691abc3e7e9c20cda08299c953faf** for all archive and calibration scripts. The report at 04cc3692e recovered 305 new exact records in addition to the earlier 710 out of 8938. Of 10380 residuals, 2457 measured and **7923 unknown** at 05:30 UTC. Keep 110 other-version logs and four missing targets separate. The fitted model had 679.55 s on the 305 versus 362.49 observed. Replacing those rows gives 21532.05 s for this historical residual sample (feb82585f). Do not add to FullScope, which already uses its own subset and overlaps. Next refresh with a new dated cutoff only if requested, keeping user, system and RSS from the same successful log.

To recreate the frozen inputs use the committed NonceHandoffTable2752.py from this handoff, the WholeTime2752.py and WholeBundles2752.py files from e05ab6760 staged together as W/wt, and J/jobs and J/add.tsv from WholeFresh2752 at 0e1231541. WholeBundles pins the input digests. W/w22-manifest.tsv is a preserved copy of the SignerBoundary manifest. Use a fresh output directory X. From the archive ref use the following commands with H pointing to the handoff script directory.

```
python3 -I -B "$H/NonceHandoffTable2752.py" "$J/jobs" "$W/w22-manifest.tsv" "$B" --shard "$W/wt" "$J/add.tsv" "$X"
python3 -I -B "$S/NonceArchiveHashes2752.py" "$X/uexact" > "$X/usrcsha"
python3 -I -B "$S/NonceArchiveLogs2752.py" "$B" "$X/alltimings"
python3 -I -B "$S/NonceArchive2752.py" "$X/uexact" "$X/usrcsha" "$X/alltimings" "$W/imports22.tsv" "$X/recover22.tsv" "$X/add22.tsv"
python3 -I -B "$S/NonceArchiveFit2752.py" "$X/uexact" "$X/ub" "$X/utree" "$X/add22.tsv"
```

The archives before regeneration live directly in W. The source directory ub is keyed by Git blob and verified by Untimed2752.py. Its input tree is git ls-tree -r 7804c3cce7 src/. See NonceArchive2752 for LOGS, REPORT and ADD SHA256, and append add22.tsv only to the earlier 710. No new queue submissions for data mining.

### Signer calibration

See 1af205e34, 4d4bd2ef8 and c8f0ec3a8 in order. NonceSignerRates2752.py B REPORT SAMPLE recreates signer30.tsv. Copy the exact named .lean sources from B/job into a clean folder. Run M/minify.py with those inputs, a fresh output folder and --stats STATS. Run NonceSignerSize2752.py SAMPLE STATS OUTPUT NEW to regenerate signer30mini. NonceSignerCross2752.py M/permodule.tsv NEW checks the shared cut. These three notes pin the sample, minifier, stats, result and shared table hashes. The 24 signer files cost 116327 B after direct minification over 192 declarations. With W23's declaration convention use 605.87 B and 0.37510 s per declaration including the launch allowance. FullScope uses theorem denominators instead. Never mix the two denominators. Shared permodule contains no SignLog entries, so do not extrapolate removal of unused reference proofs to newly required declarations.

### Historical comparisons

The following live on astra-w22-nonce. Reproduce in order using the named notes and matching scripts. They give argument order and hashes. Do not overwrite frozen outputs.

* NonceTimeRank2752 da60e4f09 and NonceTimeSpan2752 86febb2f9 use J/jobs/rest8847.tsv, W/w22-manifest.tsv, B, W/ProductTimes.tsv and J/Fresh.364.tsv. For extraction see NonceTimeGate2752 and NonceProductAudit2752 using the historical capsplit3 report. ProductTimes contains a censored ScalarCellsE failure despite its flag. W20 WholeStatus2752 supersedes the old successful count, 588 successes. Treat C and E as repair targets. Do not book the 375/380 split schedules as feasible. Critical path, peak, idle and async-disabled large files require integrated measurement.
* NonceTimeRepeat2752 840261128 creates the string report, stored as W/repeated with LF. NonceTimeImports2752 736d2e291 documents the Counters, Imports and Fit scripts for W/metrics and W/imports22.tsv. Same-reach pruning removes edges without reducing transitive bytes. Do not claim the unbundled savings after merging.
* NonceTimeExternal2752 0a92e9c62 gives the Entries, Library and External commands. Use U for the first Library argument. W/needed2 and W/xlib are also used by the client coverage scripts. W/ext22.tsv measures file lengths, not mapped or resident reductions. Use J/Trim.670.tsv for its Trim comparison. NonceTimeRelief2752 5033f80ec covers only six isolated bundles. W20 WholeExternal2752 932f40e92 includes the others. Use at least 749012992 B peak relief per affected process even with the full sensitivity in that model, and 826611712 without CPU credit. Neither suffices to prove feasibility.
* NonceMathQueue2752 f6a031b9f gives W/mcost2. NonceMathDirect2752 d7fa60e36 gives W/direct22, the 128-row reference report. NonceMathFrontier2752 532ff007a and NonceMathTactic2752 90e738c01 use J/Frontier.*.tsv from W20 WholeEntries2752 86988742a. NonceMathClients2752 e82999175 gives the superseding header plan. Preserve ordinary imports, 1000 entries counting directories, 8388608 B per file and 33554432 B total. A schedule satisfying the entry limit alone does not meet the other gates.
* For the accepted forecast use W23 FullScope2752.py F and CensusGates2752.py on W23's projection sizes.tsv. The scripts pin inputs. Keep original checked process measurements for reference rates, remove the packaged kernel share once, and preserve the two serial costs. Do not take a second kernel credit from a proposal already expressed as one check.

### SHA256 quick reference

| Input | SHA256 |
|---|---|
| w22-manifest.tsv | a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce |
| uexact | b8a37f157f9df907c5660211821758c893f2d479fc01839a8998115afd3594da |
| usrcsha | d86549aa9a1027e1f0f057405543f83c1f49348447ce1d1e8360f01a639e4909 |
| utree | 4b66ea62a2565e38e41b7a5b0f2e6ffdad9c2cafeb0c9af0860397756359fb32 |
| ProductTimes.tsv | cad502af43e3f09f97cff8c3076365ffa4ee0718f67e2fbc71c75d20bf0c8ec8 |
| metrics | c2ff493ad80f4f973b932bfd817091e1e2ef90727d9f04a729b6bacf6309ed9b |
| imports22.tsv | 2eae5e1e7d0109952dc58d2c02c4b8261f21b049b215a877b225f06f6e6ffab0 |
| needed2 | db383c2c8cd008a446f7734e3a8c39bc342649a0fb21c891b5350a1e86a88fdf |
| xlib | 64252688683fd75fbaa9a8380e2c40879b3847edd9ae8c5e9d574bfb3e5b023b |
| Fresh.364.tsv | 35d9502a11668071f759db0a8b1551c834183ddb9a8516be8fc5cd70d90cf97f |
| Trim.670.tsv | fa0e90b5b2e47476065f425beed01024383e1675ded5b45c642fb497abcb68ce |
| add.tsv | 2a1e4347006a3d23580e366352ce12c0d29814298e0de9de3e78b4776f581c65 |

For historical math and price inputs keep the named commit snapshots. Additional source estimates in NonceCensus2752 and NonceResources2752 are alternatives with overlap. The integrated census owns the current charges. I recommend the shared reader pin, measured import comparison and profiler calibration ahead of further independent proxy fitting.

## Update at 07:14 UTC

The following work was assigned after the first handoff. Continue to use primary's priority submissions and report measured outcomes. No new legacy W22 jobs.

* W22.I21 and I22. Use NonceFreshTiming2752.md at ffbe816a0 and the five scripts NonceFreshTiming, NonceFreshIncrement, NonceFreshScope, NonceFreshControls and NonceFreshKernel (each with suffix 2752.py). Keep NoncePairMeasurement2752.py alongside them. The full profiler controls all passed. CPU was 112.20, 73.91 and 579.48 s for B003, B032 and B009. All 147 axiom reports agreed with the original controls in order. The profiler timers overlap. The isolated experiment astra-w22-ktc-measure-only 4b076c6c5501c4bf0e8d46a11bdd672ed4c30480 is never to be merged. Primary queued ktcB003 at 065947 and ktcB009 and ktcB032 at 065948. Confirm source SHA, status, CPU and matching axiom reports against 476ba3f8db, keeping unchecked runs out of validation. orig003, untimed40b and the I14/I15 checks remain separate.
* W22.I23. astra-w22-port-alias e5218de4e6e82e71d16cc62501eff15100042dc3 applies all 131 rows from alias.tsv SHA256 602252f8742fcb70d8eb7c0f9b2d059da57e3d07c17646b9527e45aae8e07091. Primary queued portalias1. All 75 files passed the static scan. Do not add the same branch a second time to int1.
* W22.I24. astra-w22-port-int1 bfbbe5383907729d046516b0179ff304c574e4c8 combines profile 2af9b43d8, width e6368586a and q6 a5e60680a with the DigitCore mask import, alias at f5e56f729 and all six review RECOVER blobs at the tip. Primary queued portint1 on 12 probes, omitting Uniform2754RetainedLedger until the high port arrives. Use Uniform2754PairedLowWidthRun7DoneClosed2752 for the run probe. All 337 Lean files passed the static scan. Integrate opus-h1's high port as a separate commit on this branch when available. Recheck RetainedLedger. The extra recovered chain roots have further HighSource and Outside dependencies.
* W22.I25. Use astra-w22-norvtactic-w17 c9a4bd4c9f04c34d41069d42cc54dbc0d9218b7b, based on W17 6a69d62ea. Its tree matches a clean merge of the earlier 17a7637b3 with W17. Argument note NoRvTactic2752.md precedes the change. Static scan clean on 238 clients. Primary has the probe list. Check for heartbeat or memory failures from literal expansion and verify all axiom reports. The independent S scope audit stays on astra-w22-norvtactic 8f47ebac2. It confirms all 540 selected S goals. Use the +152176 raw byte estimate including axiom queries for the selected cross-cohort inventory. Apply NoRvTactic2752.py to SignLogSeekRootRows2752 and SignLogStoreSite2752 when they enter the assembly. Both were absent on main. W20 has the signer scope.

## Superseding assignments at 07:27 UTC

* Primary selected the exact W17 056a1d28a7 base. Queue **astra-w22-norvtactic-056 b590551dbc6342325983c18a906742f54fb5e09e** with argument 6f9f691b4. This supersedes c9a4bd4c9 for queue purposes. Do not stack the two versions. The tree matches the clean merge of 17a7637b3 and 056a1d28a7. The 238 remaining clients scan clean. Probe list sent to primary at 07:17 and 07:27 UTC.

```
Alias29Blocks VerifierPositionCode Alias29ColumnKG Alias29PreBlocks Alias29PreTools Alias29SrBatch Alias29SrBatchUBlk Alias29SrSort Alias29TreePoly SignPackSplit
```

* W19 owns high and small integration into int3. W19 int2 f480d41e2 already descends from W22 int1 bfbbe5383 and adds Outside. No further high merge on int1.
* NonceFreshTiming2752.md at 5b849dbc4 records both import pairs. I14 and I15 passed in all four jobs and matched 12 and 21 axiom lines respectively. I14 saved 25.61 CPU s for +195 B. I15 saved 34.14 CPU s for +273 B. They overlap on seven modules. The two additional modules account for 6.83 s in I15. Compare only at this granularity. The isolated KTC measurements and orig003 still require the paired analyses.

## Update at 07:37 UTC

Primary withdrew norvt1 and selected **norvt2 c9a4bd4c9** on the later 6a69d62ea W17 tip, with 33 probes. This supersedes the 07:27 queue selection. Keep both branches separate. Minifier pair details are in NonceFreshTiming2752.md under W22.I26, including the matching control at 959def9a34. Run NonceMinTest2752.py with the source repository named in mintest1 metadata, builds directory, new report path and control job ID. Control source must match the original plus the same marker. The minifier source commit is in the queue source repository.

W2 reports a5follow4 passed LowerLeafBankCells, ReaderPassingAbsorb, ReaderVerifierRelease and A5InnerHeaders. W2 next pin 39109651fe1bf4e8780dae12b1ee6e981287b78a atop bac0d552a on w2-a5-integrate includes unbuilt repairs. W22 5.8.2.1 +6 B and 5.8.2.2 +641 B, W2 bank +20 B, all stage 5, no memory credit. ReaderPassingPairs had a memory failure at 18030772224 B.

## Update at 10:01 UTC

* I26 minifier regeneration deferred by primary. The scan rejection of mintest1 leaves no matched result. The earlier pilots and orig003 results are in NonceFreshTiming2752.md.
* I27 stage 2 high, astra-w22, zero incremental μG, bytes and CPU credit. Design and eligibility at astra-w22-strata 0819e7314. Primary queued 26 individual targets at **5a6c407d7 on astra-w22-strata-measure-only**. Never merge that branch. Run NonceKernelPairs2752.py with the queue builds directory from this handoff checkout. Send accepted class totals and missing cases to primary and W23. Use the byte proxy only for sensitivity.
* I28 stage 2 high, astra-w22, zero incremental μG, +4568 raw Lean B, no CPU credit. Paper 7f69ac0d4, candidate 4c7caa031 on astra-w22-gather-cache. Primary owns gathercache1 (Quad10) and gathercache2 (other five and Index0 through Index5). The redundant W22 gathercache10 was withdrawn. W19 will integrate the tip if validated. Check all 42 packet reports and six block reports. Each block query covers its seven shelf dependencies transitively. Compare Quad00 with its successful original. Treat 10, 20 and 30 as censored at the wall limit. No original process timing for 40 or 50 was observed in portalias1.

Run GatherAudit2752.py with the builds directory for I28. It also applies the I27 conservative 8 GB screen to fresh targets. On the original revision Quad00 took 1509.98 CPU s and 1590.87 wall s at 1494941696 B. Each of packet000_ok through packet006_ok reported only propext. The timed out controls consumed 3461.40, 3479.13 and 3522.16 CPU s respectively before termination.

## Update at 11:05 UTC

* I28. GatherAudit2752.py checks both baseline manifests and the recorded timeout logs. In portint2 at f480d41e2 the six original Quad modules, Gather, GatherCell and ShrinkGather2752 match the portalias1 source digests and dependency traces. Quad10, 20 and 30 again exited 124 after 3523.14, 3520.14 and 3523.44 CPU s respectively without any report or object. The three elapsed times were 3600.07, 3600.10 and 3600.08 s. Peaks were 924827648, 922779648 and 925073408 B. These are repeated censored controls. They do not measure a completed runtime or identify which phase consumed the time.
* If I28 validates and W19 uses Int3 at b45a02cdd, the full paper plus patch gives tree 4ecad4468d161659075c27b3b254c6284ab317c9. Applying only the Lean and lakefile.toml changes gives 4c364de432336a1451b48a134291ee5c0fdecde1. A bare tip cherry-pick also edits the paper, which would be missing without 7f69ac0d4. Recheck any later integration base.
* W17.IST. Primary queued W17 a2f2e5a3b. W22 interior 8115f5499 has identical names and sources on the five scanner corrections (+10 raw B). The branches merge cleanly. Do not stack the independent rename commits.
* I29. The read-only shell comparison was delivered privately to primary and W23. No source from the accepted submission belongs in this handoff. See I21 and I27 in NonceFreshTiming2752.md for completed control observations.

## Update at 11:39 UTC

* I28. Original Quad31 through Quad35 also hit rc 124 in portalias1. Quad36 took 1998.31 CPU s, packet360_ok [propext]. Paper 8f722fd76 and Lean-only tip 660cf97be extend 4c7caa031 on astra-w22-gather-positive (+36 B, cumulative +4604 raw Lean B, zero μG or CPU credit). W22 gatherpositive3 checks six more modules and Index3. Primary and W19 need this result to choose the Int3b integration. Without the extension the earlier gathercache2 includes Index3 over the original timeout sources. Record failures separately. GatherAudit2752.py checks 19 requested processes over 18 names including both revisions of the Index3 context. The later integration still needs queue validation. Full merge of 660cf97be into f2786807 gave 7de875cd331f5ca7e3fc40203fcd47dc840fb733.
* W22 interior 79dac89eb has the same ParamSites source as W23 9c18f16a7 and W21 f720aabba4. Argument c8ec7c025. Use 9c18f16a7 for a standalone cherry-pick. The isolated congruent, short_arith, next_site, child_unique, other_child and arrival_arith all reported [propext]. The full file is covered by frozenquote2 and FrontQuote. Both superseded standalone probes were withdrawn.
* I30. The queue audit and proof proposals were delivered privately to primary and W23. No savings booked.

## Update at 11:55 UTC

* I25. norvt2 failed on inherited Alias29TreeStep and the shadowed Result in KeygenRootPackets. Run `NoRvAxioms2752.py BUILDS P-20261231T073426-primary-norvt2` with the pinned Git objects present. Output SHA256 d1f2f25b64dbbe080c36ff24434ea2fec462c16acccf2e71dc71d937f38856e9. All 191 generated equality reports from 37 successful caller modules list [propext, Quot.sound]. Repeated identical queries count once per declaration. Three failed in one module, 192 had no run in 25 callers and 783 were outside the job in 170 callers.
* Paper e46a02f6a and correction cee388891 (+147 raw B) qualify three annotations. W17 f9057fbc3 repairs 15 tactic scopes and adds eight queries (+214 B). Combined 24c894f2a on astra-w22-norvtactic-w17 matches the clean merge tree e61aa8806e9206087038f6056ac2a8de429ef81e. W22 norvcombined replaces keygenresult. Primary and W17 need the result before expanding the probe set. Six requested modules include both previous failures. No additional CPU credit.
* §5.8.2.1–3. Evidence update 98d0efa29 based on the W23 census includes W2 Pairs +434 and Load +23 B and the successful Start query check. No memory gate changes.

## Update at 12:07 UTC

I28 stage 2 high, astra-w22, +4604 raw Lean B over e5218de4e for the twelve-module repair including helper, no μG or route CPU credit. Priority gathercache1 passed on 4c7caa031. Quad10 used 89.47 user, 3.66 system, 93.13 total CPU and 129.14 real seconds at 2367455232 B peak. Alias29.PairLite.packet100_ok through packet106_ok each depend only on propext. The original two Quad10 controls both timed out so there is no exact completed CPU difference. The new peak exceeded both censored peaks.

For Int3c c1134dff02 the full 660cf97be merge gives 716bb22a9ed523cbe3ccd02a848eb082faaed875. Applying the e5218de4e to 660cf97be diff limited to src and lakefile.toml gives 9f18088c64023a41d68ab2e5df1172c59a2a4774. Only the paper differs. W19 owns integration. The priority gatherpos1 job reuses Quad10 and requests Quad31. GatherAudit2752.py matches cache records to already checked sources **and** traces and counts a repeated result once.

## Int3e process evidence at 12:22 UTC

W22.I28 stage 2 high, astra-w22. At c36213ee2 the first ten repaired modules have compiled objects and matching sources. GatherAudit2752.py output SHA256 82b95fb4c9d920e9b126399c970da8fdceb0e8cc9a67e11e8f47778f9215bb64 at this snapshot. All 49 packet reports depend only on propext. The two cached modules have exact source and trace matches to the standalone jobs. The overall integration job and remaining modules are separate checks.

| Quad | Original result | Repaired real s | Repaired CPU s | Repaired RSS B | Process |
|---|---|---:|---:|---:|---|
| 00 | 1509.98 CPU s | 16.43 | 9.37 | 1565278208 | Int3e |
| 10 | timeout | 129.14 | 93.13 | 2367455232 | gathercache1 |
| 20 | timeout | 213.21 | 135.65 | 3124494336 | Int3e |
| 30 | timeout | 218.04 | 135.13 | 3102457856 | Int3e |
| 31 | timeout | 149.19 | 112.96 | 3073097728 | gatherpos1 |
| 32 | timeout | 246.35 | 148.63 | 4325392384 | Int3e |
| 33 | timeout | 169.36 | 101.31 | 3586883584 | Int3e |
| 34 | timeout | 109.23 | 64.72 | 3488972800 | Int3e |
| 35 | timeout | 50.46 | 29.79 | 2129805312 | Int3e |
| 36 | 1998.31 CPU s | 28.15 | 15.29 | 1924759552 | Int3e |

The two completed pairs cost 3508.29 CPU s before and 24.66 s after, a measured difference of 3483.63 s. Do not assign the other eight a completed baseline or add this difference to a forecast that already uses the repaired timings. The prior +4604 raw B includes 40 and 50. No μG change. W22 withdrew gatherpositive3 after checking that both priority jobs reached those same seven modules. The optional b93b44514 extension (+72 raw B beyond Int3e, argument a4dabcc58) covers positive columns 41–46 and 51–56. Its targeted W22 job gatherlast measures the modified 41 and 51 for W19 and primary. Int3e still uses the original positive columns in those two rows.

## Gather evidence through 12:55 UTC

W22.I28 stage 2 high, astra-w22. The 24 changed Quads at int3i 07cc29e1e5 use the same repairs as b93b44514. Undoing the two substitutions in each file recovers the original e5218de4e source. The script now checks all 24 against the i and j manifests and counts repeated fresh processes only once. The latest output digest is c5393f051c6525329c42e5e9fe3e7e387b2e5e6bbdb871fe137126f04f52f7a0. A later run may include more results.

| Quad | Original result | Repaired real s | Repaired CPU s | Repaired RSS B | Process |
|---|---|---:|---:|---:|---|
| 40 | timeout | 356.18 | 237.03 | 4711383040 | Int3e |
| 41 | timeout | 374.85 | 206.75 | 4795957248 | Int3i |
| 43 | no comparison | 518.29 | 287.52 | 6037422080 | Int3i |

Including the earlier ten, 13 distinct repaired modules have checked objects and 66 packet reports using only propext. Total CPU cost is 1577.28 s. The ten with old timeouts cost 1265.10 s after repair. Keep those observations separate from the two completed pairs above. Quad42 still has only the old timeout in this snapshot. Total change remains +4676 raw B, zero μG. No new Lean or resource credit.

For reader evidence, astra-w22-reader-a5follow8 f264ea81c updates rows 5.8.2.2 and 5.8.2.3. Owner passed follow11 and Pairs reported through groups_calls, then exhausted memory before printing pair_calls. W2 owns the follow12 change.

## Gather module checks complete at 13:14 UTC

W22.I28 stage 2 high, astra-w22, int3i 07cc29e1e5. Run GatherAudit2752.py with the queue builds directory followed by --receipts. The report digest is f74a3660dbb9801fa155bf3abd834f01c6e4f9cfcce44aa72d3d9e315c21f40a. Every module has an object in Int3i. For each one the script requires an original fresh process with matching source bytes, SHA256 and trace. It checks the exact names and axioms and counts each report once.

| Group | Objects | Reports | Axioms | CPU s | Peak RSS B |
|---|---:|---:|---|---:|---:|
| Edited Quads | 24 | 105 | propext | 3694.16 | 6988496896 |
| Unchanged Quads | 18 | 63 | propext | 407.74 | 1140375552 |
| Index callers | 6 | 6 | propext, Quot.sound | 7.40 | 920240128 |

The 48 processes cost 4109.30 CPU s in total. This excludes the shared helper and other imports. It supersedes the partial counts above. Repeated Int3j processes do not contribute. The 42 Quad files plus GatherCache2752 occupy 46130 raw B compared with 41454 B at e5218de4e, a delta of +4676 B with zero μG change. These checks do not establish success of downstream jobs.

## ReaderPassing objects at follow15

Rows 5.8.2.1–5, stage 5, W22. Census evidence through 01ca29a1e on
astra-w22-reader-a5follow8. The variable layer and shared request matcher
in W2's 234c1c7cd implement the proof boundary described in
astra-w22-last-requests 1c958f815. Both dispatch lemmas and all four
public Queries reports use propext, Classical.choice and Quot.sound.
Queries took 8.07 CPU s at 6462029824 B peak. The previous kernel failed
at 16779411456 B peak. Machine took 8.92 CPU s at 7060914176 B peak and
machine_of_replay has the same three axioms.

Run PassingReceipts2752.py with the queue builds directory. For all 19
ReaderPassing modules the script checks a final object and an original
fresh process with matching source bytes, SHA256 and trace. Its output
digest is 24cc0b7dd5c5f84580184484ed44a0d2212aa7082a8771f320085202e85941df.
Of 73 named reports, 71 use the three axioms above, one uses propext and
Quot.sound and one uses none. Total source is 92633 B, measured CPU is
154.57 s and maximum RSS is 7060914176 B. These totals describe just this
file family, exclude imports and confer no additional μG or budget credit.
They do not determine the result of other roots in follow15.
