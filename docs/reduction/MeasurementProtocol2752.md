# Measurement protocol for the integrated submission

Each measurement in the [census](StepCensus2752.md) remains pending
until a real run at the submitted revision supplies the evidence
below. Historical counts, computations and estimates named on
these rows are baselines to recheck. Keep them attached to the
new observations. Cost estimates describe the same run from
several viewpoints. They are neither disjoint nor additive.

## Estimates and budgets

Each descendant inherits the envelope of its named family.
The [resource ledger](ResourceLedger2752.md) gives the source
inventories, sample timings, alternative scenarios and the
suballocations used when splitting a family. A shared target
is charged once however many checks use the same log.

| Census scope | Budget group | Budget B | Budget serial s | Scenario B | Scenario s | Peak scenario |
|---|---|---:|---:|---:|---:|---|
| 2.7–9 | G3.1 | 524288 | 490 | 470541 | 2975.53 | 10 GiB worker assumption |
| 3.6 | G2 | 4718592 | 6900 | 14928558 | 13760 partial | 6.15 GiB component, 18.16 GiB stress |
| 6.8 | G4–6 | 4718592 | 6200 | 40529261 | 75687 | 7.2 GiB component |
| 7.10 | G7 | 2097152 | 1400 | 15018450 incremental | 24644.02 sample | 7747715072 B sample |
| 10–12 | G0 | 28520448 | 30600 | 52504112 bundled | 62838.5 wall before replay | 31.6 GB simultaneous stress |

For every family allow 10 GiB per worker in two slots, plus
4 GiB shared for the whole run. Distinguish decimal GB from
binary GiB. A component estimate cannot bound process RSS.
The whole-run time scenario differs from the serial costs.
The actual global limits are those in the [gate plan](../Uniform2754GatePlan.md).
The source cap is inclusive. Reserve time for replay within ten hours.
No margin from a partial check licenses exceeding any gate.

## Evidence to retain

1. Freeze the commit, byte image, target statement, toolchain,
   host limits and clean working manifest. Preserve a digest per
   deployed file, the generated source recipe, the root list,
   and the resolved import graph in dependency order. For each
   replacement compare the exported signatures and axiom reports
   in the queued builds. Compare the full indexed data after
   reconstruction, covering every index including empty cases.
   Missing declarations, shadowed originals, mismatched digests
   or changed types invalidate the affected comparison.
2. For source checks use the deployed tree, count all submitted
   entries including directories and record raw file lengths.
   Verify at most 1000 entries, each file at most 8388608 bytes,
   claim.json at most 512 bytes, and the total at most 33554432 bytes.
   See [packaging](PackageLimits2752.md) for ordinary import requirements. Compare
   that total to the sum by path, including generated and private
   dependencies and packaging files. Record differences from
   the baseline by path. Attribute a shared file once in the
   global union. For marginal cost report the difference of
   unions with and without the family. Keep bundled overhead
   separate when a path contains several families.
3. For time checks record monotonic start and end, phase, module,
   dependencies, status and cache use. Use the prescribed clean
   two-CPU environment through successful build, export and
   kernel replay. Check wall duration below 36000 seconds. Report
   module serial totals separately, with a shared job counted
   once. Recount sweep actions, generated products, emissions
   and maximum live entries at the measured parameters when
   comparing the heavy scenarios. Mark replaced probes as such
   and measure their surviving substitutes. A cache hit or a
   stopped run cannot stand in for a successful clean job.
4. For memory checks retain per-job peaks and aggregate peak
   for the same run, including resident mappings and workers
   active together. Record the enforcement scope, memory and
   swap counters and out-of-memory events. Require at most
   24 × 2^30 bytes, no swap, no kills and all successful exits.
   Compare affected jobs before and after every split. Rerun
   the integrated gates on the revised manifest. Adding
   separately timed maxima cannot demonstrate compliance.
5. For each row attach the relevant manifest paths, log offsets,
   measured numbers, comparison and verdict. A family total
   requires coverage of all its submitted jobs. A real measured
   deficit is a failed verdict even if the measurement itself
   is complete. Acceptance still requires every gate to pass.
   A missing artifact leaves its measurement pending.

## 11.8 · Three-shard pilot predictions

Use the three shards selected for the WB360 pilot by the queue
coordinator. This tests the six-table partition shared with WF364.
The full WB360 schedule fails the updated memory screen. Treat the
three files as three isolated launches, excluding prerequisite builds.
Record revision, module names, byte sizes, build order, job IDs,
wall, user, system, maximum resident bytes and success for each.
Keep failures and retries separate. Use the first successful fresh
compile of each. Do not count cached hits as zero seconds.

The three queue files are bundles. Use the exact members in field 7
of WholeShards2752 WB.360.tsv at d1f75214f, base aa18b5071.
Freeze the following unconditional donor predictions before reading
results. The memory column is the original bundle screen in bytes.

| File | Members | Raw B | TR6 CPU s | TR7 CPU s | Screen B |
|---|---:|---:|---:|---:|---:|
| WholePilotB003 | 17 | 253330 | 19.26 | 42.10 | 11199537152 |
| WholePilotB032 | 40 | 188813 | 32.60 | 86.34 | 11178504192 |
| WholePilotB009 | 72 | 90720 | 51.16 | 147.88 | 11046879232 |
| Total | 129 | 532863 | 103.02 | 276.32 | compare separately |

Charge one 3.00 user plus 6.40 system launch per bundle. Per member
TR6 adds 0.58 user and zero system. TR7 adds the empirical clipped
mean (80906.19 − 56804.815242 − 517 × 9.40) / 10004 CPU seconds
from NonceTimeSplit2752 at 03b21c12e. WholePilot2752 on bramcohen/astra-w20-wbpilot at 4fd523b6f
splits this into 2405.33 / 1573 user and 620.16 / 1573 system
per member. Compute totals before rounding.
Serial wall proxy equals CPU assuming a fully occupied worker.
Both models treat all members as unknown for this comparison.
These are predictions, including for memory. No parallel admission
decision follows from the original screen.

For the primary comparison sum max(0,user−3) + max(0,system−6.4)
per bundle and compare the total to 74.82 and 248.12 seconds by
absolute error. Report both errors and raw times. Three selected
bundles cannot calibrate the entire submission.

The wrapped sources at 4fd523b6f have sizes 253212, 188348 and
90006 B in table order. Compare queue inputs to the three hashes
in WholePilot2752, retaining 21, 60 and 66 axiom commands respectively.

### First fresh results for 11.8

All three passed at 4fd523b6f86c7a495f31254fd762e377de77f5c6.
The job ID prefix is P-20261231T042812-primary-pilot followed
by the suffix shown. Submission order was B003, B032, B009.
The target logs completed in order B003, B009, B032. Each
target had state build. The wrapped hashes, manifest traces,
artifacts and all 147 axiom reports passed the checks in
[ProbeScores2752](ProbeScores2752.md). Only the isolated
measurement advances to stage 6.

| Suffix | Wall s | User s | System s | Peak B | CPU s | Clipped s |
|---|---:|---:|---:|---:|---:|---:|
| B003 | 120.99 | 98.77 | 4.96 | 6919290880 | 103.73 | 95.77 |
| B032 | 90.14 | 51.92 | 5.75 | 7196590080 | 57.67 | 48.92 |
| B009 | 552.05 | 516.14 | 13.76 | 6250086400 | 529.90 | 520.50 |

Total CPU is 691.30 s and clipped work 665.19 s. The registered
absolute errors are 590.37 s for TR6 and 417.07 s for TR7.
TR7 is closer on this comparison. B009 alone exceeds both
predictions for the whole triple. No inference about general
merging cost follows without the separate controls.

## 11.9 and 12.7 · Narrow Mathlib imports

Compare the seven-entry cut in NonceTimeExternal2752 at 0a92e9c62
with the same pinned source, grouping and toolchain using the old
imports. The entries are Alias29PortProb, Expand, Uniform2752CoupledExchange,
Uniform2752PlayerPathCount, Uniform2752SpillTail, ReaderPMCopies2752
and ReaderPMTuple2752. The candidate replaces the Mathlib root with
ordinary imports of Mathlib.Tactic and Mathlib.Data.Nat.Bitwise.
Keep all other imports. Include any client repairs in the source delta
and check the package limits again.

Use paired queued runs with matching prerequisite cache conditions.
Require clean logs, compiled outputs, unchanged target statements
and permitted axioms for every affected client. Include the final
comparator replay. Record failures separately. Keep Mathlib cached
in both arms and account for loading it in each affected launch.
The historical 667 affected launches belong to Trim.670. Recompute
the affected set on any new graph. Measure wall, user and system
differences and all paired process and group peaks. Report time to
failure separately, with no saving assigned to a missing result.

The 0.53 s per launch figure is a sensitivity. NonceMathQueue2752
at f6a031b9f compares small modules with only seven controls across
three jobs. That contrast does not estimate the change from a broad
to a narrower Mathlib import. The [overlap test](OverlapWindow2752.md)
uses modeled relief. Only a matched run can establish an actual
change. Do not stack I3, I4 and I5 savings.

An alternative first comparison is the joint Expand and Alias29PortProb
edit of NonceMathFrontier2752 at 532ff007a. On Frontier.189 the
full-import ancestry calculation gives 164 affected launches for the
pair versus at most ten for any single edit. One remaining ancestor
can retain the entire umbrella. Hold the other five headers fixed
in this arm. Use the +362 B revision in NonceMathClients2752 at e82999175.
The two initial replacements cost 78 B, with 284 B for eight client
imports. Add Mathlib.Data.BitVec at Alias29Gate, Alias29Scan,
Alias29SearchMoment and Uniform2754CallsCell. Add these four imports
at the indicated clients.

| Client | Ordinary import |
|---|---|
| Alias29PortGeo | Mathlib.Analysis.Convex.SpecificFunctions.Basic |
| Uniform2752FinalPProductPairsV2 | Mathlib.Data.NNRat.BigOperators |
| Uniform2754OrdinaryHistoryProbeMiddle | Mathlib.Data.Nat.Choose.Multinomial |
| Uniform2754OutsideTripleResidualScreen | Mathlib.Algebra.Order.Chebyshev |

The archive lacks Assembly2752Limits, and the source review alone
cannot certify any client. Count the 86.92 CPU
second sensitivity only as an alternative to I3. Recheck the ancestry
after packaging, including generated imports, for both arms.

## 11.10 · Submission syntax inventory

W17 owns the inventory. Work from the complete proposed submission,
including additional suppliers and generated files. For each custom
elaborator, macro or syntax declaration, record the source revision,
defining command, uses, importing clients and the declarations
needed after replacement. Check command variants and local notation
in context. Separate comments, ordinary library syntax and quoted
text from active declarations. Repeat after bundling and pruning.

The initial example is Uniform2754ChainRadiusProofJointPropose22
at 1c37db3f2. The term elaborator terminalWords calls forecast,
which uses the partial computation through layer and stock. Trace
both the command and its clients. Moving only the declaration out of
a file still leaves its invocations unresolved. A proposal can be
produced outside the submitted sources if the ordinary Lean consumer
checks all required facts independently. Preserve those checks.
Account for any replacement data, evaluator, proof code and imports.

Pass when the entire packaged reach contains zero custom elaborators,
macros or syntax declarations and zero remaining uses of removed
commands. Record source hashes and all affected downstream checks,
including the standard axiom reports, queue build, export and replay.
Report size, time and peak deltas against the same roots. The
inventory is pending and has no separate saving.
