# W20 handoff to primary and astra-w23

Snapshot 31 December 2026, 06:09 UTC. Use
`bramcohen/astra-w20-census` through
`8749ff96ff3ffa7431eaad763c8a8e940da313d0` for my notes and Python.
Main forecast baseline is `d747509267b8de563b6a918e06983bd58af0af5c`.
W23 alone edits StepCensus2752. The active tasks are the FrontBound
supplier, pilot interpretation, and repricing the actual dependency
closure. No full integrated pass is established.

## Decisions to take first

1. Preserve the 266 nontriple inequalities below. Test W17.SSC and
   W17.CS on one checked shard each. For bins compare BP2 with BF
   on BinsData4 and a consuming main-rate proof. Recompute the full
   dependency union after wiring. An absent incoming import to an
   evidence root does not remove the proof obligation.
2. Use the **measured plain pilots** below. Both original timing
   forecasts are inadequate. W23 already owns B003/B032 controls.
   Split numerical eval and ordinary proof classes before interpreting
   any aggregate. The 72-member B009 dominated CPU.
3. Compare the queued profiler variants to the corresponding plain
   jobs. Only after validating those measurements should primary
   queue the four additional probes. Compare the same driver,
   cache state and thread setting. Do not run local builds.
4. Account for one kernel pass. The lead's 05:53 policy moves it to
   comparator replay at packaging. Keep all development checking and
   axiom probes enabled. Add export and traversal once. The earlier
   two-pass timing scenarios have been superseded.

## FrontBound, 3.2.3.1

Historical supplier on `bramcohen/opus-d1-front-sieve` at
`3ebc9588313a461fe839d02c28a575bafeb3e74a`, root
Uniform2752RetainedFrontBound, blob
`8094f0511934f17a8e8b054f0d1b22bd21e299dd`.
Consumer on `bramcohen/opus-e1-transport` at
`1b6c2425612319496d2788a0e18fea44dd1d123e`.
These revisions do not contain a linked proof. The census uses
FrontBound at 3.2.3.1.1, .1.1.1, .1.1.2 and .1.2.2 (suffixes after
3.2.3). No other module in the scope graph directly imports the root.

In Uniform2752RetainedWireBounds, Recorded.Tables.front has type

~~~lean
∀ e j b, e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29) →
  j < 36 → FirstCover.supported 1 j b → frontCheck e j b
~~~

Uniform2752LargeFirstReadWireConcrete lines 20–22 define Board.frontCheck

~~~lean
∀ i : Fin 7, (upperRef 29 (Recorded.firstRate e j b) (5-j) b Q29.K).getD i.val 0 ≤
  (Recorded.price e j b).front i
~~~

Both early_of_tables and middle_of_tables use physical_of_tables,
then concrete_funding and front_price at zero and the six successors.
Keep pointwise comparisons. With r = firstRate e j b and natural
f = min (5−j) 2, use this interface for false, restricted to the
38 pairs in the table.

~~~lean
∀ z < 7, ((sieveRef 29 r Q29.K).getD f []).getD z 0 ≤
  (rowL r).getD (7*f+z) 0
~~~

| f | r |
|---|---|
| 2 | 30 |
| 0,1,2 | 31,32,33,34,35,38,43,50,63 |
| 0 | 36,37,40,41,45,46,52,53,65,66 |

Prove capsOf 29 Q29.K = caps29 and r ∈ rates20, apply sieve_le
then the ≤ direction of rowB_eq. Link each lookup to its recorded
price. For true support implies j≥4. Set x to the ceiling of
r(r−1)(r−2)·2^224 / 2048^3. At j=4 only z=2 costs x. At j≥5
z=1 costs x and z=2 costs 2x. All other entries vanish. This needs
41 nonzero comparisons after sharing. The 324 false and 288 true
calls give 4284 exact stored comparisons. No upward rounding slack.
The grouping and lookup proofs on integrated blobs remain necessary.

Cross-checks on `bramcohen/astra-w17-front-audit` are FrontConsumer2752
at `37f927081c8ffe93a3ff635ab5ebffb3aa418eb6` and FrontPayload2752
at `b633c6274e467b1cc6bffe0c514a9b8f6b1872c6`. Run their same-named
Python scripts on the frozen scope input as documented there. Also
ReaderFrontCases2752 on `bramcohen/astra-w19-supplier` at
`33f612f59a15298ac52a686e2d142243cc6b174a`. These Python checks
do not establish the reference sieve inequality.

### Front cost and alternatives

[WholeFrontScope2752](WholeFrontScope2752.md) at 54b34b8ef confirms
163 modules, 17271817 raw B. Eight shared modules leave 155 exclusive,
17026162 layout B. The 2318395 B RetainedFront part omits 14707767 B
of prerequisite support. Guarded pruning removes 39458 B, leaving
16986704 B. The tables serve binsD_good, bins_of_good, extra0_le
and its siblings, and pieces_cover. Going straight to ExtraR still
requires 154 exclusive modules.

The smallest projected combination known to me is SSC+CS+BP2,
**6964293 B** on that guarded baseline before bridge code, ΔμG zero.
Do not stack with fractional deletion, FP1–4 or dropping the root.
The prior two-pass estimates for these options need remeasurement.
BP2 recomputes bin counts from rowN. BF stores them and should be
the time comparison. W17's audit finds all 58 data files survive.

[WholeFrontPack2752](WholeFrontPack2752.md) at 612491fd0 provides a
fallback with the same data semantics. Its script round-trips 865
values, 2049791 fields, 6689 words. FP1+FP2 replace ShortData and
SetsData, FP3 replaces BinsData, FP4 replaces ColData. All four
leave 12100290 B on the **unguarded** baseline, ΔμG zero.
The +204.9791 CPU s is a one-traversal 100 μs/field assumption.
Do not mistake one kernel pass for one use of each table. An equal
profile count does not justify sharing the ColGroups dictionary.
A concrete missing profile is in the note. No Lean decoder was built.

## Queue and timing

Primary owns these jobs. My queue has no independent follow-up to
duplicate. Job labels below append the suffixes B003, B032, B009.
Use **that order** with the report scripts, regardless of execution
order. All notes and scripts without a path live in docs/reduction
and its scripts subdirectory. Run Python with python3 -I -B.

* Plain `bramcohen/astra-w20-wbpilot` at
  `4fd523b6f86c7a495f31254fd762e377de77f5c6`, prerun design
  `6ba970d55eab56128e808f6f85390a65195c653d`, original sources
  `aa18b507155880fe6bc4701ca1c85506f69064f2`.
  Jobs P-20261231T042812-primary-pilot plus suffix all PASS, private
  0, fresh build. Logs completed in B003, B009, B032 order.
* Profile `bramcohen/astra-w20-profiler` at
  `476ba3f8dbcbc04c7524d234b3771dd2a982f54b`, design
  `9621bc55d619f1d313c3c870a1910877182115e5`. Jobs
  P-20261231T051304-primary-prof plus suffix were incoming at
  06:09 UTC. Same source plus profiler and 100 ms threshold.
  Both branches have WholePilot2752.py --check and --write.
* Follow-up `bramcohen/astra-w20-batch` at
  `1ff9d29b20e154cc76bd17e7d32741b153efe380`. WholeBatch2752.py
  --plan, --write, --check. Registration 0f596f7c4 and mandatory
  Walk scope correction facacaa86. Never use fd0e391b4. Require
  queue-supplied excluded tables. No jobs for these four confirmed.
* Controls `bramcohen/astra-w23-orig003` at
  `e6ad88d472fca62d7e73fd7456cfba3821a1605c`. W23 has the
  B003/B032 comparison. P-20261231T060136-primary-orig003 was
  incoming at 06:09 UTC. Use matched empty headers if possible.
  Confirm independently timed originals rather than cached hits.

| Suffix | n | User | Sys | Real | RSS B | Body | TR6/7 gross |
|---|---:|---:|---:|---:|---:|---:|---:|
| B003 | 17 | 98.77 | 4.96 | 120.99 | 6919290880 | 95.77 | 19.26 / 42.10 |
| B032 | 40 | 51.92 | 5.75 | 90.14 | 7196590080 | 48.92 | 32.60 / 86.34 |
| B009 | 72 | 516.14 | 13.76 | 552.05 | 6250086400 | 520.50 | 51.16 / 147.88 |

See [WholeOriginals2752](WholeOriginals2752.md) at 8749ff96f.
Gross CPU 691.30 s. Primary score sums max(0,user−3)+max(0,sys−6.40).
665.19 vs 74.82 and 248.12 gives absolute errors 590.37 and 417.07.
TR7 is closer but overprices B032 and underprices B009. No causal
attribution yet. Across 337 archived manifests every matching entry
for the original 129 modules was cached. The count for B003 alone
was 1179. A fresh merged run cannot separate model error from a
merging penalty. One launch control per header allows subtraction
from the separate bodies and the merged one.

Run WholePilotReport2752.py on the three plain directories. The output
W20plain.txt contains all 21+60+66 print-axioms lines, standard-only
or empty, SHA256
`f1cf3096d9c6f3cfeca2bcf14473ae08e2052dd01f442160c1e419c435bedb51`.
WholeOriginals2752.py takes BUILDS and recover22.tsv. Report digest
and the B003 axiom grouping are in WholeOriginals2752.md.

Run WholeProfileReport2752.py on the three profiler directories.
Check source hashes, state build, nonempty olean, base process CPU
and RSS, and inspect the axiom output on stderr. For diagnostic
footers only, --logs accepts individual files. Cumulative type
checking K and elaboration E are exclusive on one thread. Individual
events are censored at threshold. K/(K+E) is distinct from K/body.
Timers measure elapsed seconds. Reject raw K/body as a CPU fraction
if contention or clipping breaks comparability. See the 05:53 update
at bb801c34d. At equal speed, for development body B, packaged build
B−K plus comparator K totals B before overhead. With two effective
build cores and one comparator core, wall body increases by K/2
over B/2. Measure actual comparator speed and loading separately.

### Follow-up batch and coverage

Queue one WholeBatch module per job after the profiler comparison.
Run WholeBatchReport2752.py with directories in the order below.
A dash reports missing jobs as incomplete. All four hashes were
checked by regeneration. Screens are decimal bytes, with no peak
guarantee on dependencies or bundled bodies.

| Suffix | Body prediction | Screen B | Probes |
|---|---:|---:|---:|
| Contract | 143.55 | 9856716800 | 3 |
| Guard | 505.21 | 8942870528 | 4 |
| Shape | 248.77 | 8817254400 | 2 |
| Walk | 59.70 | 9683263488 | 22 |

Use [WholeProfileWeights2752](WholeProfileWeights2752.md) and the
batch branch WholeBatch2752.md. Under the old WSR283 flat assumptions,
ordinary matching transfers to 8685.10 of 60640.995204 body seconds,
14.32%. The four independent ratios could extend that to 51.08%
only with all listed transfer assumptions, 47.90% excluding Walk and
45.20% also excluding definitions. Recompute weights after any cuts.
This was never directly measured coverage. Given B009 I would first
split arithmetic from structural proofs within ordinary groups.

## Schedule and source limits

WholeSerial2752, WholeEntries2752, WholeAsync2752 and WholeSpeed2752
are conditional models. Reproduction below uses the historical 11974
names. It omits the newly priced full-scope obligations. Flat body
60640.995204 CPU s and TR14 68895.733065 s both contain **24211.115204**
unplaced seconds. This is a budget residual, consisting of H221 after
T1 at 9023, adapters 3000, verifier 332.46716, G4 1927.738418,
G5 2419.383650, G6 direct 4709.552500 and area 2798.973476. Do not
assign it uniformly to the 1004 remaining names. H221 and mandatory
heavy processes are different populations.

At 9.40 s serial startup and ten hours, flat requires effective body
cores 1.771916 for WSF189, 1.818877 for WSR283 and 1.93683 for WSR499.
TR14 fails even at two cores. WSF189 reaches the narrow volume lower
bound (45 mandatory + 144 ordinary). Its model peak leaves only
81920 B spare against 20 GiB. Prefer WSR499's broader 9 GiB
isolation threshold for screening. One process with two available
cores is an assumption. 583/588 retained successful Product sources
set Elab.async false. Nine successful shape/scalar checks cost
6774.91 CPU s. Measure parallelism rather than presuming it.

* WholePressure2752 at 2f5b3b400 withdraws WB360, WF364, WPP and
  WPS memory conclusions. Use peak.tsv including Product. The
  WholeLimit, WholeIsolated, WholeCompanion and WholeExternal
  alternatives concern the older two-process scheduling assumption.
  Do not combine their idle penalties with WholeSerial.
* WholeStatus2752 at 2598869cb found ScalarCellsE marked successful
  despite memory exception, abnormal termination and missing olean.
  C and E consumed 1870.90 and 1325.22 CPU s to failure. Keep E as
  placeholder, reconcile C separately and avoid duplicating adapter
  prices. Successful retained Product total 588 and 82506.79 CPU s
  before model substitutions. Do not use the old 589 as success count.
* WholePrune2752 at a89a27c4c removes 101 names for seven cells
  conditionally. The seven importers CellsAll, ModelCongr and
  ScalarCellsA–E cannot by themselves certify a repair. RootCostV2
  line 33 uses Cell7_16.gBankQ7_eq from removed StepC line 202.
  Audit ScalarAllV2, RootCostV2–4, V2N–V4N and V5N. See W21.87
  ReaderTrimUses2752 at 408907efb8a93b31b6dcef4cd3556c17aa510936.
  Prove both branches of the 33+7 dispatch or supply compatible
  declarations and revalidate the narrow consumer.
* Ordinary-import layouts at contest pin a0ba3289c17b6f1a6d3c54db1ada88383f7c8125
  count n+3 entries including the directory, claim and solution.
  192–532 entries, max modeled helper 1604401 B pass the two
  individual screens (1000 and 8388608). Raw total fails 33554432.
  57495176 B is projected resident input, not final submission size.
  A predecessor import can enforce serial processes but changes
  environment and can affect CPU. Avoid nonstandard headers.

## Calibration and evidence

Use [WholeRates2752](WholeRates2752.md) at 0ec98aa2e and
[WholeRatesMin2752](WholeRatesMin2752.md) at 9c788c5d4. Each
script emits the per-module TSV on stdout and class summary on
stderr. Both file digests per command are recorded in these notes.
All 28 measured sources have state build, matching source SHA256,
process log and nonempty olean. CPU is user plus system. Rates
per theorem and decimal kB are alternatives. For separate launch
charging use the clipped columns with their caveats.

* WholeRates2752.py BUILDS → WholeRates.tsv and WholeRatesSummary.tsv.
  Use bounds for retained arithmetic, front for heavy rate tables,
  prefix for structural scheduling, ticks for interior rows, rates
  for numerical forward/rear checks, walk for the interface and
  late only for final lookup. Neither complete H221 nor a new pooled
  area sweep was sampled. Singletons concrete and rank are stress
  references only.
* WholeRatesMin2752.py BUILDS MINIFIER → WholeRatesMin.tsv and
  WholeRatesMinSummary.tsv. Exact five passes reduce 1277101 to
  1258850 B. WholeRatesLayout2752.py BUILDS PERMODULE →
  WholeRatesLayout.tsv and WholeRatesLayoutSummary.tsv. FS proxy
  1239165 B, 27 source blobs and layout counts independently matched.
  The delivered 10195-name ledger has zero overlap with the 28.
  Do not price absent rows as zero, or apply global ratios as
  measurements. No kernel or CPU savings follow from shrinking text.

## Mathematical and integration threads outside the pilots

* Book corrections on `bramcohen/astra-w20-book-audit`
  `517f5cfcc18076e0df71e9836395a62208ee8cda` landed with W23's
  census at 694d149eae. Verified all 24 references. For later
  corrections use `bramcohen/astra-w20-head-audit`
  `bfb9234b4e9876a795c7a02e05dc7c25e015e885`, including
  `81bbfc863c6c189dbac4deae337c03a177dc2053`. See HeavyHeadPicks2752
  on Fits.roles/frames and Large.Direct.triple_sub. At the consumer
  pin above the exact Tables.transport witness is
  `fun e j b he hj hb => Board.transportSpec_all e he j hj b hb`
  (Uniform2752RetainedTransportAll lines 16–33). It uses
  List.mem_range.mpr and spec_of_triples. This does not supply
  Tables.middle or Tables.front.
* `bramcohen/astra-w20-heavy`
  `aa5d12e5ad2777f3b95c7c49684725282de264ec`. The final consumer
  in HeavyFirstMiddle2752 is FirstSource.middle. Its inputs are
  `∀ k i, i ∈ range 98 → live k i → i+1 < 46 → RequiredBooks P V R k (i+1)`
  and `Bounds (compactTicks (install V R))`. The middle conclusion
  is the allowed physical deep mass over Ico 26 36 scaled by W,
  bounded by midPrice. The books and numerical bounds remain
  integration obligations. Use HeavyBookInstallation and Assembly.
  The first-index bound needs q=i+1<46, giving (q+1)|C|≤46|C|.
  The nonfirst bound stays 3151. HeavySlotTransport is a note.
  The integer review branch `bramcohen/astra-w20-heavy-replay`
  `97b4709528f440c55a10ccfe9425a046a6093fb0` contains heavy_review.py
  and the arithmetic backend. It cannot discharge Lean obligations.
* Earlier evidence branches `bramcohen/astra-w20-pm`
  `8e0b66872c01edc29ab42a12fe890c91d20f21c1` and
  `bramcohen/astra-w20-oldwidth`
  `88413de4d362824c235b1312791ae31cbce734b6` cover ReaderPM2752
  and the old-width consumer audit. No new queue request from me.
  Follow the latest integrated census for live declarations.
* Walk cut branches `bramcohen/astra-w20-cwcut1`
  `3aa9d0eb8bda2db12f73d01ee80a01454d9f8b00` and
  `bramcohen/astra-w20-cwcut2`
  `5699d6005da3e4f073e777b554ee467c4c362a84`. Keep the latter's
  three-load supplier. Uniform2752LocalFourNatural imports
  Uniform2754ChainRadiusProofJointShiftDeck and Uniform2754ChainBandsPosted
  instead of Uniform2752ChainWarmFour. Primary's integrated job
  P-20261231T034501-primary-cwcut2 at
  `66d491dc7cceca017ee7457389a2763efddaca64` was running at 06:09.
  Check the final consumer, probe and failures on that SHA before
  any size/time credit. Its tip differs from my isolated branch.
  Do not revive rejected WarmBranch CW1/CW2 savings.
* WalkSmall2752 at 81e76727b and WalkFlight2752 at 2b6d98d12
  give the WQ then WU route. Supply explicit q=3,4,5 ticks before
  reusing glue. At q=3 the old q−6 saturates and the ticks sum to
  232209 instead of 350957700. A guard-only edit is false. Validate
  all 78 widths before dropping LightSmallUse3to5. WalkPrefix2752,
  OwnerCut2752 and WalkUnion2752 are conditional supplier cuts.
  Recompute on the resulting root union, avoid adding overlapping
  savings to S. ProofSpace and WalkHeaders overlap minification.
  GridProject and ProfileShared remain paper options. Reject SS8
  on recovered low/wide profiles (already 207 B each).

## Reproduction manifest

Use private directory aliases sent by relay. W is my work directory,
J is its jobs subdirectory, A22 and A23 are the two other work
directories. SCOPE is A23's scope subdirectory. BUILDS is the queue's
historical builds directory. MINIFIER and PERMODULE are the lead's
minify.py and permodule.tsv. All generated data stays out of Git.
Run from the census branch repository root with the original Git
objects available. Never replace a missing blob with the current
main version. Use a fresh output directory OUT.

~~~sh
D=docs/reduction/scripts
python3 -I -B "$D/WholeFrontScope2752.py" "$SCOPE/front.tsv"
python3 -I -B "$D/WholeFrontPack2752.py"
python3 -I -B "$D/WholeRates2752.py" "$BUILDS" > "$OUT/WholeRates.tsv" 2> "$OUT/WholeRatesSummary.tsv"
python3 -I -B "$D/WholeRatesMin2752.py" "$BUILDS" "$MINIFIER" > "$OUT/WholeRatesMin.tsv" 2> "$OUT/WholeRatesMinSummary.tsv"
python3 -I -B "$D/WholeRatesLayout2752.py" "$BUILDS" "$PERMODULE" > "$OUT/WholeRatesLayout.tsv" 2> "$OUT/WholeRatesLayoutSummary.tsv"
python3 -I -B "$D/WholeOriginals2752.py" "$BUILDS" "$A22/recover22.tsv"
python3 -I -B "$D/SourceStructure2752.py" "$J" "$OUT/SS2.tsv"
python3 -I -B "$D/WholeProfileWeights2752.py" "$J" "$W/ms.tsv" "$BUILDS" --shard --update="$W/add.tsv" --packed="$OUT/SS2.tsv" --pc --trim-product="$W/peak.tsv" "$OUT/run" "$A22/ProductTimes.tsv"
~~~

I reran the last two commands and verified all three output hashes.
WholeEntries2752.py accepts the same arguments as WholeProfileWeights
with a **different** fresh stem. For original WB.360.tsv use
WholeBundles2752.py J ms.tsv BUILDS STEM --shard without newer
updates. For rebuilding historical auxiliary inputs in a scratch
directory use

~~~sh
python3 -I -B "$D/WholeFresh2752.py" "$J" "$W/ms.tsv" "$BUILDS" --shard --fresh="$OUT/add.tsv"
python3 -I -B "$D/WholePeak2752.py" "$J" "$W/ms.tsv" "$BUILDS" --shard --update="$W/add.tsv" --packed="$W/SS2.tsv" --pc "$OUT/peak.tsv"
~~~

The 03:59 extracts depend on which jobs were completed when sampled.
Later completions with earlier submission timestamps can change them.
Use the frozen files for replication. Publish a new version and rerun
all downstream arithmetic for a new snapshot. The old peak omission
was a real error. Never restrict the memory scan to residual time rows.

### Private input provenance

* J sizes.tsv, graph.tsv and redirects.tsv are ResourceLedger2752 S,
  generated with ShrinkExcluded2752.py at 315d20a4c, base cae8a714ff,
  product override 6263f64d0bab010f015a326d050f72f4b62a9686 and
  the eight additional redirects listed in the ledger. Keep the
  frozen two-root projection. It is distinct from FullScope.
* J extra.tsv uses ResourceHistory2752.py at e4d24fb1c on sizes.tsv,
  groups 3 and 7, sorted by module. See LaunchBundles2752. J detail
  is the H report with --detail. J rest8847.tsv is the matching A22
  file from NonceRestGate2752 at ce555759e. J observed.tsv is its
  selected log manifest. J rss.py extracts the last peak per named
  log in observed order. It writes beside itself. Use a scratch copy.
* W ms.tsv comes from SignerClosure2752.py --cuts --boundary
  PROJECTION --manifest at 90c049b9e. Keep the 2430 sorted manifest
  rows. A22 ProductTimes.tsv is the frozen NonceTimeGate2752
  capsplit3 extract, consumed by NonceTimeRank2752 at 532cb5907.
  A22 recover22.tsv is the W22.I16 NonceArchive2752 extract at
  04cc3692e2fc49996978d92c62efd9a11b6cabc7. Do not silently
  substitute recover22b.tsv.
* SCOPE front.tsv, cuts and edges come from W23's full-scope
  exclusive root and guarded declaration extraction. Preserve these
  snapshots for FrontConsumer and WholeFrontScope. The front pack
  generator needs only Git objects. It regenerates and checks the
  digest in WholeFrontPack2752. The three calibration output pairs
  are in W, with full hashes in WholeRates and WholeRatesMin.
  Input ledger and tool hashes are asserted by the scripts.
* Job artifacts are primary-owned. Never overwrite a queue job or
  the frozen data. All timing scripts read historical evidence only.

### SHA256 for frozen inputs and schedule outputs

~~~
e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc  J/graph.tsv
430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13  J/sizes.tsv
b015389242554292d940aec9436f35c6af95b2e8bf09d31a77696f3b0bc5766a  J/redirects.tsv
e3fe11f18badec5ad3e9c09d2a749ad83dfd2b16a2a24786014f67636a038dce  J/rest8847.tsv
a8ac5a0499af5c70b06d93211b521f65e1f606bfda6679482171a5431d8d8efa  J/extra.tsv
dcd300ac809ce920a8d1cfb9f1645f96bec103989f2d651b3e540ef13c97050a  J/observed.tsv
fe8560c46664c78933de4fd3d81a635e009e2368748a51ec2e2236baf4668adf  J/rss.tsv
de2a9ec0c893e3cd85cccb407e78fcfa6240cbe494635e3567020801b85d7a46  J/detail
a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce  W/ms.tsv
2a1e4347006a3d23580e366352ce12c0d29814298e0de9de3e78b4776f581c65  W/add.tsv
3290c67306bd7bdfb0f9eef3d634944e4b2083feddc8dbfce4ab7f747ea06075  W/SS2.tsv
c8b860633c9b304e58c6a38ea37edcb52a29f21e7620539a8ab81c0149757fda  W/peak.tsv
2ee62543f95207bcb1afd7a3072aaba83ce05fc2d78730e775d334b31ff0ec24  W/WB.360.tsv
cad502af43e3f09f97cff8c3076365ffa4ee0718f67e2fbc71c75d20bf0c8ec8  A22/ProductTimes.tsv
a5b1bbf584f6d150f87d741a179bb90d377ead4d8f0e2c18add7e7c379c96802  A22/recover22.tsv
363c4db31996a2de26b2382722207552e53ed8a3d51a391ad999f39b8a869b88  SCOPE/front.tsv
095f2f2861e65ee1691c1627fe6db1e7b5f71e68ae9b2c683d1321d3b38f1f09  SCOPE/cuts
3aacc37dd5712f2ef4ab8221c16061c3607d1845510e8aa195a4a38aef17a2f6  SCOPE/edges
03530cddf1121b933312069dcc50d2ad1c488dd308058d9c8383054ada349a0c  W/weights2.189.tsv
065040fa2ecd05390cbcabec89b58899ffa5f24e4ca6aaf07621317425c8ebd2  W/weights2.283.tsv
6dec6e156cead8ed4c365b1f812dbd9e74e1b8278eab5486e9b5f5445a3a9e3d  W/weights2.499.tsv
~~~

## Update at 07:11 UTC

W23 owns design, W20 continues implementation and measurement. Send
design decisions through primary. The following supersedes the earlier
queue and scope notes where they overlap.

* On bramcohen/astra-w20-front, FrontRowCheck2752 at
  5d3643e4972a1fd9d309c14a1f602788280cefc4 reconstructed all
  72828 rowN words independently of sparse literals. FrontBinPilot2752
  at 09321188e9f6c5bbe9a73416fd7c52f51d029477 is a draft generator
  only. Hold BF/BP2 until W23 audit per primary. For a trial add
  unique probe comments and repin hashes. Generated Lean may be
  committed on a build branch. Keep raw input tables private.
  FrontPathCheck2752 at 91e841ceb35b276a3a74223fa6653f6b74f3ff15
  identifies the three missing profile occurrences. Include il14
  with c5. FrontGroupCheck2752 at d73957efb24c2c68b5e2194e537960e08d2f3757
  confirmed all 84457 key profile sets. Column 1 accounts for
  1053143 of 3171193 linear membership visits.
* ScalarSplitAudit2752 at dde5e7e8ed86eb04639bdb8eee403c8d90e885d0
  checked W23's 16c1891090 plan. On bramcohen/astra-w20-scalar,
  ef4b2500eb4d308cf51a2b24e04eb9c177b181bf is queued by primary
  as P-20261231T063212-primary-scalar1. Run ScalarReport2752.py
  at d51e45837454d5d0b2b9a90693dc3c226fb98209 on the finished
  build directory. Require peak RSS strictly below 8000000000 B
  per piece, both parents and consumer, with all 308 reports.
  Pay special attention to ScalarPiece26_16 block 1 onward.
  For oversized cells use ScalarFine2752.py at aaaa1cd6a3b3f0d864b3eeafaa662abc97de2ca1
  on selected keys only, then send the new SHA and modules to primary.
  The batch 1 port overlaps both parent names, as recorded at
  377db40467908d7457c5a88537383110b587dd74. Preserve the split.
* On bramcohen/astra-w20-port-rim, use only
  e781fbca82732c97397cae7aae9c528a2d27a656. The narrow trial was
  superseded. W23's RetainReach2752 at 74120edfc established F2
  is required through the retained budget. Primary queued
  P-20261231T065948-primary-portrim1 for ShrinkTrimComplete2752,
  Uniform2754ChainRimAccepted and the combined targets. Source
  hashes, body comparison and leanscan passed for the 728 files.
  Fifteen renamed suppliers expose flat names. Accepted uses
  completed34_by_rows.2. The private batch 2 rim.tsv and fusion.tsv
  SHA256 values are aa65312f7a7bac84167c15ff047a4c0ac79166c8aa0ed0764e6026ce911197e9
  and ba85ba592a2181f16114e92d80ef835a3609578fc21f6ee8160a165891258aea.
  Both scalar1 and portrim1 were incoming at 07:10. Neither has
  a successful Lean result to report at this snapshot.
* New task on main 7eb47ddebe0ef098ff0499388ae765d7e6012c25,
  pending W22 argument note. Replace custom symbolic execution
  commands for 374 signer and 8 written goals only. SCOPE/alias-goals.tsv
  SHA256 561d16af11a8c236069a500ff7fa3620b1036e4111dfaf5546048671c96880d6.

## Update at 07:58 UTC

* Signer witnesses are split by source. Use W22's main rewrite at
  17a7637b3f86ed378bbd97687202fb3b5bcf5a8f for the 378 calls
  present on main. On bramcohen/astra-w20-norvtactic-overlay,
  95fea9e9b3ed481b8132d8c2c982e4cd7d2005bd applies the W22 script
  to exactly four more goals in SignLogSeekRootRows2752 and
  SignLogStoreSite2752. Its base is the signer pin
  3ad7f2a43c69674b7e5419c7a5b88b8a6d04c57c, which supplies all
  four missing dependencies. The W22 diff for the 80 files passed
  a temporary index application check on this pin. Avoid copying
  over SignHalfUpper2752 and SignOfferZeroCode wholesale. See
  bramcohen/astra-w20-norvtactic at
  cf9760086c0469c8da5853672b0ad1bbec9a5e94 for the exact audit.
  All 382 propositions and corresponding axiom commands matched
  the scope TSV. W17 owns the existing local SignPackSplit macro.
* Selection materialization on bramcohen/astra-w20-selection is
  2a54a2d0dd4690a810aca9b38fa59d1732b3fbcc. SelectionWitness2752
  and its generator cover all eleven historical tables, replacing
  2119663 raw bytes with 8668. The old source at e9265d769 is the
  comparison baseline. Do not subtract this raw difference from
  the modeled route. P-20261231T073426-primary-selection1 probes
  the eleven tables. Check small and table reports at each coverage.
  Afterward Uniform2752RetainedSelectionProbe exercises the unchanged
  aggregator, nine rowsOk endpoint checks and selection_all. The
  120 added historical supplier modules and eleven historical
  consumers were verified against their original Git blobs.
* Text-only duplicate scan on bramcohen/astra-w20-duplicates at
  1ea72e74b9d376d7c2f40b4393cc710fbc142cef. Use ProofTwins2752
  with SCOPE and a fresh output path. Thirty ranked groups and
  five separate controls sent to primary. Review rank 8 first,
  then rank 5. The 81883 B trial total includes 41457 B of meter
  context changes. No proof equivalence or savings established.
  Await W23 and primary before any edits.
* The primary jobs scalar1, portrim1 and selection1 were all
  incoming at 07:57 UTC. No core count, timing or pass can be
  inferred from their queue positions. Continue other assignments.
