# Remaining Lean work at 2752

Start with **S11, S06 and S10**. Their combined import closures
save 3161368 raw source bytes if the queued replacements pass.
Measure S11 first. It removes 142 source modules and adds 45.
S07 and S12 together also merit an early timing run because their
old full-check builds are expensive and the kernel decisions remain.
The phase split is unknown.

There is **no demonstrated saving on both axes**. The two starred
rows are candidates only. The full 41-root source graph goes from
408765287 B at d567274d44 to 403439683 B at 2ca184d20, a conditional
5325604 B reduction. W17 independently reproduced all 39 deltas and checked the
57 unique table rows, score order and numerical S intervals.
The forecast already assumes substitutions. Subtracting that cut
from its 615242 B gap would count them twice.

## Priority table

The **unverified CPU s** intervals are sensitivity cases pending
ktc and ld. They are neither measurements nor confidence bounds.
Negative values mean slower. Each T row is a separate timing
rewrite of an S group. Its old cost overlaps that group entirely.
Do not add them. The 54 S and C timing credits are unchanged.

S numbers follow SwapMap2752 at d348bce8d. The key is the first
member. C numbers cover every ForecastSplit2752 budget above
50000 B at f7cc838a2. Only Retained has zero C. All 15 C charges
sum to 32361423 B. PilotPrice2752 at 8206259d1 leaves C unchanged.

* **Reference B** is the isolated raw cut for S, the remaining
  projected charge for C. A C charge is not a saving.
* **Cut B** is the incremental 41-root source reduction for S,
  charging helpers once, including added axiom reports and removing
  unreachable sources. For C only three independent pilots matched
  int3 inputs exactly. Their raw cuts total 4242 B. Other C rows
  receive zero until a replacement has a comparable source baseline.
  No row claims packaged bytes.
* **CPU saved** is credited elaboration plus replay CPU seconds
  under the two-CPU limit. Zero means unmeasured for these rows.
  **Old CPU** is observed clipped user plus system time for the
  original module bodies only. S and C use the frozen TR7 sample.
  T uses the broader source archive, excluding S10's extra 22
  callers. Coverage is observed names over comparison names.
  A dash denotes no observation.
* **Score** is cut B / 615242 plus credited wall savings / 214078.
  Use the earlier StepCensus wall gap only as a sensitivity scale.
  Compare the two-CPU elaboration schedules, both exports and serial
  replay separately. A second of serial replay can save a whole
  elapsed second. Parallel elaboration work can overlap. No ordering
  depends on this scale while verified time credit is zero.
  Sort descending by score then ID.
* **Work** estimates remaining Lean effort. S means local checks
  or a small repair, M a shared proof or multiple callers, L a
  dependency family or new invariant. Owners are proposed leads,
  with W23 handling stack integration. Census IDs refer to the
  nearest accounting or technique row in StepCensus2752 at
  9d3caf2bf. They confer no extra credit. A queued SHA identifies
  a signed checkpoint, not a successful build.

| ID | Group or budget | Reference B | Cut B | CPU saved | Unverified CPU s | Old CPU | Coverage | Work | Owner | Census | Checkpoint or action | Both | Score |
|---|---|---:|---:|---:|---:|---:|---:|:---:|---|---|---|:---:|---:|
| S11 | Alias29Alphabet | 1013899 | 1997791 | 0 | 178.21…194.93 | — | 0/2 | L | W23 | 10.8.5 | queued 6131aa305 | candidate* | 3.2472 |
| S06 | Uniform2752FinalPProductEBankDefs | 603268 | 619258 | 0 | -29.77…18.23 | — | 0/1 | L | W23 | 10.8.12 | queued 52888222a | — | 1.0065 |
| S10 | Alias29Check07B | 551161 | 544319 | 0 | -10859.50…10855.65 | — | 0/110 | L | W23 | 10.8.28 | queued 7c11bf2cf | — | 0.8847 |
| S07 | Uniform2754Load15Stage1LL | 513098 | 513098 | 0 | -14411.89…14411.89 | 14403.89 | 46/46 | M | W23 | 10.8.27 | queued be76fff1f | — | 0.8340 |
| S09 | Alias29Diff0 | 381259 | 381259 | 0 | -414.86…411.01 | 409.51 | 8/8 | M | W23 | 10.10.97 | queued 6837703e6 | — | 0.6197 |
| S12 | Uniform2754Load17Stage1 | 205296 | 205296 | 0 | -5712.98…5712.98 | 5651.67 | 16/16 | M | W23 | 10.8.27 | queued b4e84b7b4 | — | 0.3337 |
| S01 | Uniform2752FinalPProductRankCertK_0_0 | 170516 | 170516 | 0 | -372.78…365.09 | — | 0/82 | M | W23 | 10.8.17 | queued b303e65d5 | — | 0.2772 |
| S08 | SignImage2752 | 128029 | 128029 | 0 | -7.69…-3.85 | — | 0/1 | M | W23 | W19.67 | queued e9a856d60 | — | 0.2081 |
| S19 | MorePairs | 112150 | 112150 | 0 | -0.52…0.52 | — | 0/1 | S | W17 | 10.8.59 | queued cb9aeae2d | — | 0.1823 |
| S15 | Uniform2754V4 | 98364 | 98364 | 0 | -129.79…125.95 | 127.87 | 3/3 | M | W23 | 10.10.98 | queued e0513d253 | — | 0.1599 |
| S20 | PairBatch0 | 89598 | 89346 | 0 | -194.78…194.78 | — | 0/7 | M | W21 | 10.10.74 | queued ffeb67f75 | — | 0.1452 |
| S14 | Alias29Sections | 87349 | 82923 | 0 | unknown | — | 0/1 | S | W23 | W19.65 | queued 5c797cdc3 | — | 0.1348 |
| S04 | Uniform2752FinalPTops2752 | 42775 | 74211 | 0 | -0.66…2.98 | — | 0/1 | S | W23 | 10.8.30 | queued 4765749ac | candidate* | 0.1206 |
| S03 | Uniform2754OutsideTripleEdgeTable | 50729 | 50729 | 0 | -1.92…1.92 | — | 0/1 | S | W23 | 10.8.20 | queued c50e6b75a | — | 0.0825 |
| S18 | Alias29Images | 42617 | 45257 | 0 | -3.85…0.00 | — | 0/1 | M | W23 | 10.8.33 | queued 7d98e573f | — | 0.0736 |
| S05 | Uniform2752FinalPGuardHistReplay | 38237 | 38237 | 0 | -1.92…1.92 | — | 0/1 | S | W23 | W19.70 | queued c50e6b75a | — | 0.0621 |
| S17 | Uniform2754SmallSeed | 30229 | 30229 | 0 | unknown | 0.0 | 1/1 | M | W23 | W19.76 | queued 118ead269 | — | 0.0491 |
| S21 | Alias29Blocks | 27194 | 25984 | 0 | -1.92…1.92 | — | 0/1 | M | W23 | 10.8.42 | queued a8f92038c | — | 0.0422 |
| S02 | Uniform2752ColumnsTBoundsCells | 24404 | 24404 | 0 | -5.58…5.58 | — | 0/1 | S | W23 | 10.10.14 | queued c50e6b75a | — | 0.0397 |
| S13 | WarmPolicyData2752 | 20626 | 23266 | 0 | -1.92…1.92 | — | 0/1 | S | W23 | W19.50 | queued 180a637ed | — | 0.0378 |
| S22 | Alias29PinWeightData | 20892 | 20892 | 0 | -1.92…1.92 | — | 0/1 | S | W23 | 10.10.48 | queued 34890618b | — | 0.0340 |
| S30 | ExtensionSplit | 11453 | 18758 | 0 | -88.35…88.35 | — | 0/6 | M | W21 | 10.3 | queued 2ca184d20 | — | 0.0305 |
| S25 | Alias29HeaderTickets | 12714 | 15354 | 0 | -1.92…1.92 | — | 0/1 | S | W23 | W19.59 | queued b024576b1 | — | 0.0250 |
| S23 | Uniform2754SmallBuilt4 | 3702 | 3523 | 0 | -3.85…3.85 | — | 0/1 | S | W23 | W19.53 | queued 1b79e6960 | — | 0.0057 |
| S24 | Uniform2754SmallBuilt5 | 3121 | 3121 | 0 | -1.92…1.92 | — | 0/1 | S | W23 | W19.53 | queued 1b79e6960 | — | 0.0051 |
| S26 | Uniform2754SmallBuilt0 | 2384 | 2384 | 0 | -1.92…1.92 | — | 0/1 | S | W23 | W19.53 | queued bd6e7e895 | — | 0.0039 |
| S27 | Uniform2754SmallBuilt3 | 2302 | 2302 | 0 | -1.92…1.92 | — | 0/1 | S | W23 | W19.53 | queued bd6e7e895 | — | 0.0037 |
| S28 | Uniform2754SmallBuilt2 | 2302 | 2302 | 0 | -1.92…1.92 | — | 0/1 | S | W23 | W19.53 | queued bd6e7e895 | — | 0.0037 |
| S29 | Uniform2754SmallBuilt1 | 2302 | 2302 | 0 | -1.92…1.92 | — | 0/1 | S | W23 | W19.53 | queued bd6e7e895 | — | 0.0037 |
| C05 | Product · FullLow cells and quota normalization | 1504834 | 1930 | 0 | -16.44…16.44 | 16.44 | 42/1002 | L | W23 | 10.8.6 | pilot d2e3ecdbb | — | 0.0031 |
| C06 | History · Cohort membership | 1498690 | 1802 | 0 | -37.15…37.15 | 37.15 | 22/876 | M | W23 | 10.8.16 | pilot f8d672e16 | — | 0.0029 |
| C10 | Support · Register and memory frames | 502261 | 510 | 0 | -6.24…6.24 | 6.24 | 6/209 | M | W22 | 10.8.26 | pilot e003f9b54 | — | 0.0008 |
| C01 | Programs · Signer frames | 10338349 | 0 | 0 | -38.95…38.95 | 38.95 | 28/646 | L | W2 | 10.8.42 | unpriced | — | 0.0000 |
| C02 | Reduction · Shell and reader interfaces | 6124793 | 0 | 0 | -48.89…48.89 | 48.89 | 168/1547 | L | W23 | 10.3 | unpriced | — | 0.0000 |
| C03 | OtherFTS · Rim exact endpoint and outside folds | 5647737 | 0 | 0 | -5518.20…5518.20 | 5518.2 | 122/1007 | L | W20 | 10.8.7 | unpriced | — | 0.0000 |
| C04 | First · FirstBook height runs | 1604569 | 0 | 0 | unknown | — | 0/265 | M | W23 | 10.8.25 | unpriced | — | 0.0000 |
| C07 | Chain · Chain fold allocation | 1475156 | 0 | 0 | unknown | — | 0/635 | L | W17 | 10.8.22 | unpriced | — | 0.0000 |
| C08 | Tree · Low triple replay directory | 1471450 | 0 | 0 | -229.07…229.07 | 229.07 | 49/148 | M | W17 | 10.8.19 | unpriced | — | 0.0000 |
| C09 | Interior · Interior prefix sharing | 694977 | 0 | 0 | unknown | — | 0/5 | L | W23 | W23.IP | unpriced | — | 0.0000 |
| C11 | Gap · IncompleteD and LatePrefix | 440442 | 0 | 0 | unknown | — | 0/0 | M | W23 | 10.4 | unpriced | — | 0.0000 |
| C12 | Replay · Paired replay and sheets | 428828 | 0 | 0 | -3481.19…3481.19 | 3481.19 | 56/118 | L | W17 | W23.PB | unpriced | — | 0.0000 |
| C13 | Front · Front menus and paths | 195237 | 0 | 0 | unknown | — | 0/0 | L | W23 | W23.FS | unpriced | — | 0.0000 |
| C14 | Shared · Shared readers | 272971 | 0 | 0 | unknown | — | 0/0 | M | W23 | 10.2.2 | unpriced | — | 0.0000 |
| C15 | Assembly · Assembly imports | 161129 | 0 | 0 | unknown | — | 0/3 | M | W23 | 10.2.1 | unpriced | — | 0.0000 |
| S16 | Alias29TreeMul | 16116 | 0 | 0 | deferred | — | 0/1 | L | W23 | 10.3 | keep original | — | 0.0000 |
| S31 | Uniform2754ChainRimLedger | -1438 | 0 | 0 | deferred | — | 0/1 | S | W23 | 10.8.57 | hold 792c8ac4f | — | 0.0000 |
| S32 | Uniform2754OutsideTripleBalance | -1438 | 0 | 0 | deferred | — | 0/1 | S | W23 | 10.8.57 | hold 792c8ac4f | — | 0.0000 |
| S33 | Alias29SrStable | -704 | 0 | 0 | deferred | 1.03 | 1/1 | M | W23 | 10.3 | keep original | — | 0.0000 |
| S34 | Uniform2754ImagesTapes | -636 | 0 | 0 | deferred | 3.08 | 1/1 | S | W23 | 10.2.2 | hold 81f3f7972 | — | 0.0000 |
| S35 | Uniform2752FinalPProductRankCertDefs | -517 | 0 | 0 | deferred | — | 0/1 | S | W23 | 10.8.17 | in S06 | — | 0.0000 |
| S36 | Uniform2752FinalPExtMeterBaseB | -592 | 0 | 0 | deferred | — | 0/2 | M | W23 | 10.2.2 | hold 66f1406e6 | — | 0.0000 |
| S37 | Alias29ColumnFamilyTopWire | -5227 | 0 | 0 | deferred | 0.33 | 1/1 | M | W23 | 10.2.2 | hold 55ad2c65f | — | 0.0000 |
| S38 | VerifierLayerWire | -5227 | 0 | 0 | deferred | — | 0/1 | M | W23 | 10.2.2 | hold 55ad2c65f | — | 0.0000 |
| S39 | Uniform2752FinalPExtMeterRates | -5227 | 0 | 0 | deferred | — | 0/1 | M | W23 | 10.2.2 | hold 55ad2c65f | — | 0.0000 |
| T07 | Load15 family time rewrite | — | 0 | 0 | -14411.89…14411.89 | 14411.89 | 46/46 | L | W17 | 10.8.27 | separate from S07 | — | 0.0000 |
| T10 | Alias29Check time rewrite | — | 0 | 0 | -10496.72…10496.72 | 10496.72 | 83/110 | L | W17 | 10.8.28 | separate from S10 | — | 0.0000 |
| T12 | Load17 family time rewrite | — | 0 | 0 | -5712.98…5712.98 | 5712.98 | 16/16 | L | W17 | 10.8.27 | separate from S12 | — | 0.0000 |

## Reading the time ranges

Use W17's broader archive only for sensitivity. For each matching
source digest with a completed trace, average the positive parts
of user minus 3 s and system minus 6.4 s, summed per run. Traces
of imports may differ. For S rows fill missing old changed bodies
at 1.923388 s each. S10 includes the 22 additional size proofs.
Let X be that old changed cost. Let D be the cost of lost names
minus added names, using the same fill where needed. Hold launches
and unchanged bodies fixed. Vary changed cost from twice the old
cost down to zero. The illustrative saving is D−X through D+X.
This treats one full-check body as a proxy for elaboration plus
one replay. It is uncalibrated on the target VM. For C and T
vary only the observed bodies, D = 0, without extrapolation.
The S11 replacement can exceed twice the old cost because
new generation work need not scale with the old bodies.
An unobserved C budget has no numerical interval. A deferred swap
has no changed body on this stack.

## What to verify next

1. **S11 and S04.** Holding common bodies fixed and charging
   1.923388 CPU s per unknown body gives 186.57 s for the net
   97 fewer bodies at S11. An archived body for the one source
   removed by S04 cost 1.16 s. Neither estimate includes changed
   elaboration and replay. Measure both complete routes with the
   same dependencies. S30 loses two sources with zero clipped
   archive time.
2. **S07, S12 and S10.** Expanding the joins leaves 2560, 1024
   and 3224 decision sites respectively, unchanged. This is
   6808 sites on each side. Count each same-line Tree.join tactic
   as doubling its remaining terminal decisions. T07, T12 and T10
   need a separate reduction in repeated checking. Compare a
   shared subtree certificate with the current per-leaf decisions
   on the same input, including the cost to replay its proof.
   The option probes on old code only isolate repeated checks. S01 goes
   from 744 to 144 markers with changed arguments. Count no
   seconds for declaration reductions alone.
3. **S06 includes S35.** The basis split avoids duplicate names.
   S10 includes 22 transitive size callers. S23 pays the common
   plane helper. S04, S19 and S30 preserve separate optional
   proof modules. S16 would grow by at least 502 B once its
   missing multiplication proof is included. S33 also stays out.
   Alias29SrChoice and Uniform2754ImagesKeptConstruction use
   evalLoop. Alias29ColumnRenew and Alias29ColumnSaltRenew use
   evalTree. All four are reachable. Merely importing the new
   leaf definitions drops the required proofs. Restoring the
   supplier's 2124-byte Alias29SrValues against the nominal
   1708-byte cut costs at least 416 B before import repairs.
   S31–32 share one 1438 B
   helper. S37–39 share 5220 B of helpers. Neither bundle saves
   bytes even when charged once.
4. **C work.** The frozen role model contains 33 predecessor
   files priced above 50000 B. Of these, 26 are superseded Front
   names with no match on int3. The other seven are SignLogCapNondraw,
   ProductFullLowDefs, ProductPairsV2, ProductCell6_16Defs,
   ProductCellCommon, OutsideStoredInteriorPacked and the Rim
   EndExact78Closed source. Only OutsideStoredInteriorPacked has
   a frozen timing observation (25.34 s). Prioritize the FullLow
   reconstruction and the missing Rim cost witness before taking
   savings from those families. The earlier file prices cannot
   be added to the current pooled C budgets.

## Evidence

Use the 41 roots and member digest in SwapMap2752. Apply the stack
in S order with S35 installed at S06. At each step follow imports
from all 41 roots and sum UTF-8 source lengths, excluding the 17
nested entries. Diff the union of reachable modules, never a sum
of per-root cuts. Retain generated members at their pinned lengths
for this source comparison. A clean regeneration and both root
builds are still required.

A static dependency audit of the stack finds 384 changed or new
sources and 9123 reachable names including nested modules. No cycle
was found. The three new modules outside the graph are MorePairsAudit,
TrioOptionalWide and Uniform2752FinalPOptionalTops. Comparing the
transitive imports of surviving names finds 5513 with at least one
lost dependency. A declaration-name scan after excluding comments
left 12 short names in 37 source and name pairs. These include
namespace components, local binders, fields and tactics. For example
the two won references bind the event Boolean locally. This scan
cannot detect all resolution, instance or reduction changes. The
queued caller checks and clean root rebuild remain necessary.

W17's frozen TR7 timing join covers 570 of 6772 disjoint direct
or comparison names, with 29973.51 observed CPU s before row
rounding. The 54-row timing input SHA-256 is
f9d6671567d2c0dced1175f09461c170c73e953c9cd4a7402d7e037e4f8d6763.
No matching replacement and replay pair was available. Keep
archived source matches separate since dependency traces can
differ. Reprice a row only from paired elaboration and replay
runs, with each side including its own helpers and callers.
