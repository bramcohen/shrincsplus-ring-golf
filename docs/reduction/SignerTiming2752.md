# Incremental signer CPU sensitivity

Use the wider sample below for the current estimate.

## Four-job baseline

The 117-group estimate in OwnerBundles2752 covers launches only.
At the same fixed cost a partial sample adds **2552.07 CPU s** to
those launches for work beyond startup, before charging the other
1486 modules. Do not subtract any of this from the S time scenario.
No timing change is established for the revised proofs.

Run SignerTiming2752.py on the four-field manifest, window117.tsv
and the shared builds directory. Select completed capsplit2, capsplit3,
a5lower2 and a5follow2. Use local logs with exactly one timed process
record and maximum RSS, no error or sorryAx, an olean and byte-identical
Lean source. Retain the cheapest user plus system sample for each
module. Mixed imports, tool states, caches and machine pressure
remain uncontrolled. The --paths output includes sample rows with
module, group, CPU, user, system, real, RSS and job. The digest is
00ea952d5c5b592a4c4ad88c74cffeb1d36844611ea99b6dac37d350ddfaf381.

The viable sample covers 533 of 2019 post-bypass modules, 2905369
of 11339031 raw B before replacing imports. Of the 117 groups,
70 have samples and only three have samples for every member.
The selected records come from capsplit2 (6), a5lower2 (446)
and a5follow2 (81). Together they ran 2538.48 user and 3058.63
system seconds, 5597.11 CPU s. Their sum of real times, 22088.03 s,
includes contention. It cannot serve as elapsed time on two workers.
The largest eligible single-process RSS is 7747715072 B for
SignLogPathPrefix2752. Peak group memory remains untested.

For observed CPU cost c and assumed removable startup h per input
module, assign max(0,c−h) to the proof. Charge the proposed output
group launches separately at 117 × 5.76 = 673.92 CPU s. Varying h
tests how strongly the estimate depends on the startup assumption.

| h | Additional sampled CPU s | Including launches |
|---:|---:|---:|
| 2.88 | 4062.07 | 4735.99 |
| 5.76 | 2552.07 | 3225.99 |
| 8.64 | 1161.68 | 1835.60 |

This is neither a lower bound nor an extrapolation. It assumes no
slowdown or speedup within a group, no change to import costs beyond
the assumed startup and no extra cost for the 33 edited clients.
Both undercounting missing proofs and overcounting reused work are
possible. Suggested pilots by individual user time are
OwnerMatchedExit2752 (60.41), SignOfferUpperCode (52.80),
SignOfferZeroCode (45.35), SignUpperSplitCalls (42.77),
SignLogRun2752 (41.30) and SignLogHeapRange2752 (31.43).
Do not credit any pilot twice against this sample.

## Offer return pin adjustment

The manifest still has the unqualified versions of SignLogOfferDecision2752,
SignLogOfferEnd2752 and SignLogOfferBody2752. Integration commit
61835d698f6599051cb16875d460066becdf947e ports the three-file
4e3b045b3 fix with four axiom diagnostics. Relative to the original
blobs this adds 114, 47 and 44 B, respectively, at unchanged imports
and statements. Include 205 B once when updating this pin, subject
to a fresh source inventory and the next shared build.

## Wider sample through a5follow2

Pass --wide --paths to scan 734 completed job directories through
20261231T005946, keeping the same eligibility test and tie break.
The selected rows hash to
ddda899808896493c049cde4b53fa813e3a2d4f4ec12a6c2b0c6f7bfc54efaf6.
This replaces the four-job estimate. It covers 823 modules and
4932827 raw B, with 1196 modules still unpriced. Of 93 groups with
measurements, only six are complete. The sum of 3887.12 user and
5475.23 system seconds is 9362.35 CPU s. The sum of real times
37713.46 s includes overlapping jobs and contention.

| h | Additional sampled CPU s | Including launches |
|---:|---:|---:|
| 2.88 | 6992.11 | 7666.03 |
| 5.76 | 4654.12 | 5328.04 |
| 8.64 | 2506.54 | 3180.46 |

Prioritize a memory replay of W055 alone. Its nine timed members
add 356.70 CPU s at h = 5.76. Job 20261229T141433-bramcohen-w9-w9marked1
provides the only eligible records for TopAllowanceRows (12074696704 B,
140.54 CPU s) and TopAllowanceCheck (14578647040 B, 69.46 CPU s).
Check imports Rows. Adding those two peaks would assume simultaneous
processes for dependent modules. A combined compilation may retain
state across that boundary. Measure it against a split before Check.
W114 has another large process, Top2752RecoveryConfluence at
10803232768 B. W114 depends transitively on W055 in this grouping.
Neither observation certifies a safe pair of concurrent builds.

## Division pin adjustment

Commit 42d70567f3e82344419d35e354167d63e076329c changes the blanket
stop exclusion to checks on the slices actually executed. All three
success addresses lie within the old exclusion interval. Relative
to the manifest, the SignLogOffer files Divide, Half, Counter, Decode
and Mask grow by 57, 90, 256, 37 and 47 B including diagnostics.
Allow another 487 B beyond the earlier 205 B until remeasurement.

## Exposing parallel work

Save the wide --paths output to wide.tsv. Append `--schedule wide.tsv`
to the SignerClosure2752 command in SignerBypass2752. Use the original
order of survivors from the 117 windows. Treat S as already built.
A signer job occupies one worker for its launch and residual CPU
seconds, with h = 5.76. Schedule ready jobs by decreasing longest
remaining chain, breaking ties by index. Reserve both workers if
W055 is next, waiting for any running job to finish. This is an
isolated tail scenario. Overlap with S, import effects, thread
counts and memory contention can change the integrated result.

Split one group at a time at a member boundary. Minimize the
resulting maximum path length, breaking ties by group and offset.
Only a group on a longest path can improve the maximum. For each
candidate, compare paths avoiding that group, paths through the
left or right half alone, and paths crossing both halves if there
is a dependency. Contiguous topological order precludes a path
leaving the left half and returning to the right via another group.
Recompute the graph and assert the predicted maximum at each step.
The two-worker heuristic can get slower even as the maximum path
shrinks, for example at the eighth split.

| Extra groups | Added import B | CPU s | Longest chain s | Two workers s | Two workers with 5.76 s per unknown | With 11.52 s |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 5328.04 | 4828.83 | 4828.83 | 10951.24 | 17097.16 |
| 4 | 72 | 5351.08 | 3605.93 | 3968.39 | 9491.85 | 15187.48 |
| 16 | 360 | 5420.20 | 2707.39 | 3226.11 | 8243.96 | 13421.38 |

First test the four cuts before SignLogKeyFirst2752 in W054,
SignCounts2752 in W019, SignLogOfferEnter2752 in W058 and
SignLogCapChildDebitReadback2752 in W068. These add 23.04 CPU s
for a modeled 860.44 s shorter tail. The 16-cut alternative adds
92.16 CPU s for 1602.72 s shorter under the same assumptions.
Both stress columns keep the selected cuts fixed. Source deltas
charge only import changes with three-digit names and the same
local sections as OwnerBundles2752. Reprice shared headers before
combining with SR. Book no elapsed saving without a replay.

## Transitive imports

Independently on the unsplit graph, remove an edge to a W group
if a different direct predecessor already reaches that group.
Induction in index order gives identical reachable W groups. The
script asserts equality at each vertex. Keep every direct S and
external import. This removes 640 of 763 W edges, saving 7680 B
of the 13597 B canonical imports. The same test after four splits
removes 7548 B from 13669 B, a net saving of 7476 B relative to
the unsplit unpruned graph. After sixteen splits the net saving
is 7428 − 360 = 7068 B. Use only one variant. Verify public
visibility, import order, instances and initialization by replay
before relying on this graph argument. No CPU saving assumed.

## Including the S predecessor graph

The same --schedule run now also checks graph.tsv from the frozen
projection. Map redirected local S edges through window780.tsv
and attach all local W edges as above. For every vertex compare
the full reachable set with the union of the retained predecessors
and their reachable sets. Keep the 457 B external signer lines and
all external S imports outside the reduction.

| Source to dependency | Before, 117 | After, 117 | After, 121 | After, 133 |
|---|---:|---:|---:|---:|
| B to B | 38388 | 15372 | 15372 | 15372 |
| W to B | 3984 | 96 | 96 | 96 |
| W to W | 9156 | 1476 | 1668 | 2052 |
| Total local B | 51528 | 16944 | 17136 | 17520 |

The extra saving at 117 groups above the W-only test is 23016 B
from 1918 S edges and 3888 B from 324 boundary edges. This takes
the local total down by 34584 B including the previous 7680 B.
For four and sixteen cuts use 34392 and 34008 B instead, including
the cost of new imports. No adjustment for changed header sharing.
The W to B deletion needs the frozen S reachability, even if all
original B to B lines remain. Recompute after any reordering or
scope change. The same visibility and replay caveats apply.

## W055 pilot design

Run `python3 -IB docs/reduction/scripts/SignerAllowance2752.py`.
The input is data/ht3-allowance.txt at 7861ba0a8, row source
7ae981479833871aff2c33f676a61d62d679ce9a. This is a paper test
for the 69.46 CPU s TopAllowanceCheck job. Keep the public statement
root_checked and the exact rootFits expression unchanged.

At each integer demand from 0 through 7183 choose the first minimum
line on each side. A run ends when either index changes. There are
48 joint runs and all 25 indices on both sides occur. The compact
list of triples (start, west index, east index) takes 557 ASCII B
before declaration syntax. Treat it as untrusted. Require consecutive
nonempty runs covering the entire domain, valid indices and equality
of each selected line with its sheet minimum at both included endpoints.

For any competitor y and selected line x the endpoint checks imply
x ≤ y at both ends l and h. If l = h this suffices. Otherwise multiply
the left inequality by h−t and the right by t−l, and add. Distributing
the affine formulas gives (h−l)x(t) ≤ (h−l)y(t). Cancel the positive
factor. Membership gives the reverse bound against the minimum.
This proves exact equality throughout a run without a slope or
ordering assumption. An upper bound alone would leave a subtraction
of the previous bill to justify.

Initialize the zero bill at scale and charge it times scale. Carry
the current factor and previous bill across all run boundaries.
At demand t ≥ 1 advance the factor by up with once, multiply by the
two selected prices, then charge the truncated increase times tail
at t−1. Induction on remaining steps gives the original increments
recursion by the equality just proved. The script checks every
direct row against the interval scan with integer rounding retained.
The slack in scale-four units is
3516574208385396126778987351648074489547923803638637770440.
Line evaluations including endpoint checks fall from 359200 to
19360. This counts arithmetic expressions, not kernel reductions.

Reserve 6144 B including the certificate for a possible pilot.
At 25% variable CPU proportional to those evaluations and zero
extra checking overhead, the modeled saving is 16.43 CPU s.
Above 16.43 CPU s overhead this scenario loses. Budget zero actual
saving pending time and peak RSS replay, and replace rather than
add to the W055 baseline. TopAllowanceRows independently checks
217506 positive grid positions across all witnesses, 149200 for
west and east. The run certificate does not reduce that work.

## Replay inventory

For the original timing inventory append `--jobs JOBS` to
`--wide --paths`. JOBS contains the sorted directory names from
the wide scan, one per line, restricted to matching completion
records present at 2026-12-31 04:04:40 UTC. On the original service
volume the done JSON modification times allow this reconstruction.
The SHA256 over newline-joined names without a terminal newline is
cb3f3d84efb747e524e6aba2847b4b4c6a03a794f56d9e9ccdf018ed02e469c9.
The script checks the digest and availability. One earlier submission
completed at 04:04:54 and now enters the unpinned scan. Replaying
the pinned 734 jobs reproduced the complete original stdout byte
for byte. No service logs or job lists are checked in.

For just the unsplit local import reduction, pass `--prune` in
place of `--schedule wide.tsv`. This works without service history
and reproduces all three original and reduced counts for 117 groups.

## Submission phases after kernel deferral

Development builds retain the full kernel check. The timings above
remain checked development costs. Packaging alone defers kernel
checking to the compulsory comparator replay. This section applies
the phase fractions in FullScope2752 at 09e8e20a4 to the isolated
partial signer sample. It does not add another signer to FullScope,
which already has its own signer proxy and launch assumptions.

Use the same --schedule command and read the phases rows. For the
middle scenario scale each checked job by 70% for the packaged
build, recompute its remaining path and rerun the two-worker
schedule with W055 exclusive. Charge export and comparator replay
at 30% each of checked CPU in series. Use ideal worker efficiency
during execution, with the actual idle periods from this model.
No separate global idle or efficiency charge is included here.

| Groups | Checked CPU s | Build CPU s | Build elapsed s | Export s | Replay s | Total CPU s | Total elapsed s |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 117 | 5328.04 | 3729.63 | 3380.18 | 1598.41 | 1598.41 | 6926.45 | 6577.01 |
| 121 | 5351.08 | 3745.76 | 2777.87 | 1605.32 | 1605.32 | 6956.40 | 5988.52 |
| 133 | 5420.20 | 3794.14 | 2258.28 | 1626.06 | 1626.06 | 7046.26 | 5510.40 |

Thus four cuts cost 23.04 checked CPU s or 29.952 total CPU s.
Modeled elapsed falls by 588.484 s including the two serial phases.
Sixteen cuts cost 92.16 checked or 119.808 total CPU s for a
1066.608 s shorter model. The fixed rows leave the 5.76 CPU s
launch in the build and apply all fractions only to the residual
proof work. That changes the four-cut saving to 629.956 s. The
other rows vary the removed share and both serial fractions with
the same workload. Neither timings nor memory are verified for
this packaging. The 1196 missing proof costs remain unpriced.

With the 40 B per file reserve from FullScope, the signer shares
are 4680, 4840 and 5320 B. Charge no second reserve if the full
40000 B is already booked. Against 117 groups the four cuts add
232 B before pruning or 352 B after pruning, including the 160 B
reserve increment, before repricing shared headers. Keep the
original +72 B import delta in the raw development inventory.
