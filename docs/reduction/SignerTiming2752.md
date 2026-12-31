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
