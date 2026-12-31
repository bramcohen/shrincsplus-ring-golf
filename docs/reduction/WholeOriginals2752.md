# B003 and the missing unbundled comparison

The fresh queue job P-20261231T042812-primary-pilotB003 validates
the preregistered source at 4fd523b6f8. State build, nonempty olean,
successful job, 120.99 wall, 98.77 user and 4.96 system seconds,
6919290880 B peak. All 21 axiom probes passed. The 15 FastRows eval
declarations (4207, 5006, 5202, 5206, 5207, 1000, 1001, 1201,
1202, 2000, 2001, 2201, 2202, 3000, 3001) report no axioms.
Placement.counts reports propext. Placement.early and Placement.cover
report propext and Quot.sound. Placement.distinct, Placement.subtreeSafe
and Alias29.Transform.corners report propext, Classical.choice and
Quot.sound. The script reproduces every line.

## Baseline audit

Use scripts/WholeOriginals2752.py under python3 -I -B with the queue
builds directory and W22.I16 recover22.tsv. Extract the ordered source
names from the pinned generator, then hash the original bytes at
aa18b5071. In 337 archived manifests for jobs started before 05:57 UTC
on December 31, all 1179 matching B003 constituent entries were cached.
Entry has 315 matches. Alias29Corners and the fifteen Alias29Eval
modules each have 54. No matching process log was found. All 17 also
have evidence none in recover22.tsv. The same holds for B009 and B032,
with 4028 and 2551 cached entries. Digest of the snapshot report
including the B003 probe lines

    da0e18daac8916a976a4f7c25d87334cca5b3f02156bccfb674ce87ce6663dc9

## What failed

Gross CPU 103.73 s exceeds TR6 by 84.47 and TR7 by 61.63. At the
predeclared clipping rule the observation is 95.77 s against 9.86
and 32.70 rounded. The excess is in user time. System time is below
the assumed 6.40 launch coordinate. Even the launch saving versus
the 17 originals is unmeasured. The fifteen Eval sources alone have
249482 of 253330 raw bytes. Each has one numerical kernel check.
Do not transfer the observed 5.634 clipped seconds per member to
ordinary structural proofs.

Let B be total standalone body CPU and D the net body change from
merging under the same clipping convention. B+D=95.77 admits both
(B,D)=(95.77,0) and (9.86,85.91). Thus the data reject the merged
point forecasts without identifying the cause. Replacing these 17
flat assignments by the observation alone adds 85.91 s if the final
grouping matches. Do not also apply a multiplier to those members.

## Discriminating control

In the queue use the same driver and source pin, separate fresh
processes for all 17 unchanged bodies. Unique top-level module names
can avoid cache hits. Keep original imports when measuring standalone
cost. Require state build, source identity, success and matching probes.
Measure a header-only control for each distinct original header and
the union header to estimate import cost. For target m subtract its
control CPU from its measured CPU. Compare the sum of these differences
to bundled CPU less the union control. This contrast estimates the
change inclusive of export and imported-environment effects. Report
the preregistered clipped contrast separately. Repeat under similar
load to quantify noise. A cheaper first probe is one large Eval and
one small Eval, but it cannot identify the full contrast.
