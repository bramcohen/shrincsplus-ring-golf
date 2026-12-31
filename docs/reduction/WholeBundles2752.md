# Whole graph launch options at 24 GiB

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WB364 | graph, high | astra-w20 | WholeBundles2752.py, 3.5 GiB reserve | 0 | +4096 | −1438.20 |
| WB377 | graph, high | astra-w20 | same, 3.75 GiB reserve | 0 | +4096 | −1316.00 |
| WB393 | graph stress | astra-w20 | same, 4 GiB reserve | 0 | +4096 | −1165.60 |
| WB376K | graph, keep LC and signer files | astra-w20 | --keep, 2.375 GiB reserve | 0 | +4096 | −1325.40 |

Use one option. CPU is only the launch difference versus 517
at 9.40, replacing all other launch rows including WQG and T12.
Do not also price a positive launch for every body in fixed work.
WB364 saves 3938.60 vs 783. At a common 364 launches the old TR6
and TR7 formulas give 68141.89 and 79467.99 CPU s respectively.
Even TR6 requires 94.64% utilization before any extra work.
The graph below includes additional bodies absent from those
formulas. No credit for import bytes or shorter proof work.
Reprice imports, scopes and inventory separately. The +4096 B
is solely for two table splits. None of these rows demonstrates
the ten-hour gate.

## Closure and limitations

Use all S names reachable from the two security roots and
SourceFinalCheck2752 after CW3, OW, PX, WF, LT, WQ and WU.
8468 S and 586 Walk names remain. Preserve the 2077 distinct
four-root signer names before bypass. Resolve the 500 remaining
TR reader and signer names by extra.tsv blob, following their
imports recursively. This adds **599 more bridge names** beyond
those 500. Take the main and source choices in WalkUnion2752
first for nonledger bridges, then 11712f7af and a2a21a3d0.
The graph is a proposed reconciliation of frozen revisions.
No proof that these versions compose. In particular the missing
ReaderPopulation import of Uniform2752NonceDirectGate is mapped
to Uniform2752NonceReaderPopulation, which supplies the named
population namespace. Verify this adapter. Four recovered Walk
tables have only EXCLUDED sizes and no outgoing edge information.
Refresh after actual source integration and include any new roots.
The plan retains known fixed-work modules as actual bundle members.

R imports force restoration of HonestSuccessExec,
SignLogIndexedBootReturned2752, SignLogOwnerTyped2752 and
SignLogRingPaidSearch2752 (10220 raw B before repacking).
Do not claim all 58 signer deletions here. In the main scenario
bypass the remaining 54 and the conditional 124 LC vertices,
replacing incoming edges by their first surviving prerequisites.
Every splice preserves strict topological order by transitivity.
Require caller proofs before doing this. WB376K keeps all 12230
vertices instead. Neither scenario drops old data from the
memory model simply because a smaller representation is planned.

## Two necessary splits in the stress model

The original Exact78 file screens at 28.9711 GiB by itself.
For Uniform2754RimArithmeticEndExact78Closed2752 split the
candidate78 ledger before zero-based row 26. Put the first 26
complete rows in a prefix constant in a predecessor and use
prefix ++ remaining in the original. Induction on the prefix
using nil_append and cons_append gives the original list in
order. Preserve crossTest and candidate78_le. For
FusionEarly34DataClosed2752 move the first 140 private grid
rows, ending g02_34, to a predecessor, exporting them with the
same fully qualified source names, checking for collisions.
The original grid expression still reads precisely those values
in order. Keep its validations. Each predecessor inherits all
old dependencies. Keep them on the original too. Add 1024 B
to each of the four resulting files. Recheck peak when importing
the prefix, where retention can defeat the split.

## Ordering and memory

For each member use a marginal charge in bytes of

    max(0, observed RSS − 7 GiB) + 32 MiB + 12288 × raw bytes.

Add 7 GiB once per bundle. This is the LaunchBundles stress
screen. 1798 of 12052 names before splitting have an RSS proxy
(1926 of 12230 with --keep). Others have no observed excess.
Use the maximum available across the frozen sources. Historical
process peaks neither bound persistent allocations nor account
for imported environments together. Splits and changing source
identity add uncertainty. Pilot the highest peaks and memory
growth across consecutive declarations before deployment.

Build pairs from ready vertices, favoring the longest weighted
remaining path. Inside a pair, any newly ready vertex must go
on the side containing its new prerequisites. If both sides
contributed, delay it to a later pair. Cap at 72 members and the
per-slot limit. Oversized members stay single. Consequently an
edge is within an ordered bundle or goes from an earlier pair
to a later one. Every iteration admits at least one ready vertex
of the remaining DAG. Independently check all edges against
the actual order. For WB364 this contracts 24335 edges before
splitting to 4868 distinct interbundle edges after splitting.

Schedule by longest remaining bundle path, starting only ready
bundles with summed screen within the available budget, at most
two at once. The active sum can increase only at a start, when
the inequality is checked. Thus the screen holds throughout.
A bundle above the slot limit may overlap a smaller partner if
their sum fits. At WB364 eleven exceed 10.25 GiB. Eight must run
alone even with the smallest partner. Largest is B138 FullLowDefs
at 19.708 GiB, leaving about 4.292 GiB on a 24 GiB host. The top
other singleton risks are CachedRows and both Exact78 halves.
Do not run these as an unrestricted two-job build.

| Plan | Slot GiB | Pair peak GiB | Above slot | Unit-work utilization | Weighted utilization |
|---|---:|---:|---:|---:|---:|
| WB364 | 10.25 | 20.49879 | 11 | 94.79% | 89.14% |
| WB377 | 10.125 | 20.24893 | 11 | 94.72% | 89.29% |
| WB393 | 10 | 19.99940 | 11 | 94.93% | 89.78% |
| WB376K | 10.8125 | 21.62430 | 56 | 84.30% | 80.86% |

Weighted work per member is one plus floor(bytes/6000) plus
floor(positive RSS excess over 7 GiB / 128 MiB). Unit work
means one per bundle. These are scheduling stress tests only.
The pair peaks are for weighted work. WB364 leaves sixteen
launches below 380 for repairs. WB377 uses more of this margin
to protect memory. On the equal-work simulation 364 bundles
take 192 slots on two workers. Neither simulation establishes
95% utilization on real proof bodies.

## Reproduction

Run python3 -I -B docs/reduction/scripts/WholeBundles2752.py
with the LaunchBundles input directory, the 2430-line manifest
of NonceTimeRank2752, the queue build history directory and an
optional output stem. Repeat with --keep. Use detail, graph,
sizes, rest8847 and extra as in LaunchBundles, plus rss.tsv
from the selected observed.tsv logs (module then last maximum
resident set size, tab-separated in original order). The script
pins all digests, including the 457 matched signer peak rows.
No Lean invocation. Output columns are bundle, weighted start,
finish, peak bytes, source bytes, prerequisites and members.
SHA256 in table order, tab-separated with LF

    e05fda426bebb057c20ae7540b523e371923439e32a1c2bdc8ef8c7dab9b75b0
    d2a8682a4329d73b7a08e34eaed067e6f9f7f8dd750472870bbc029cb2bf851e
    33d42ca018c495dc502f615f90106da5ea90fe2d106f9c35f8a298de1bd47c1d
    8a0490be288eb05d1d8fa0052c4050c9a57ab2dc6b56d10116c2a88e98fd5310
