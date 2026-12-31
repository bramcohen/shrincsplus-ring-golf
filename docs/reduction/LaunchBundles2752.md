# Bundling the remaining launches

**LB670**, 0 μG, high integration risk. Use 480 S bundles and
46 known R bundles. Reserve individual launches provisionally
for 144 unresolved names. At 5.76 CPU seconds per launch this
costs 3859.20 seconds, **328.32 s less** than the LC18 scenario
of 727 launches. Stress alternative LB790 costs 362.88 s more
than LC18. Neither plan establishes the gate. With a partial
1333.44 s deficit even eliminating 231 launches from 727 is
insufficient. The issue grows with each untimed body.

## Files and scope

Run python3 -I -B docs/reduction/scripts/LaunchBundles2752.py
with three positional arguments, the input directory, the output
TSV and the 220-file width directory of the S projection. Append
--stress for LB790. The TSV gives bundle, inventory group, count,
bytes, modeled body centiseconds, RSS screen in MiB, lexical test
count, untimed count, prerequisites and ordered original file
stems. For the screens the suffixes .unknown, .changed and .outside
give separate name lists. The inventories are generated data.
Expected SHA256 with LF for the two full lists in order is

    c5e15e2cfb124c48e98a9154580d80c7a7b2de42c07e7414aadf2114e44c2e8a
    f3b2688f94c8d3fecd8dc700fba2bffbf43aa721e8380ac3ad3507757e8b25ae

Inputs are S sizes.tsv and graph.tsv, H detail (ResourceHistory
at e4d24fb1c with --detail), extra.tsv and the frozen 8847-name
rest8847.tsv of NonceRestGate. For extra.tsv use inventory on
sizes.tsv from that ResourceHistory, filter group first component
3 or 7 and emit name, group, blob and size in sorted name order
with tabs and LF. For rest8847.tsv use the queue extract from
astra-w22, including the RSS in bytes of the selected S log and
the original sizes before redirects. Digests are enforced. No
Lean invocation is performed.

Apply the 124 whole LC deletions and leave all 20 partial bodies
priced in full. The S graph includes fixed-work modules as ordering
barriers. In R prefer 11712f7af for reader and a2a21a3d0 for
signer, trying the other for absent files. Recursively collect
textual import names until S or an external dependency. For bridge
modules outside R prefer the signer for Sign, HT and Uniform2752Sign
prefixes. These are frozen source choices. Reconcile duplicate names
and implicit dependencies against the integrated source. No assumption
of compatibility between divergent branches is warranted.

* 1094 of 1238 extra names resolve. 127 differ from the original
  blob, including 13 with old observations. Carry those observations
  as proxies only. The 144 missing reader names have no observation.
  They have unknown cost, size and predecessors in the manifest.
  No known edge here points to one. The launch reserve permits one
  file each. Reconsider grouping when the actual suppliers are known.
* The traversal reaches another 1858 source names outside S and R.
  Include them as barriers, with **unknown additional cost**. They
  are neither proven necessary in the final route nor priced by
  this inventory. Resolve overlaps with the other fixed families.
  Three more names without source are ShrincsGolf.Oracle,
  ShrincsGolf.Parameters and ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase.
  Standard library and package imports stay external. The inventory
  does not price the entire 1000-entry package.

## Order proof and import charges

When bypassing a removed vertex replace it by the union of its
remaining prerequisites recursively. In S order dependencies
first by sorted depth-first traversal. Give each vertex a start
equal to the largest predecessor finish with empty maximum zero.
Use historical CPU less 5.76 clipped at zero, or 4.46 seconds
for unseen bodies, and 180 seconds for a fixed-work barrier just
for ordering. Stable sort by 180-second start window. Nonnegative
weights preserve dependency order. Split each window consecutively.

For R take layer zero on the first R vertices, and minus one
before any R ancestor. Propagate maximum predecessor layer,
incrementing on leaving R for a bridge, with a floor of zero
on R. Every path between two R vertices through an outside
vertex strictly increases the layer. Within a layer list bridges
first then R, stably in dependency order. Cut consecutive R runs.
Every new intergroup edge therefore points backwards. Check the
quotient graph again after taking the union of each group's
predecessors and deleting self-edges. Replace each internal
reference to a module by import of its four-character bundle
only once at the beginning of the file. Keep external names.
Bracket every original body by its own section and end. Check
namespace resolution, private names, command scope, instances
and attributes before adoption.

| Scope | Old edges | New edges | Old header B | New header B | Wrapper B | Saved B |
|---|---:|---:|---:|---:|---:|---:|
| S remainder | 15122 | 1960 | 565319 | 24364 | 97305 | 443650 |
| R resolved | 2086 | 753 | 61512 | 15974 | 14222 | 31316 |

Charge eight bytes plus the UTF-8 name length per local edge
and 13 B per original file. These are savings from separate
files. **Replace** the corresponding part of BundlePlan, never
add 443650 to its 538254. The R figure belongs to additional
suppliers only. Recompute ReaderOpen and any namespace sharing
on the changed order. Fixed modules importing renamed S modules
also need rewiring, with no credit here.

## Timing and memory checks

After LC, 1351 measured names total 14768.19 CPU seconds. Their
body charge is 7003.13 after clipping, leaving 7372 unseen.
For residual r per unseen file the LB670 variable work is

    7003.13 + 7372 r + 3859.20.

The gross saving from separate launches is 46368.58 seconds
assuming a full launch for each missing observation. Against
738 launches save 391.68, against 727 save only 328.32. More
than 0.86% slowdown on the merged body's 38025.77 s at r=4.46
can consume this advantage. The longest chain restricted to
priced bodies is 21464.11 s at that r, excluding launches and
all fixed work. This is neither a two-core schedule nor a
bound on whole-verifier time.

LB670's 360 nonsingletons contain 8413 bodies. Cut before
exceeding 40 bodies, 160000 body bytes, 256 lexical evaluation
markers, 180 modeled body seconds or 9.75 GiB in this screen

    7 GiB + ∑ members (positive part of observed RSS above 7 GiB
                       + 32 MiB + 12288 × body bytes).

Count decide +kernel and eval markers using candidate Git blobs
of matching size or the width manifest. Isolate missing lexical
evidence. The 7 GiB baseline is near the upper fifth of the
observed S sample after Load. The other allowances are stress
parameters, not proved growth rates. Untimed entries use the
same allowances without evidence for the excess. All merges
pass this model. The maxima are 159799 body bytes, 256 markers,
179.25 body seconds and 9.74946 GiB rounded up. Two such slots
plus 4 GiB would fit 24 GiB **only if the screen holds**.
B013, B081, B158, B342, B386 and B456 are isolated above the
10 GiB screen. Split or remeasure them separately, especially
B342 which exceeds even 24 GiB in this conservative size model.
Doubling the byte coefficient puts 225 merges over 10 GiB.
Repacking at that rate gives LB790 with 579 S and 67 resolved
R bundles plus the 144 reserves. All its merges meet the same
9.75 GiB screen. No individual modeled file exceeds 8 MiB.

Only 37 merges have timings for every member. First queue B364
(time), B410 (tests), B460 (memory) and B403 (bytes), comparing
the exact same bodies separately and together. Then B250, B091,
B651 and B199 for the corresponding maxima with missing timings.
Require the same statements and axiom reports. Measure process
group peak and clean CPU including export and kernel replay.
Split at the largest prefix fitting the actual resource ceiling
and revert a merge if extra body time consumes its saved launches.
The old logs cannot certify a new kernel workload or shared peak.
