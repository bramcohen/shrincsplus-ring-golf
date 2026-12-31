# Bundles and the critical path

**Scalar memory screen failed.** At 007627568d the queue lead
reported interpreter memory exceptions under `lean -M 16000`
for ScalarCellsC after 1,603 user s and ScalarCellsE after 1,402
user s. Both unsplit modules remain blocked pending measured W11
replacements. The older timing figures below retain their historical
meaning. See [the affected bundles](ScalarScreen2752.md).

This is a size and dependency model for S in the
[resource ledger](ResourceLedger2752.md). It leaves the Lean files
unchanged. The proposal puts 8,695 modules into 780 bundles and saves
538,254 modeled bytes. The modeled excess is still **18,949,680 bytes**
against 32 MiB, before new suppliers or other packaging.

## Inputs

Run [BundlePlan2752.py](scripts/BundlePlan2752.py) with the directory
containing sizes.tsv and graph.tsv from S and the path to
capsplit3_costs.tsv from C. The graph rows in increasing module-name
order have module, tab, space-separated redirected local imports in
source order, newline. Graph SHA256 is
`e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc`.
Report SHA256 is
`0939db3acc27b218b5817e267523c253b729b13cd89bf290ea7054496cac8181`.
The S projection already charges a net 80 bytes for 998 import
redirects. It checks that the two roots reach all vertices and
that no redirected original remains reachable.

For an ordering experiment assign each module the seconds of its
name in C or zero if absent. This covers 664 names totaling 125,677
seconds. It includes a failure and does not compare blobs. The zeros
are missing data. Treat the same durations as additive within bundles
to isolate serialization from any change in processing speed.

## Invariant

Visit dependencies in sorted depth-first order starting with
SecurityBands2752 and then SecurityClose2752. Emit a module on return
and only once. Check that every dependency index is strictly smaller
than the caller's index. In that order compute

    start(m) = max of start(d) + time(d) over dependencies d, or 0.

For any edge from m to d the nonnegative time implies start(d) ≤
start(m). Thus stable sorting the first order by floor(start/20)
preserves every dependency, including zero-duration ties. Cut the
result into consecutive groups. Start a new group upon changing
time window, exceeding 20 modules, exceeding 131,072 modeled body
bytes or exceeding 540 assigned seconds. Allow an oversized singleton.
A noninternal dependency then points to a strictly earlier group.
Deduplicate these group edges. The script checks the ordering again.

The longest weighted chain ending at a group is its weight plus
the largest such predecessor value, with zero for an empty predecessor
set. Induction on the group order proves the formula by removing or
appending the last group. For two workers, total work divided by two
and the longest chain are both lower bounds in this frozen model.
They cannot certify the actual submission time.

| Plan | Groups | Group edges | Largest group time | Longest chain |
|---|---:|---:|---:|---:|
| Separate | 8695 | 18084 | 1977 s | 3064 s |
| Depth-first cuts at 16 modules or 128 KiB | 646 | 2833 | 4568 s | 96830 s |
| Windows of 20 s with the four cuts | 780 | 3199 | 1977 s | 3944 s |

The time windows avoid joining independent expensive checks through
chains of unrelated cheap dependencies. The total-work bound remains
62,838.5 s in every row. The time gate needs a change in actual work.

## Byte and entry checks

Model each old local edge by one import line at eight bytes plus the
UTF-8 name length. Subtract 689,677 bytes of such lines, add 13 bytes
per original module for an anonymous section and end, and 12 bytes per
group edge for imports of B000 through B779. This gives

    53,042,366 − 689,677 + 13 × 8,695 + 12 × 3,199 = 52,504,112.

The maximum modeled file is 1,917,111 bytes. The 780 files leave 70
entries against the provisional 850 including directories and other
files. The grouping SHA256, with each line containing the bundle name,
a tab, the space-separated ordered modules and a newline, is
`6a73152d19401fac81cf8dbbd7ab89f7e227bf616146ee553b949c0f8d312359`.

The grouping verifies only local edge order. A section does not
restore independent module environments. Before using a group, check
private names, namespace balance, open declarations, parser or option
changes, attributes and instances visible to later declarations.
Account for external imports, renamed references and any forced splits
in the materialized byte count. A clean queue run must cover these
changes and record memory. No peak estimate follows from summing or
maximizing the input module peaks.
