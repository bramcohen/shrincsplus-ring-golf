# Two security roots at the signer integration revision

Run [ShrinkExcluded2752.py](scripts/ShrinkExcluded2752.py) from the
repository root with the parent of the four private source directories
and a fresh report directory as positional arguments. Use Python with
`-I -B`. The tool writes the full module lists locally. It neither
builds Lean nor reads compiled objects.

The baseline is `cae8a714ff12afbe5e04d2c7ca754b8be88a2c0f`.
Start from SecurityClose2752 and SecurityBands2752. At each import,
use the tracked source first, then the queue's private source layers
in order. Stop at upstream package boundaries. Traverse private
imports recursively. A module is charged once in the union, including
when it is shared between the two roots. Propagate two membership
bits from the roots in reverse topological order. At each vertex its
bits then identify exactly the roots with a path to it, by induction
on that order. Native byte lengths include comments and whitespace.

All 1,042 private sources occur in both closures. Each was resolved
from the recovered layer and has the same SHA256 as its excluded
copy and the length recorded in EXCLUDED.csv. An additional 13
names in the excluded directory have tracked sources at this revision.
The directory alone is therefore an incorrect inventory.

## One conditional substitution

Model redirecting FusionCompleted34 to ShrinkTrimComplete2752.
Keep every other baseline module and import fixed. Read only new
module names from `d4b7c89d3f4d7b9bc30b1717d12f8d30650e8385`.
Recompute reachability rather than adding isolated savings.
The redirect models the matching conclusion under the new theorem
name. It does not edit a consumer or establish elaboration. The
independent numerical proofs are queued. This is a separate estimate
from the smaller combined projection in [Shrink2752](Shrink2752.md),
which also assumed profile, ledger and other substitutions.

| Source | Original modules | Original bytes | After redirect | Bytes after |
|---|---:|---:|---:|---:|
| Baseline tracked | 9,132 | 46,347,547 | 9,121 | 46,316,660 |
| Baseline private | 1,042 | 498,613,732 | 523 | 173,174,460 |
| New tracked | 0 | 0 | 620 | 3,264,631 |
| Union | 10,174 | 544,961,279 | 10,264 | 222,755,751 |

Compared with 33,554,432 bytes the conditional union is 189,201,319
bytes over. Private sources alone are 139,620,028 bytes over. Even
eliminating every private file at zero cost would leave 49,581,291
tracked bytes after this redirect. The original tracked sources alone
exceed the limit by 12,793,115 bytes. These comparisons assume a cap
on raw source bytes in this two-root union.

## Private file decisions

The excluded.tsv report gives one decision, byte count, reason,
source layer, root membership and digest for each private module.
The families.tsv subtotals group them. Do not count the all rows
again when summing individual families.

| Decision | Modules | Bytes |
|---|---:|---:|
| Replaced by F2 | 519 | 325,439,272 |
| Same method | 47 | 78,988,301 |
| Different method | 476 | 94,186,159 |

The first category contains 455 direct blocks, 61 trees and three
dependencies that disappear with the new roots. Both old depots
and Late34Data disappear. Early34Data remains reachable through
the existing grid. Moving the grid to a new file alone saves no
bytes in the union.

The second category identifies a specific checked expression that
can stand in for at least one cached intermediate. It includes
partial substitutions. For example the low and wide profile tables
have direct formulas, but their high witnesses still require a
comparison. The seven F3 files have 547 pair equalities. Eight
further files expose 16 constant equalities each for banks or atoms.
The size column charges each entire original file and is not a
saving estimate. Changing evaluation order can increase kernel cost.

The last category conservatively keeps files lacking an identified
direct substitution. Its largest three families are the 198 Run
parents (41,626,468 bytes), 35 high sheets (19,147,240 bytes) and
10 compact stores (11,432,541 bytes). The first two require
reconstructing witnesses across stages. See B2 and B4 in
[CostTasks2752](CostTasks2752.md). The stores need their own decoder.
Even deleting all 47 same-method files for free leaves 94,186,159
private bytes.

## Largest tracked sources

The tracked.tsv report ranks 250 modules by descending bytes with
name ties resolved alphabetically. These include 77 literal tables
(8,861,660 bytes), 90 proof batches (2,484,964), 79 ordinary proofs
or definitions (2,667,408), two mixed sources (106,093) and two
indices (42,340). Classification describes source structure.
Generator headers are flagged separately. Authorship cannot be
established by syntax. Numeric character counts include comments.

The top ten total 4,637,613 bytes, the top fifty 8,365,281, the
top hundred 10,530,505 and the top 250 total 14,162,465. The three
largest candidates are FullLowDefs (1,107,684), Alias29CachedRows
(1,029,074) and EBankDefs (662,769). Inspect the shape checks,
cache entry witnesses and edge-bank slices respectively. A literal
table can instead encode an input such as fixed machine code. The
F2 column distinguishes candidates for recomputation from items
needing review and files without an identified application.

## Report digests

| Report | SHA256 |
|---|---|
| excluded.tsv | `233e6b04eabcf3f85631c82507d6f37650311853f438d16d513d620454d7f915` |
| families.tsv | `c73dfeb2c8bb3847d4573e313081dd6fa51dff04257f5602fef5f9d8b587b3d5` |
| tracked.tsv | `ee75e04df2cc7e80c20004cae9817ad3e0634c566e9defd2a61f5f5db7bcc51a` |

### Scale job projection on top of F2

The same command now checks the proposed interface substitution at
`7c68225ebe88913eb88fa0e7249563b40dca1496`. It verifies the original
caller bytes, replaces 24 imports in 21 files in memory, drops duplicate
imports of the four-bank interface and recomputes reachability. Exactly
13 old files leave and four enter. Import lines shrink by 44 bytes
overall, including a 57-byte increase among private callers. The net
saving is 680,675 bytes. The combined projection leaves 10,255 modules
and 222,075,076 bytes including 172,488,358 private bytes, a gap of
188,520,644 bytes above 32 MiB. This is a source count with unchanged
callers apart from imports. It does not measure kernel time or certify
the changed imports. All three original inventory digests are unchanged.

### Reachability budget with the earlier profiles, value tables and banks

Starting from the preceding scale projection, substitute the dependency
lists and full byte counts of the Closed2752 files at the same pinned
commit. Identify the replacement and the replaced module in the graph.
This is conditional on renaming the declarations for deployment. It does
not budget further caller changes or include the audit files.

| Increment | Replaced | Newly unreachable | Added helpers | Net saving | Bytes left | Private left |
|---|---:|---:|---:|---:|---:|---:|
| Paired profiles and checks | 14 | 4 | 2 | 52,299,857 | 169,775,219 | 119,600,430 |
| Seven F3 value tables | 7 | 0 | 0 | 16,119,318 | 153,655,901 | 103,474,564 |
| Eight exact banks | 8 | 0 | 0 | 2,454,809 | 151,201,092 | 101,007,380 |

The four pruned modules are the L and W checks for both Profile28 banks.
Each was used only by its OK module. Both helper files are charged once.
The remaining gap is 117,646,660 bytes. This projection leaves the entire
41,626,468-byte B2 family in place. All stages reconstruct both routes
and require every designated replacement to remain reachable.

### B2 deployment with width proofs

Generate the full trees with ShrinkPicks2752, ShrinkRunChains2752 and
ShrinkRunWidth2752 as in [Shrink2752](Shrink2752.md). Append
`--width DIR` to the inventory command with the last output directory.
The script verifies the sorted manifest and charges all four shared
helpers from `c62a59a2c601966b1edf6add5b43aab7539e0e99`. This projection
uses the preceding profile substitution.

Only six tracked modules import the Run family from outside, all via
Done. They are Uniform2754RetainedLedger, Uniform2754Limited,
Uniform2754Remaining, Uniform2754TightLedger, Uniform2754RaisedLedger
and Uniform2754PairedLowComplete. Redirecting 38 imports costs 570 bytes.
Restoring the public namespace of the 22 replay theorems removes 528
bytes. The new stages have distinct names. Exactly 920 files leave the
two-root graph and 224 enter. Net saving is 42,033,500 minus 795,428
minus 6,170 minus 42, or 41,231,860 bytes. The conditional combined
route has 109,969,232 bytes, including 59,380,912 private bytes. The
gap to 32 MiB is 76,414,800 bytes. This uses all 22 generated chains.
Only 17 and 28 are queued as pilots. The inventory digests are unchanged.
