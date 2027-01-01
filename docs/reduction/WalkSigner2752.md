# Disjoint additions for Walk and signer

Run `python3 -I -B docs/reduction/scripts/WalkSigner2752.py manifest BLOBS window780.tsv SignerBypass2752.txt PROJECTION SRC275 SRC339 EXCLUDED.csv`
using the inputs of OwnerBundles2752 and the S ledger. This checks
the CW3, OW, PX and WF graph from WalkUnion2752 at 6ecad79b0 with
the repository header reader and a common module namespace.
Use the retained ticket route with ready_settingsAt repaired
as in WalkFlight2752 at 34ec74167. The LT alternative requires
a new walk and a new header count.

Let S be the fixed name set and R the reach of the two roots and
SourceFinalCheck2752 after the four edits. Let A be the additional
signer modules, stopping at S. Every path in the combined graph
either stays among signer additions or first enters S at a boundary
name. All 213 such names lie in R, both before and after bypass.
By induction on the remaining path length every continuation lies
in R because R is closed. Conversely R and A each have their
original witnesses. Hence the union is exactly R ∪ A on this
graph. The intersection is empty since R outside S misses even
the wider 2430-name inventory. The proof assumes the boundary
implementations really provide the declarations required by the
signer. It does not verify those interfaces.

R includes 8506 S names, of which 86 return only because of the
extra Walk root. Do not take the larger deletion credit obtained
by stopping at two roots. Outside S, 766 tracked names cost
2620229 B. Ten absent sources are priced at 179999 B from
EXCLUDED.csv with no outgoing edges known. The 2800228 B total
is neither a bound nor a measurement of the final closure.

## Entry count

The 622 WH groups alone exceed the 103 entries left by the 780
and 117 groups. Coarsen the verified WH order into consecutive
blocks of ten whole groups. Strictly earlier dependencies have
weakly earlier block numbers by monotonicity of integer division.
For equal block numbers the source order still precedes the caller.
The last incomplete block is retained. This yields 63 files, at
most 104054 raw B and 34 members per file. The resulting 960 files
leave 40 entries for directories, splits and other suppliers.

Retain a charge for redundant old import targets even when an
edit deletes them. Deduplicate after mapping targets to groups
and reserve a section for every member, including those already
charged by WH. Canonical imports cost 65503 B before grouping and
6339 B after grouping. Deduct 12 × 776 for sections, leaving
49852 B. Hold 9852 B for repairs and model 40000 B saved at
0 μG, high risk. Add 362.88 fixed CPU seconds at 5.76 per launch
if absent from the time budget. No credit for faster proof work.
Recheck all missing imports and the order inside S after edits.

## Scenario relative to the four-root baseline

Take the nine signer changes at 1008719 B, then CW3 and OW at
15000 and 380000 B after the SS11 debit. Add Walk at 2800228 B,
10000 B for the moved WF material, less 140000 for WS4, 120000
for WH and 70000 for WD. Finally apply the 40000 B grouping
target. The resulting 44471742 B is 10917310 B over 32 MiB.
The delta is +1036509 B. Exclude other missing suppliers, numerical
payloads and any extra costs for restoring the ten absent modules.

## Small loads with LT and WQ

Use the same inputs with `--small`. Replace the ticket dependencies
with LightJoinedSplit and retain the first three SourceWalkGrid
edges, conditional on WalkFlight2752 and WalkSmall2752. The same
closure proof applies. All 213 boundary names survive. Exactly 48
S names return and the 594 extra names are disjoint from the signer
inventory. The four absent files cost an estimated 121718 B beyond
1960785 tracked B. Apply WF and WQ reserves of 10000 and 25000,
then WS4, WH, WD, WN, WSpace and WS5 at 140000, 35000, 50000,
25000, 60000 and 58000 B per WalkDigits2752 at 81e76727b.
This leaves 1749503 B before grouping.

Pack the 523 scope groups ten at a time. The largest pack weighs
100528 B before edits. The 53 new packs give 950 files overall.
Canonical imports shrink from 46419 to 5156 B including the new
targets. Allow 12 × 594 B for sections. WQG models 25000 of the
34135 B difference, reserving 9135 B for repairs. At 5.76 s per
launch the 53 packs add 305.28 CPU s before body changes.
Deduct 1008719 for signer changes, 15000 CW3, 380000 OW, 10000 WQB
and 25000 WQG from 1749503 B. The resulting delta is +310784 B,
giving 43746017 B or 10191585 B over. Exclude WU until regrouped.
These estimates require the changed implementations to preserve
their interfaces and the surviving source edits to remain disjoint.

BLOBS is the [signer source directory](OwnerReach2752.md). Use SignerBypass2752.txt from docs/reduction/scripts at 090ff7f46. SRC275 and SRC339 are the src directories at 275c88ebb and 339386afd respectively. Supply tables/EXCLUDED.csv from 339386afd.
