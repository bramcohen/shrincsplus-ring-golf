# Front and transport after ordered supplier replay

Use 92cc77e0c for the supplier overlay and SheetCosts2752 for the
35,357,969 B conditional baseline. No additional allowance is removed
for import trimming, proof simplification, decoder sharing with images
or the 970 KB literal cache difference.

| Supplier | Debited B | Replacement B | Change B |
|---|---:|---:|---:|
| BinsData 0 through 33 and reader | 270961 | 126074 | −144887 |
| MinimalTable 0 through 6 and helper | 299585 | 16332 | −283253 |
| AggData 0 through 6 and helper | 167832 | 11995 | −155837 |
| Decoder shared by bins and transport | 0 | 2197 | +2197 |
| N and G together against c1bcd2d81 | 65286 | 25803 | −39483 |
| Total | 803664 | 182401 | −621263 |

Stage 1 moves from 989498 to 407718 B with the decoder entirely
charged there. The three front rows are disjoint from the 330515 B
substitution for RetainedFrontAgg and the three menu families.
See AggregateReplay2752, MinimalReplay2752, BinDifferences2752 and
TransportPair2752 for the equations, bounds and tests. Keep both
transport modules in the price even if future wiring removes an edge.

| CachedRows choice | Route B | Excess over 32 MiB |
|---|---:|---:|
| 4154bdc79 at 156301 B | 34736706 | 1182274 |
| 2e65da081 at 58640 B | 34639045 | 1084613 |
| d1d43930d at 41655 B | 34622060 | 1067628 |

These alternatives all retain the planned evaluator substitutions.
No successful build or integrated closure size follows from the
arithmetic. A replacement also needs the actual consumer to import
the chosen supplier and pass the original checks.

## Reproduction

Run python3 -I -B docs/reduction/scripts/FrontReplayPrice2752.py.
Append DIR REPORT and a path to IssuedRoots2752.py for the frozen
inventory checks. The source audit follows explicit import edges
from RetainedFrontWalk through FrontGaps and BinsLookup to all bin
modules. Their reader reaches AggLookup by BinsTab and BinsPack.
Each AggData imports the helper which imports MinimalLookup and thus
all seven minimal tables. RatesCheck reaches G and then N. All paths
are in the indicated overlay. These are local consumer checks, with
no claim about a final Security closure.

The script compares the text of 400 original theorems and proofs
against 027fe2d842, allowing boundary whitespace and added axiom
reports. There are 340 bin checks, 14 minimal and aggregate checks,
and 46 transport checks. sharedTabs_eq is new. The measurement
includes all 401 print commands. The extra image and alphabet audits
on this stack are outside these suppliers and have no credit here.
