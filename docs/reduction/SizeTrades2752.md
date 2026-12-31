# Source-size trades after window bundling

Use ResourceLedger and BundlePlan at eaff77f72. S is 53,042,366 B,
then 52,504,112 B after the G0 import and wrapper change. The gate
is 33,554,432 B. The ten conservative scenarios below save **8,203,072 B**
together, leaving **10,746,608 B over** before new suppliers, forced
splits or packaging. They preserve the mathematical charges if the
same checks and results are obtained. They are proposals, with no Lean
size, replay, time or peak certification. The zero prices have no finite
bytes per μG ratio.

## Where S goes

G9.8 accounts for 18,447,639 B, G1 for 13,809,798 B, G9.3 for
7,494,016 B, G9.5 for 3,934,162 B, G9.4 for 3,067,407 B and G9.7
for 2,451,802 B. In G9.8 the Alias prefix alone accounts for
8,292,737 B under the ledger exclusion order. Separate the other
Product prefix (1,626,564 B) from G1. Within G1, cells and guard
bundles together take 9,627,246 B and FullLow with EBank 1,845,398 B.
The largest file is EndExact78Closed at 1,917,126 B. Size alone
makes a strategy limited to the six largest files insufficient.

## Trade flags

Each saving excludes local imports. All allowances below are bytes.
Keep all required axiom reports.

| Group | Change | μG | Estimated saved B | Sizing basis |
|---|---|---:|---:|---|
| G1.1/2 | Share step proof combinators | 0 | 1803139 | 3104323 less 24 per leaf and 150000 for adapters |
| G1.1 | Indexed rawRad banks | 0 | 1406363 | 2863231 less 1161476, four per entry and 100000 |
| G0 | Remove standalone narrative blocks from submission copy | 0 | 1200000 | 1601611 lexical bytes with 401611 held back |
| G9.8 | Share Eval and CachedRows long constants | 0 | 1192231 | 1797779 less 515548 and 90000 |
| G1.6 | Rebuild FullLow trees | 0 | 653039 | 1106368 less 337855, 20474 tags and 95000 |
| G9.3 | Compact EndExact78 coefficients | 0 | 640097 | 1839577 less 1154480 and 45000 |
| G0 | Shorten repeated namespace scopes in bundles | 0 | 500000 | 1097139 scope line bytes before exclusions |
| G9.3 | Compact FusionEarly34Data | 0 | 409411 | 1260099 less 795688 and 55000 |
| G9.3 | Compact EndIntervalFresh28 | 0 | 218553 | 677137 less 428584 and 30000 |
| G1.6 | Rebuild EBank edges | 0 | 180239 | 595403 less 380164 and 35000 |

For the scope scenario exclude FullLow entirely and use only common
outer prefixes within an existing group. Close each local section and
suffix namespace in order, with the common prefix still open. Check
relative name resolution, attributes, private names and parser scope.
No open, option or group-edge savings are credited. For comments keep
licenses, required documentation and tool directives. Inspect the actual
syntax before removing any block. The lexical count is a screening proxy.

For steps, 47,966 private one-line checks in 524 files account for the
measured numerator. Encode the partition by start, stride and clipped
last endpoint. Prove once that adjacent checks compose, by splitting
the range at their common endpoint and inducting over the cuts. For
navigation equalities use the two child projections and tree extensionality
at each bit. Supply anonymous leaf proofs in expected type positions,
retaining the old kernel checks. Keep intermediate lemmas at coarse cuts
to bound heartbeats. No credit for deleted lists of named references.
This is a source proposal only. C already records 89,206 and 22,036
seconds in G1.1 and G1.2. Batching can worsen memory.

For rawRad retain ordered explicit (j,k,m) keys and old default zero.
Only 628 of 48,848 literal occurrences repeat locally, so deduplication
alone is poor. Verify the three byte-sized indices fit, store each
with its value, and split by j. Build the old radLeaf order by lookup.
Retain the existing checks on the resulting bank. For FullLow store
the six trees in preorder with one constructor tag per node. A branch
consumes one split key and two recursive parses, a leaf consumes four
fields. The 10,234 branches and 10,240 leaves give exactly 51,194
numbers. Induction on the tree with arbitrary suffix proves the parse
returns that tree and suffix. Preserve the original buildShapeLowBank.
For EBank keep the 234 rank groups and split the 5,138 edges at their
old boundaries. For Alias give each distinct magnitude one definition
before both users, retaining sign and type at each use site. Sharing
alone without packing saves about 884404 B after the same 90000 allowance.
This fallback is an alternative to the Alias row above.

For the three Rim rows keep all signs, exponents, row boundaries and
scales. Generate only the unsigned magnitudes. In particular preserve
EndExact78's existing power factors. Rounding candidate78 upwards on
the strength of crossTest is unsafe because downstream results also
use exact numerator equalities. If a direct recurrence for the same
numbers is available, replace the compact stream by it and keep the
same checks. Even eliminating all three packed streams could save at
most another 2,378,752 B before producer costs.

## Reproduction and boundaries

Run python3 -I -B docs/reduction/scripts/SizeTrades2752.py with the
S sizes.tsv path as its argument. Output SHA256 with LF is
13599276d3a17a65114353d386e7edb924032f30441ef403a27e3e08c1ae6723.
The script checks the input hash. It samples 8,379 tracked modules
totaling 50,028,639 B by name and exact byte length in the listed
Git revisions. This does not guarantee blob identity. Unmatched and
private modules receive no estimated savings. The script counts
standalone nonnested blocks and removes import lines before costing
bodies. It checks a lossless Python round trip of each numeric stream,
with a two-byte big-endian byte length and shortest unsigned magnitude,
then printable base85. Four bytes give five characters. The last
partial block needs its actual length. A Lean producer would decode
bounded chunks into ordinary data and retain the independent kernel
checks. No external file or trusted decoder in the submission. The
round trip tests payload only, excluding Lean syntax and reconstruction
covered by the stated allowances. Recheck each flag separately before
booking credit.

## Coarser alternatives outside S

* G2.1 drop the endpoint 20 refinement as in HeavyTrades at d16ed5760.
  Three ticks cost 0.0000028611 μG and remove an estimated 268230 B
  in the projected supplier. Keep the stated split and charge once.
* G6 use nine significand bits on the shared late route as in
  LowBillTrades at 4cc52ca34. Reserve 9 μG for about 162077 B of
  payload, assuming exponent fit and renewed weighted comparisons.
* G5 use the strict binary profile instead of the selected bands.
  The same note estimates 47 μG for just 15000 B. Rank this last.
  The G5 and G6 changes share one conditional balance, and neither
  is an increment to global security margin.

In LowBillGates at 4cc52ca34 the separate G4–6 stress inventory totals
40,529,261 B and 75,687 s, exceeding those targets by 35,810,669 B
and 69,487 s. The dense walk model supplies 64,453 s of that time.
Do not add this inventory to S. A new closure and cost run after
integration is required even if all ten S changes succeed.
