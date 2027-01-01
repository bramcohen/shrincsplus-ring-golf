# S implementation handoff

Baseline main is 1c37db3f2295bb15074ce1b23556db22157264b1.
[Private reach](PrivateReach2752.md) measures the old two-root path.
[Step census](StepCensus2752.md) separates that from the forecast.
No Lean build or kernel result is claimed here.

## Assignments by file

Use [SPorts2752.py](scripts/SPorts2752.py) with python3 -I -B and the
frozen manifest directory. Its stdout is the task TSV, SHA256
`12b3e5e2b2604671ea71c62872173c51a76cea00a6291b48ca436e6f3eb49af2`.
Group by target. Each group owns exactly one src/target.lean, including
all import edits on that file. Read source from src/source.lean at
the recorded ref, except for generated and private inputs. Sbytes is
per module, repeated on every edge. Keep newer main changes.

| First batch | Files | Existing source to integrate | Old private layout B in principal family |
|---|---:|---|---:|
| Profile | 22 | Profile17 and 28, ShrinkProfile and ShrinkExactRows, Compact and CompactEq, DigitCore and SixRow with helpers | 52885498 |
| Width | 230 | 220 generated files, four ShrinkMask helpers and six callers below | 41548308 |
| High | 343 | PairedHigh, ChainCompactHigh, ShrinkHighWords and Uniform2752HeavyBillParts including eight private dependencies | 19158512 |
| Product | 99 | ProductScalarStore2752, scalar blocks and changed consumers from the product ref | 14017676 |
| Small | 52 | Small, ShrinkSmall and ChainBinsPlane modules | 1474364 |
| Reserve Q6 | 4 | PairedLowQ6S3, Q6S6, Q6Prefix and PairedLowSeven | 359106 |

These are disjoint editing scopes. Width consumes Profile. Use matching
profile namespaces across clients and providers. The generated
baseline uses ClosedProfile. The paired trials 2af9b43d8 and
e6368586a consistently substitute Profile in both sets of files.
Check that no competing old definitions remain. In Product,
coordinate with the scalar split owner before editing Cells or Assembly.
Port the actual call sites AssemblyStoreB, AssemblyStoreC and
TopPoint36StoreLP, including qualified references. Check that the
old non-LP consumer stays unreachable. In High include the packed
schedule, Bind, Bundle and Data readers. Do not commit private data.
These family sizes cannot be subtracted from the S forecast.

All six groups have source text for the suppliers or a generator.
No new inequality is assumed. ADD (1243) and RECOVER (56) use
existing source. RECONCILE (49) compares different blobs under a
common name, including 26 base changes that need review only.
GENERATE (198) and GENERATE+EXPORT (22) use the width generator.
Theorem and print counts are lexical markers, including possible
comments. No source has a literal sorry or admit token. A source
without theorem markers may contain definitions or other proofs.
Every check-bridge row is a wiring task with an existing supplier,
with type compatibility still to establish. If a theorem fails to
match, report the exact missing bridge before booking the saving.
Require queue checks through both roots with standard axiom reports.

## Source pins

| Branch under bramcohen/ | Revision | Role |
|---|---|---|
| w2-a5-integrate | cae8a714ff12afbe5e04d2c7ca754b8be88a2c0f | historical caller reference, including SignLogCode2752 |
| astra-w23-shrink | 315d20a4c3fd2e91085b340eaacfafb9e81ff30a | packed replacements and width generators |
| astra-w23-shrink | 7c68225ebe88913eb88fa0e7249563b40dca1496 | profiles, exact banks and scale interfaces |
| astra-w23-shrink | c62a59a2c601966b1edf6add5b43aab7539e0e99 | mask helpers |
| astra-w23-shrink | d4b7c89d3f4d7b9bc30b1717d12f8d30650e8385 | F2 suppliers |
| astra-w23-product | 6263f64d0bab010f015a326d050f72f4b62a9686 | product changes from 9b5586cc3 |

Private inputs have blob IDs only. For generated files use
ShrinkRunChains2752.py on excluded inputs and the mask transcript,
then ShrinkRunWidth2752.py on that output, both under docs/reduction/scripts
at the generator ref. Before edits the sorted manifest of SHA256,
space, stem and LF has SHA256
`449500a52ccddd5f60100049ba70fdb640c768549893cd0ca895c437acf79556`.
Remove .WidthReplay from both namespace and end in each Done file
to export replayQ in PairedLow. Retain the WidthRun file suffixes.

| Uniform2754 caller | Replace PairedLowRunQDone by PairedLowWidthRunQDoneClosed2752 for Q |
|---|---|
| Limited | 11, 12, 13, 14, 15, 18 |
| PairedLowComplete | 7 through 28 inclusive |
| RaisedLedger | 17 |
| Remaining | 7, 8, 9, 10, 28 |
| RetainedLedger | 19, 20, 21 |
| TightLedger | 16 |

## Reproduction checks

Use the [resource ledger](ResourceLedger2752.md) S projection.
In sorted module order record the selected module, ref and source stem
separated by one space in sources.tsv, using the short product ref
6263f64d0 and the literal labels generated and recovered-src.
For each original source write one compact JSON array per line in
headers with module, Git blob, main blob or dash, byte length,
unfiltered column-one import names, count of theorem or lemma words
followed by whitespace, column-one print axioms command count and
count of sorry or admit words. Use LF. Supply graph.tsv, sizes.tsv
and redirects.tsv from the same projection. All inputs are hash pinned.

Every dependency set and individual projected size agrees across
8695 files. The 998 REDIRECT edges include 12 scale edits. A further
nine SCALE substitutions and three DROP deletions consolidate
duplicate imports. There are 38 WIDTH substitutions. The 261 RENAME
edges represent graph aliases for Closed2752. Physically shortening
these imports saves another 2610 B before layout relative to the
53042366 B model. This difference is left uncredited. Recompute
reach, printed axioms, size, CPU and memory after integration.

## Caller name checks

Run [SPortNames2752.py](scripts/SPortNames2752.py) under python3 -I -B
with the SPortReach directory and the original ilean_map.tsv. Include
graph.tsv and place each ADD and RECONCILE input under supplier-blobs
by its Git blob ID. For each old supplier on a REDIRECT row, look for
explicit references from original modules still in S, excluding
replaced sources. Compare the referenced final name component with
declaration spellings on the replacement and its new suppliers.
Include the SearchRows Jn fields and Pl constructors explicitly.

There are 200 distinct old names. The scan covers 189, with 1774
supplier and short-name pairs. The spelling exception is
ChainRimAccepted line 14. Use Fusion.completed34_by_rows.2 instead
of Fusion.completed34.2 when importing ShrinkTrimComplete2752.
The two theorem headers agree apart from the name. Eleven old
suppliers have no reference in this test. The test cannot establish
matching types, namespace resolution, import sufficiency or kernel
acceptance.

At 30de3cd1af9076eb5abd4fcf224280e10971261c the fifteen Rim
suppliers mapped from Closed2752 file names still have ClosedAB,
ClosedBanks or ClosedTables namespace suffixes. All 41 short names
referenced from outside these fifteen match. For integration restore
the original namespaces on these fifteen files, including both
namespace and end, retaining Reduced in DefReducedAtoms. For example
DefOneCore uses abCompact and EndCenter uses centerLiteral. Keep
EndExact78Closed2752 separate, since EndExact78Share2752 explicitly
wraps its ClosedTables declarations. Product trial 06edbfa74 keeps
CellsC and CellsE at the main versions pending the scalar split.
