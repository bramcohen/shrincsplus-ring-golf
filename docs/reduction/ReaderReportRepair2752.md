# Repair Product data axiom reports after declaration pruning

W21.97 concerns the intermediate minifier output. This is a
source-level check. It makes no claim that a later packaging
pass retains these report lines.

Take Uniform2752FinalPProductCell17_16Data as a witness.
The original declares roundOffers_Oe17_16. In mtree the
declaration has disappeared but the line

~~~lean
#print axioms roundOffers_Oe17_16
~~~

survives. A report cannot certify a local declaration that
has been removed. In the absence of another binding it
fails name resolution. An unrelated binding would make
the report misleading. The retained receipt0_17_16 also
needs its own report.

For every numbered Product Data module at load q ≥ 9 let
T denote the decimal q and u joined by an underscore.
The retained local theorem names are step_ok_all,
receipt0_T, hOeT and receiptT, where T is replaced by the
tag. In that module drop precisely the report lines for
roundOffers_OeT, cellTableV2_TOf, cellTableV2_T and cellTableT.
Insert the report for receipt0_T after the report for
step_ok_all. Keep all three other reports. The four
remaining report targets are the full retained theorem set,
each once. The four deleted names were all declared locally
in the original. No theorem body, definition or assumption
changes. Preserve namespace and section scope.

Run python3 -I -B docs/reduction/scripts/ReaderReportRepair2752.py
with the minifier directory containing orig and mtree.
Concatenating the 37 pruned source byte strings in filename
order gives SHA-256
2826f13666bdb4d3fb8ba75b62dbd3d81e9de4ce00440b8b113bc87ccb83b665.

| Scope | Files | Input B | Reports out | Reports in | Removed B | Added B | Net B |
|---|---:|---:|---:|---:|---:|---:|---:|
| q ≥ 9 | 37 | 78338 | 148 | 37 | 4765 | 1071 | −3694 |
| W21.88 chosen only | 33 | 69909 | 132 | 33 | 4253 | 956 | −3297 |

Use the first row against the observed intermediate tree
or the second after W21.88, never both. Zero μG and zero
modeled CPU change. Claim no credit if the final pass
already replaces these reports. Loads 6–8 have different
declarations and are outside this check. Revalidate the
rendered files and reports via the queue at integration.

## Packaging decision

The selected report pass drops reports for removed
declarations, keeps reports for retained declarations
and adds none. This supersedes the proposed insertion
above. The retained receipt0_T declaration stays unchanged
without a new report in this packaging pass. This decision
concerns generated package output only.

Relative to the intermediate tree, subtract 4765 B for
37 files or 4253 B for the chosen 33 files, leaving 73573 B
or 65656 B respectively. Because this change belongs to
the central minifier pass, W21.97 is superseded with
zero separate credit in every column. Use a fresh table
after the pass to price the package.

## Rescan of regenerated output

Run python3 -I -B docs/reduction/scripts/ReaderReportRescan2752.py
with the minifier directory containing dead3.json and
the regenerated dtree. In all 37 files at q ≥ 9 the report
list is now exactly step_ok_all, hOeT and receiptT.

Across both source trees, scan single-target report lines
matching the script's identifier pattern in files with
removed declarations. Compare each target against full
removed names or their dotted suffixes from the same
module. There is one candidate at CoverageRun line 158.
The original file has two separate run theorems. Inside
namespace Inline the retained theorem at line 152 precedes
the report and the namespace closes at line 159. The
removed declaration is Alias29.U2752.VerifyCoverage.run,
outside Inline. Deleting by unqualified name alone would
remove a valid report. Keep this line.

This is a lexical check of the generated text, with no
kernel check or estimate change. The W21.97 independent
credit remains zero.

## Reports removed by suffix matching in other modules

The earlier scan restricted attention to files with local deletions.
A comparison from orig to dtree exposes a second failure in files with
no local deletion. On snapshot dead3 SHA-256
96960b74958c11762397813307287bce39482737771453a7bcc9ce65f073eb67,
the fixup log SHA-256 is
f0e4599a0cc828cf1a472f1a2dbf0ea75c20df123ab06fa099c2c74c234724c1.
All five report drops in that log remove valid lines.

| File | Original report lines | Retained local targets | Unrelated removed names end in |
|---|---|---|---|
| Uniform2752ColumnsTargets | 138, 139 | Targets.meanSum, Targets.feeSum | Seam.PhysicalSum.meanSum, Triple.feeSum |
| VerifierPositionCode | 54, 55 | Locate.check1, Locate.check2 | Cover.check1, Cover.check2 |
| VerifierRingCode | 56 | RingDigits.last2 | Images.Check.last2 |

The first two declarations are explicitly retained theorems. The
other three are retained shrincs_block commands. The deleted names
belong to different namespaces. A global difference of short-name
suffix sets misclassifies these reports when the retained declaration
inventory is incomplete. In particular the first file is listed
among those without an exact ilean.

Run `python3 -I -B tools/check_pruned_reports.py DIR` with the snapshot
directory. It compares each staged path with its original, checks
that reports form an ordered subsequence, compares the later stages
verbatim and lists fixup changes to inspect. It also checks for each
of the five reports exactly once at every stage, along with the
corresponding declaration in submission. This is a textual check.
Review collisions in their actual scopes. In particular the fourteen
other matching declaration spellings come from Inline or Site
namespaces with distinct deleted outer declarations.

Across 6264 staged paths the original has 10329 matching reports and
the pruned, minified and packaged trees each have 7324. On this
snapshot the checker exits with status one. The five missing lines
generate fifteen missing stage witnesses across the three outputs.
The updated fixup must be checked on a freshly produced snapshot.
The estimated cost change remains uncredited.

## Controlled rerun on 31 December

The fixup script with SHA256
`239a78e4f4f1f092847d65fdc8fc13b36fca7160ae1b3034442fefd2a63ef8e1`
preserves all five reports. In the rerun, 10,329 original reports
become 7,329 after dead removal. All 7,329 survive minification and
packaging in order. The checker exits successfully. The retained digest
is `e57e630e700ffb8bc38a4ae6d035d898ecd1c7cff30934a968d2eca30d62b03b`.
The new fixup log equals the old log with exactly the five deletions
of report commands removed.

| File under src | Axiom target | Pruned line | Minified line | Packaged line |
|---|---|---:|---:|---:|
| Uniform2752ColumnsTargets.lean | meanSum | 138 | 106 | 107 |
| Uniform2752ColumnsTargets.lean | feeSum | 139 | 107 | 108 |
| VerifierPositionCode.lean | check1 | 54 | 42 | 43 |
| VerifierPositionCode.lean | check2 | 55 | 43 | 44 |
| VerifierRingCode.lean | last2 | 56 | 46 | 47 |

Keep the original fallback ilean inputs fixed. The 46 nonexact paths
use newest-file lookup, and 22 changed between runs. Using the newest
inputs now empties three more modules, Uniform2752FinalPProductScalarCells
A, B and D, with 24 reports. Selecting the latest fallback available
before the original dead3.json timestamp instead reproduces that JSON
byte for byte at SHA256
`96960b74958c11762397813307287bce39482737771453a7bcc9ce65f073eb67`.
Run dead3 on the original sources, then fixup on the pruned copies,
then minify and package. Use the unpackaged minified tree for checking.

| Stage | Previous B | Full matched regeneration B | Five-line control B |
|---|---:|---:|---:|
| Pruned | 160736974 | 160737132 | 160737079 |
| Minified | 158812352 | 158812510 | 158812457 |
| Packaged | 159031592 | 159031750 | 159031697 |

The full matched run differs from the previous tree by a separate
53-byte open command in HonestRetryBound.lean and the five reports.
The control takes just the three regenerated files above into a fresh
copy of the previous tree, preserving the earlier manual edit to
HonestRetryBound.lean. Comparing every line of all 6,264 files at
each stage gives exactly five insertions and no other change. The
increase is 105 bytes. These checks concern text preservation only.
