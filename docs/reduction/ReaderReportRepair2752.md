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
