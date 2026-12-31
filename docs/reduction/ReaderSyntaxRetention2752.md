# Preserve syntax during pruning

The second control at 8b728652e4 failed on 23 uses of suggestTables
and on the 21 shrincs_block commands in Alias29Blocks. The validation
tree contains 514 shrincs_block commands across 118 files. An expansion
can refer only to generated declarations, giving no reference edge
back to the elaborator that parses the source. In the raw pruning
report the rule at Alias29Host line 105 is dead. Alias29RvTactic,
including the command at line 103, is marked empty. Both losses occur
before the fixup or text compression pass.

## Retention checks

Use the 10,195 inputs of the preceding control and the same list of
10,170 byte-matched ileans. The remaining files use fallback references.
The syntax detector masks strings and comments and checks command words.
It conservatively keeps a candidate on a lexer error. Keep all top-level
declarations and module-level references in a syntax provider. Preserve
its direct module names even when a dependency only forwards imports.
Exclude the provider from rewriting and textual compression.

Local notation needs narrower treatment. Root the declarations whose
ranges contain local notation and retain the file. Retaining every
unrelated proof and report in the file also kept the dependencies of
localQuote1 and checked1 in Uniform2752LocalFourChecked. That broader
experiment cost 519,221,322 minified bytes including supplemental files.
In the smaller run, compare all 742 original local notation lines in
305 files, in order, across the three post-source stages. Separately
compare the complete bytes of 27 other providers. All comparisons pass.
The guards preserve all five report requests from ReaderReportRepair2752.

Keep include and omit commands ending in `in` attached to the
declaration that follows them during deletion. The queue also reported
a stale Pair namespace in Alias29PortCostSound. Remove Pair from
`open Shp Pair` only in that file when Alias29PortPairUse is gone,
Ky is the sole surviving declaration and no later Pair token occurs.

| Unpackaged inventory | Earlier B | Revised B | Added files |
|---|---:|---:|---:|
| Repository sources | 27112439 | 28126393 | 431 |
| Supplemental sources | 110984738 | 113753914 | 7 |
| Total | 138097177 | 141880307 | 438 |

The revised validation commit ee5ab7ecc405a70a251e8fdeda3c1260fb94613e
includes the unchanged SignPackSplit file outside this inventory and
removes 41 trailing newline bytes in eight files. Its 6,025 Lean sources
total 28,138,052 bytes. The changed-file scan passed. This is a text
audit pending Lean validation. The private three-tool patch has SHA256
`c01e6edf52a1803e7bd36fb65d059a71f459749874d093f171d59f6674a305c7`.
W21.118 claims no time or price savings.
