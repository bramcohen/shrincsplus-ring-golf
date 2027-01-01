# Shared headers and parallel proof files

[ProofBudget](ProofBudget2752.md) screened exact statements. Here we
allow differing statements and inspect repeated file setup separately.
Across existing hand source, grouping by family alone suggests 936,599 B
of header savings. A concrete traversal respecting scanned dependencies
leaves **713,060 B** from 2,335 repeated headers in 955 groups. No credit
for this experiment is included in the gate forecast.

| Family | Scheduled header B | Duplicate import B | Similar tactic B |
|---|---:|---:|---:|
| SignLog | 108629 | 25180 | 32112 |
| FinalP | 26444 | 5801 | 33053 |
| OrdinaryHistory | 72055 | 1328 | 2011 |
| LargeFirst | 33205 | 6146 | 0 |
| ChainRepair | 40925 | 5479 | 3441 |
| ChainRadius | 98244 | 7021 | 2717 |
| Top2752 | 2918 | 1034 | 5978 |
| HighSource | 7548 | 1545 | 551 |
| TransportBottom | 40887 | 1344 | 1020 |
| InteriorBand | 9081 | 4692 | 0 |
| All families | 713060 | 86346 | 106576 |

Only column one uses the dependency order. For each ready module,
prefer the lexicographically first matching family and setup if the
current group has fewer than 16 members. Otherwise start with the first
ready name. The graph is the recognized import lines among all 16,027
pinned modules. Every edge goes to an earlier module. Contracting
consecutive intervals therefore preserves acyclicity, since any edge
between distinct groups strictly decreases the group index.

A mechanical trial can share identical leading namespaces, opens,
options and variable declarations. Reserve 20 B for fresh section
delimiters per removed setup. Keep each body's local commands scoped,
match the corresponding closing commands and drop redundant closes.
Compare names, public types, private names, instances and axioms.
The largest candidate starts at SignLogCapChildBankReturn2752 and ends
at SignLogCapChildOwnerAdvance2752. Reject groups with unbalanced
sections, shadowing, changed resolution or resource regressions.
Lexical import recognition can miss multiline commands. Recheck the
actual build graph and peak memory before bundling.

The other columns independently group identical import lines or tactic
bodies with whitespace collapsed and whole numerals replaced in order
of first occurrence. Retain one occurrence per 16, and allow 48 bytes
plus one argument per distinct numeral at each tactic call. As in
ProofBudget, scale individual raw cuts by residual allocation over raw
size. The script column requires proof design. It overlaps direct sharing
and the other columns overlap packing, name reduction and dead pruning.

## Concrete FinalP trial

Use the prefix `Uniform2752FinalPProductStepsR`. Files 7 and 7N have
byte-identical text from the first theorem name through the last proof.
Their section variables differ in the rank fact. Neither body names
the fact or the step lemma. File 8N alone imports 7N and already imports
8, which imports 7. Change the 7N import in 8N to 6N and resolve
`grouped_sectors_le_scaledCst` explicitly in the parent StepsR namespace.
Keep the call to `Narrow.retained_sector_step_le` at line 255 of 8N.
Leave its narrow assumption and conclusion unchanged.

The proof obligation is that the parent grouped theorem can be applied
to the existing arguments at line 287 without a wide Fact instance.
Check the elaborated theorem type first. Section variables can enter
implicitly, so identical source alone cannot establish this. If the
parent theorem requires the wide instance, move the common six proofs
to a shared section with that variable removed and verify independence
there. Never infer the wide fact from the narrow one. Recheck downstream
roots and ensure no fully qualified narrow name was lost. This could
remove 51,032 raw B or 34,367 allocated B if both paths survive pruning.

Replay with `python3 -I -B docs/reduction/scripts/ProofHeaders2752.py DIR`
using the ProofBudget inputs. The output includes leading groups, the
largest ordered group and the 7N allocation. No Lean test is claimed.
