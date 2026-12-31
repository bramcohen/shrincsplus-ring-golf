# Sharing signer proofs after the import bypass

Run SignerSpecialize2752.py with the frozen four-field manifest, the
complete --paths output of SignerNames2752.py and the original 117
group file, in that order. For the two measured range modules give
the P-20261230T150400-primary-a5lower2 build directory last. No Lean
source or generated proof data is emitted. All three proposals preserve
the public statements and have zero security charge. Integration and
checking costs of the replacements remain unmeasured.

## One scan proof for both modes

Keep the headers and diagnostics of tip_step, pair_step and pair_any.
Move tip_any into Top2752ScanTip before tip_step, using the identical
32-byte lists_facts result in place of lists_facts_a. Move pair_idx
and its own 64-byte lists_facts_i into Top2752ScanPair after hiMask_small.
Move pair_any just after pair_idx and before pair_step. This allows
the original imports of Tip and Pair to stay unchanged. The remaining
AnyMode and PairIdx modules can re-export through their imports. Keep
the stronger 64-byte bound separate from the 32-byte ones. Recheck
private names and any indirect elaborator dependencies at the new sites.

* tip_any at mode zero gives tip_step. By HT3Matched2752.destination,
  the resulting PC is loc b 159. All other hypotheses and conclusions
  match after the mode substitution. The same substitution converts
  pair_any to pair_step.
* For pair_any use pair_idx at cc = capAt j. The 32-byte list bound
  at j from the existing lists_facts' and capacity_eq hj supplies hc.
  Each old child index strictly below capacity is strictly below twice
  that capacity by natural arithmetic. Keep both slot words and all
  Merkle and memory premises. Use Alias29Sim.SimRun.conseq at equal
  cost to project the PC, Inserted and cost witness. Forget the new
  x8 and two index equalities. The script checks the normalized
  statements including postcondition order and cost.

Count just the replaced proof bodies. Strip comments and whitespace,
apply the complete proposed label and alias substitutions even without
a profitable open, and count no headers, imports or diagnostic lines.
The three bodies yield 8530 + 6744 + 6695 B. Reserve 4096 B for
wrappers and moving declarations. Conditional net 17873 B, 0 s.
Do not additionally count the earlier PairWide bypass here.

## Recover the shorter row trace by projection

SignLogA5Rows2752 proves descendStamped via a private row induction.
SignLogRingReadTrace2752.descendLogged has the identical inputs,
endpoints, descent, two stamped costs and conditional RangeResult,
with one more conjunct DescentLog h d k s u. Destructure its result
once and return the same witnesses without the log. The proof of
descendLogged itself obtains the stamps as the original fields of
the two FixedStamp witnesses, so this needs no new comparison lemma.
Keep descendStamped and its diagnostic, replacing just the private
TracedBoth through descendTrace block and the final proof. Charge
only the private block, 18114 B after the same filters as above.

Import RingReadTrace into A5Rows. The source graph has no path back.
The frozen group order must change. Move eight predecessors including
RingReadTrace, 54115 B from W081 and W082 in current order, to just
before A5Rows within the sequence at W063. Split at the splice and
keep the previous suffix after it. Check the final grouped order,
scope prefix charges, private visibility and RSS. Reserve 4096 B for
that change and the wrapper. Conditional net 14018 B, 0 s. Neither
clearTraced nor the independently used RingTwinDescend is removed.

## One range induction with two capacities

SignLowerRange and SignLogHeapRange2752 have identical pointer
recurrences. The capacities differ. The log version increases the
two early ht0 capacities. Use the following common envelope for both.

| Half-open interval | Maximum per index | Cumulative at right end |
|---|---:|---:|
| [0,8) | 11800 | 94400 |
| [8,32) | 1250 | 124400 |
| [32,128) | 350 | 158000 |
| [128,512) | 105 | 198320 |
| [512,1984) | 9 | 211568 |

For either schedule prove the elementary cap and positivity facts
separately. Pass the actual lists function, capacity, initial value
and successor equation to one common range theorem. The four steps
add 32, 32, 4 and 4 times capacity. The bound at j+1 controls every
intermediate unsigned sum because all increments are nonnegative.
Induction gives the start pointer plus 72 times the cumulative
capacity, with no wraparound and alignment modulo eight. The endpoint
is at most 16019328, leaving 557184 B below 0xfcf000. At a nonroot
index below count, positivity gives the strict first limit comparison.
Both endpoints fit 32 bits. Instantiate list_step, list_span and room
without identifying the two schedules. The script checks all six
capacity arms through index 1983 and compares the pointer definitions.

For identical input blobs, the shared service logged 30.43 user and
5.69 system s for SignLowerRange, 31.43 user and 5.67 system s for
SignLogHeapRange2752. No part of system time is credited. A scenario
where half of the smaller user time is common would save 15.21 CPU s
rounded down. Reserve 2048 B additional source for wrappers and the
generic interface. This is a pilot target only. Compare the two
instantiations together with the common proof against both old proofs
under the same build conditions. If the time is mostly in the two
schedule-specific proofs, the estimate fails.

## Narrow scan loop

In Top2752ScanLoopB the older loop uses Held and LoopOut with a
single capacity per child. The surviving loop in Top2752ScanLoopW
uses HeldW and LoopOutW, including completed prefix bounds. It has
its own pre, keep24, ins, exit and recursion proofs. Leave Ch, runB,
mu, unitB, frame_ne, node_keep24, capAt_le, step_cur_eq, both visit
facts, the moreB equations and askB_eq where they are. Remove lines
53–62, 71–88, 115–123, 127–176 and 223–419 at the pinned blob.
These are the original Held and LoopOut, their private-to-this-route
uses and the narrower loop recursion. The retained file and 63
downstream modules in the manifest have no remaining lexical use of
those types, claims or top-level loop entry names. Inspect the
overloaded projection names against the actual elaborated types.
Remove the associated obsolete diagnostic references together with
their declarations only. No diagnostic bytes credited. At 11488 B
after name and spacing exclusions and a 2048 B allowance, price
9440 B, 0 μG and 0 CPU s.

## Additional terminal proof screen

Run SignerResidual2752.py with the same manifest, the full output
of SignerTerminal2752.py and the --paths output of SignerNames2752.py.
Use one source per manifest module. A different revision of that same
module may use a declaration this version omits. This screen requires
the chosen projection at integration. Other modules on the three
existing guard pins still contribute 22908 distinct additional blobs.
Ignore standalone non-nested block comments in manifest files.
Keep files with remaining block delimiters as reference data only.
Exclude all earlier 164 terminal candidates before counting, and
protect the specialization files, four roots, cited modules and
the 69 surviving files exclusive to RetainedIssue (289548 B being
reviewed separately). The LoopB cut above is independent.

| Round | New candidates | Compact B |
|---|---:|---:|
| 1 | 153 | 72557 |
| 2 | 26 | 15111 |
| 3 | 13 | 14184 |
| 4 | 5 | 3074 |
| 5 | 1 | 1711 |

For example walk_from becomes unnecessary in the selected source.
Only after dropping it does walk_all become a candidate, then
Inv.run_cont. Keep every downstream member of a dependency chain
if a client returns. Count no whitespace or diagnostics and apply
the proposed name substitutions first. Use half of 106637 B rounded
down, 53318 B, 0 μG and 0 CPU s. Both rows are high risk. Verify
references against the final integrated graph and rebuild before
crediting either. No timing improvement is assumed.

## Local hypothesis names

Run SignerBinders2752.py with manifest.tsv, the terminal report,
the --paths names report and the residual report from the scripts
above. Pass --paths for a lexical list. For a separate S run append
--security PROJECTION REPORT, using the complete --list output
from W23's ResidualProof2752.py at b8ee8499f as REPORT.

Only change internal tactic binders. A valid renaming must take the
binder and precisely its bound occurrences to an identifier fresh
for that proof, with no capture. This preserves the elaborated proof
up to bound variable names when name resolution and tactic behavior
are unchanged. Require an elaboration check. The script only prices
possible sites. It uses top-level proof lines with two spaces of
indentation, a single detected binding site and at least one further
occurrence. Omit qualified suffixes, public signature tokens, selected
keywords, explicit named arguments and previously priced declaration
names. Candidate labels use unused letters in the entire module
followed by unused two-character q names. Assign the shortest labels
to the highest counts capped at eight. Scope, shadowing, names
generated by tactics, imported symbols and term quotations all need
manual or elaborator resolution. Do not replace text blindly.

| Scope | Detected names | Files | B | B after omitting 100 largest files | Half of tail |
|---|---:|---:|---:|---:|---:|
| Signer after prior theorem deletions | 15597 | 1655 | 133261 | 100276 | 50138 |
| S residual | 1275 | 453 | 10175 | 3802 | 1901 |

Signer excludes the bypass list, both theorem deletion lists, scan
specializations, LoopB and the range pair. Reprice for further supplier
changes. The S sample at cae8a714ff excludes all redirected files,
every file containing a ResidualProof candidate, selected major
families, lengths different from the frozen manifest and recognized
declaration components in the sample. Price both at 0 μG and 0 CPU s
with high risk. These proposals are for the submission copy only.
Keep the readable development sources.
