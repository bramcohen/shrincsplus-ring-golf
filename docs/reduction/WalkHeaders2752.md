# Retained suppliers after the full graph cut

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| 6.1 raw sensitivity | source census | astra-w20 | WalkUnion2752.py non-S and excluded | 0 | +2800228 | 0 incremental timing claimed |
| WH | paper, high | astra-w20 | WalkUnion2752.py WH | 0 | −120000 | 0 |
| WD | source, medium | astra-w20 | WalkUnion2752.py WD | 0 | −70000 | 0 |

These are **supplier** bytes, outside the original two roots.
The first row replaces the old 1818374 B inventory for comparison.
Do not add both estimates. There is no CPU observation here for the
suppliers. Carry the separate numerical time model.

## Scope and omissions

StepCensus2752 at 30266bf13 row 6.1 uses 1818374 B, matching
1451555 + 366819 in LowBillDimensions2752. Those filename families
include unused files and omit transitive dependencies. On the
integrated scope of OwnerCut2752, retain the two roots and add
SourceFinalCheck2752 from 275c88ebb. Count every extra name once
after CW3, OW, PX and WF. The script uses the S ledger where
available and 339386afd before the source pin for other files.
This is a textual estimate pending an integrated build.

| Group | Names | Raw B |
|---|---:|---:|
| Tracked in the four old prefixes | 259 | 824828 |
| Other tracked dependencies | 507 | 1795401 |
| Missing, using tables/EXCLUDED.csv | 10 | 179999 |
| Total | 776 | 2800228 |

The old prefixes are Source, Retain, Uniform2752WalkGuard and
Uniform2752Retain. The ten absent names have no outgoing edges
in this inventory. Their historical sizes provide no validation
or bound on missing prerequisites. Reconcile common modules with
other extra suppliers before summing. Keep the full size of partial
CW3 edits as reserve. WF already removes its 288 files, so add
10000 B for the moved material and take no further WF or PX
credit. Applying WS4 at 140000 B and WH and WD gives 2480228 B,
661854 B above the old inventory before cross-supplier overlap.
This excludes new numerical payloads or redesign costs.

## Header and documentation estimates

Run python3 -I -B docs/reduction/scripts/WalkUnion2752.py on the
same manifests as OwnerCut2752. WH schedules available files in
lexical order, allowing another file in a group only when its
complete initial scope commands match and its final end commands
match those scopes in reverse. Inside the shared prefix use a
fresh section per additional file, reserving 13 B for section
and end. Check cumulative imports and private names separately.
Count no import savings. Skip the mixed CW3 files, LightJoined
and the four WS4 sheet families. At most eight members, 65536
raw B and 64 literal kernel decisions per merged group. Singletons
can exceed these thresholds. They are screening heuristics only.

This yields 622 groups, including 63 merged groups, and removes
154 repeated scopes worth 157977 B after the section allowance.
Reserve 37977 B for splits and lost opportunities. The SHA256 of
one space-separated member list per line is
`0b241fbafe38aa3e1c8fd6d08a4585741a354becb4814dc67eecdbd2f75a6dd2`.
Do not claim launch savings until actual groups are tested.

WD counts standalone documentation blocks starting in column one
without nested comment delimiters. It excludes the mixed and sheet
files. Keep documentation in the development tree. The candidate
submission removes 83665 B across 260 files before a 13665 B
reserve. Check that these are comments, preserve required notices,
and verify unchanged public statements and standard axioms.
