# Pending Lean coverage

The next branch and commit column in [StepCensus](StepCensus2752.md)
records a candidate source for integration or recheck. It advances
no stage. The snapshot uses 3134 remote branch tips with main at
7eb47ddebe. A branch entry identifies source, not a queue receipt
or a build result. FullScope includes parent claims and child
claims, so these are row counts, not independent files or jobs.

| Stage | Evidence at this snapshot | Rows |
|---|---|---:|
| 5 | Exact pending source or pending integration edit | 1225 |
| 5 | Exact main source, recheck still needed | 144 |
| 5 | Heavy family identified without an individual module map | 62 |
| 5 | Resource pilots, outside the Lean backlog | 13 |
| 4 | No mapped Lean source for the row | 1668 |
| 4 | Supporting Lean exists, complete statement unconfirmed | 452 |
| 4 | Audit or assembly charged zero separately | 40 |
| 4 | Resource accounting, outside the Lean backlog | 585 |

The working proof backlog is **2120** rows. The 452 with support
are included until the statement itself is located. For instance,
a conditional theorem assuming book inclusion does not discharge
the separate row proving book inclusion. The 1668 have no module
in the mapping. That does not prove that a renamed theorem exists
nowhere. A branch match alone cannot discharge hypotheses. The
62 family rows rely on the existing stage assessment and require
a declaration audit. Treat these as a separate uncertainty.
Counting every stage 4 row would include 625 further rows with
no incremental Lean allocation. The section 0 assembly still
needs final verification even though its separate allocation is zero.

## Reading the column

* A branch and short commit identify a snapshot containing the
  selected module blob. For several modules take the listed
  branches together. Prefer main for exact matches, then cited
  branches and matching pinned revisions. Of 1369 mapped stage 5
  rows, 1224 require non-main source. One further row has main
  source with pending port edits. The other 144 are rechecks.
* Edits identify changes on the scalar, syntax and port branches.
  The two port integration tips on 7.8.5.5.10.3 are alternatives.
  Family denotes the heavy supplier tip. Neither designation
  certifies that a changed consumer builds.
* None means no complete implementation identified. A support
  reference is a place to start transcription or locate a missing
  interface. Pilot entries under sections 10–12 point to the
  associated implementation to measure. They cannot advance
  resource claims without measurement. Stage 6 and measurement
  rows have a dash in this column.

Run [BranchCoverage2752.py](scripts/BranchCoverage2752.py) under
python3 -I -B on the directory with FullScope mapping, SyntaxReach
all-commands and the two pinned extracts. The tips ledger has
one full commit and refs/heads name per tab-separated line.
The tipindex JSON lines group those branch names without their
prefix by src tree and give the module-to-blob map for selected
stems. Stems comprise the mapped names in stages 4 and 5 and
capitalized names ending in 2752 from stage 4 evidence. The
script checks all mapped row identities and the counts against
the pinned ledgers. It does not claim a search of every declaration.
