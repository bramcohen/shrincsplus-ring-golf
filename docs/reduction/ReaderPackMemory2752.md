# Preserving split boundaries in Pack41

W21.212, stage 2, astra-w21. The current first-fit planner can
keep every sibling check in a different helper, but that selection
exceeds 1000 entries. A sibling cap of three fits in both inventories.
It allows multiple checks in a single process and cannot certify the
peak. The cap is per parent and several parents can share a helper.

| Placement | Low21 entries | Low28 entries |
|---|---:|---:|
| Existing plan | 966 | 969 |
| Singleton for each exact member over 11 GiB | 1029 | 1025 |
| Singleton for each check from a high parent | 1550 | 1741 |
| Distinct helper per sibling, other parents allowed | 1083 | 1084 |
| At most two checks per parent per helper | 1019 | 1019 |
| At most three | 994 | 994 |
| At most four | 984 | 985 |
| Distinct siblings plus singleton for every exact high member | 1146 | 1140 |

Rows count all helpers plus the directory, claim and Solution. Low21
uses bb78665fdc and low28 additionally selects 16B7 through 21B7 and
17B8 from 428f9632b2. Use unminified development sources. These are
counts for this planner, without an optimality claim. Each row is
a separate scenario. The baseline groups up to 39 sibling checks.
There are 591 checks in 21 high families or 780 in 28. Other, older
split families are outside this selection.

## Controls and forecast

Supply --full --peaks with a tab-separated file containing module,
sha256 and peak_B. Repeat observations reduce by maximum. Use a
strict threshold of 11811160064 B. There are two distinct tests.

* --solo-high isolates an exact current source whose maximum exceeds
  the threshold. These are 63 members on low21 and 56 on low28.
* Match the historical unsplit parent by name for row intervals and
  scalar bounds. --parts-per-entry limits how many checks per such
  parent can share a helper. --solo-checks isolates all those checks.
  --solo-bounds isolates only their scalar Bound checks. Parent costs
  are never treated as measured costs of new children.

The placement test runs inside the original first-fit loop. A singleton
gets a fresh sealed bin in the ordinary profile, so its slot remains a
lower bound on later dependent placements. The topological sort still
rejects cycles. No option changes the default plan unless selected.

Pass --forecast with a TSV output path and --merge-bytes with a
nonnegative integer allowance. For each entry take the maximum of the
source-matched member peaks and the existing 10 GiB allocation for
each unmeasured member. Add the specified allowance once for a merged
entry and zero for a singleton. The table exposes measured count,
unmeasured count, largest measured member, measured maximum, member
screen, allowance and sum separately. A measured maximum of zero
indicates no observed member. Source matches do not establish identical
import environments. This is a planning estimate, with no measured
claim about merged peaks or comparator replay.

The measurement snapshot uses the Pack41 member hashes, the observed
values in mem41-members.tsv, all matching int3m/n process logs including
aborts and recorded low-family peaks matching the m/n or sheet1 trace
at withdrawal. The 1370-row TSV has SHA256
`5dc70b983c75569e284cf5551e5eb2cff6c44807b91907f9bef4fa2ffe61c032`.
Of those rows 1349 match low21, 1342 match low28. With zero allowance
as a reference, the original and three-check plans each have seven
helpers above 11 GiB for low21 and five for low28. On low21 the
three-check plan has 105 fully measured helpers, five partially
measured and 881 with no measurements. Do not infer safe concurrency
from a zero allowance. Charge no forecast savings.

## Keeping the three scalar checks apart

With a cap of three alone, Q6Prefix can recombine completely. Adding
--solo-bounds gives 998 entries for both inventories. Every high parent
now spans at least three helpers. These 46 helpers with checks still
contain up to 33 selected checks on low21 or 42 on low28 because
different parents share them. This weaker separation fits the entry
gate but requires a packed peak measurement.

```sh
python3 -I -B generators/ReaderPack41.py packed "$extra" --full \
  --peaks peak.tsv --parts-per-entry 3 --solo-bounds \
  --forecast forecast.tsv --merge-bytes "$allowance" --index index.json
```

For low21 this produced 995 helpers and 408847543 raw bytes, up 2248
raw bytes from the original development tree. Digest under the
ReaderPackPilot2752 convention
`e87ecb0c5580906a878fc74dc6d80feda582a90bc84f16410eec0d0c253d05fa`.
A test input of 1073741824 allowance bytes produced 11 entries above
11 GiB and a maximum of 17377607680 B. This exercises the arithmetic
without calibrating a merge allowance. All 995 rows passed an
independent check of the addition and singleton exclusion.

| Row | Evidence | Stage | Owner | Risk | Source | μG | Bytes | Seconds |
|---|---|---|---|---|---|---:|---:|---:|
| W21.212 | Three checks per parent and solo scalars, 998 entries, raw test delta only | 2 | astra-w21 | high | ReaderPackMemory2752.md | 0 | +2248 | 0 |

## Temporary 2 GiB allowance

Revision 956c9def10 used 2147483648 merge bytes before W17.PK9.
A singleton gets no allowance. The default source tree and index were
regenerated byte for byte and the 963 default forecast rows matched
an independent recomputation.

| Tree | Placement | Helpers | Merged | Above 11 GiB | Above with zero measurements | Max forecast B |
|---|---|---:|---:|---:|---:|---:|
| Low21 | Default | 963 | 679 | 609 | 593 | 18451349504 |
| Low21 | Cap three, solo bounds | 995 | 707 | 637 | 621 | 18451349504 |
| Low28 | Default | 966 | 682 | 612 | 596 | 17407475712 |
| Low28 | Cap three, solo bounds | 995 | 707 | 637 | 621 | 17407475712 |

Each merged entry with any unmeasured member has at least 12 GiB by
construction. This explains most flags and does not predict a count
of actual failures. W21.212 still records a test scenario only.

## Provisional W17.PK9 allowance

Use 4294967296 B per merged entry and zero per singleton, superseding
the temporary setting. This estimate comes from one complete pair
(B003) and two partial comparisons (B009 and B032). The sample is too
small to establish coverage. Retain 10 GiB for unmeasured members.
A helper with an unmeasured member and at least two members now has
a forecast of at least 14 GiB.

| Tree | Placement | Helpers | Above 10 GiB | Above 11 GiB | Above 16 GiB | Max forecast B |
|---|---|---:|---:|---:|---:|---:|
| Low21 | Default | 963 | 651 | 611 | 3 | 20598833152 |
| Low21 | Cap three, solo bounds | 995 | 679 | 639 | 3 | 20598833152 |
| Low28 | Default | 966 | 654 | 614 | 2 | 19554959360 |
| Low28 | Cap three, solo bounds | 995 | 679 | 639 | 2 | 19554959360 |

No entry forecast exceeds 20 GiB. The largest observed member in the
leading low21 entry is WidthRun17B7Closed2752. On low28 the largest is
Uniform2754Load20Stage1. The pilot has 38 merged helpers, all without
measurements in this snapshot. The generator's default 4 GiB addition
was checked on all 50 pilot rows. The pilot digest remains unchanged.

## Cost of removing forecasts over 16 GiB

With the provisional 4 GiB allowance, every source-matched member
above 12 GiB raises a merged helper above 16 GiB. None of the
individual measured members in this snapshot exceeds 16 GiB. Apply
the same sealed-bin test to the entries below, holding profiles and
order fixed and recomputing placement each time.

| Scenario | Low21 entries | Low28 entries | Remaining helpers above 16 GiB (21 / 28) |
|---|---:|---:|---:|
| Cap three, solo bounds | 998 | 998 | 3 / 2 |
| Also isolate only the largest member of each flagged helper | 1002 | 1001 | 3 / 2 |
| Instead isolate all members above 12 GiB in addition to cap and bounds | 1039 | 1033 | 0 / 0 |
| Default placement plus isolation of all members above 12 GiB | 1007 | 1004 | 0 / 0 |

Low21 entries E284, E674 and E683 initially have leaders WidthRun17B7,
Load18Stage6 and Load20Stage1. Isolating these exposes WidthRun21B7,
Load18Stage8 and Load21Stage3 as the next leaders above the threshold.
The low28 case has just the two Load leaders in each round. There
are 41 and 35 exact members above 12 GiB respectively. These counts
are an experiment with the existing planner. They give no lower bound
for other placements. The case for measuring the three helpers is
stronger than a claim that any one member accounts for their forecast.
