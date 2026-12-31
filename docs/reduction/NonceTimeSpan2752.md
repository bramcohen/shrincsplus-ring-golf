# Product-weighted scheduling test on WF364

| ID | Stage | Owner | Risk | Evidence | Δ μG | Δ B | Δ CPU s |
|---|---:|---|---|---|---:|---:|---:|
| W22.T20 | 2 | astra-w22 | high | isolate nine long proofs on WF364 | 0 | +16000 | +103.40 |

This trades worker seconds for possible wall savings. Retain
WF364's sharding and memory conditions. Do not add a wall saving
to the TR14 CPU accounts. A full weighted schedule remains open.

## Reproduction and prices

Run `python3 -I -B docs/reduction/scripts/NonceTimeSpan2752.py JOBS MANIFEST BUILDS --shard WT_SCRIPTS add.tsv ProductTimes.tsv Fresh.364.tsv`.
Use the WholeTime scripts from e05ab6760, WholeFresh reports at
0e1231541 and NonceTimeRank product evidence. Keep all hashes
fixed. All 589 retained Product observations have names on this
schedule, disjoint from all 10380 residual names.

Use TR14 or its flat variant for the residuals. The code charges
9.40 per launch. For PC price shared modules at 8930.18, data
and definitions 1974.12, guard 3199.815, remaining Steps
1704.795 + 5372.37 + 6270.80. Distribute each subtotal across
its old names in proportion to observed CPU. The weights sum
to 27452.08. In NonceTimeDonors I incorrectly described the
10% guard saving as the remaining cost. PC at 0b121828e keeps
90%, corrected here and in that note. All totals using PC
already used 30452.08 including 3000 adapters.

Leave adapters, H221, low bill and verifier batch unplaced,
with their dependency vertices retained. This excludes
24211.115204 CPU seconds on C56. Assigning all of a split
table's work to its old vertex is also a sensitivity. PC
replaces original checks, so the graph and distribution must
be refreshed on actual code. This is a test for bottlenecks.

## Cut and scheduling rule

In each ordered group isolate every shared Product name costing
at least 200 CPU seconds. These are FullLowShape1 through 5 and
ScalarCells A, B, D and E. Keep maximal consecutive runs between
them intact. Recompute all edges from the module graph. Each new
group belongs to one old group and spans an interval of its
order. A cycle between old groups was impossible. A cycle inside
a group would require a backward edge. The script verifies the
strict order for all external edges. Give every piece its old
group's whole projected peak. Reserve 16000 B for additional
headers and scope boundaries. Recheck peaks after splitting.

At each completion fill up to two CPUs, selecting a ready job
of largest remaining weighted path among those fitting in the
20.875 GiB active budget. Break ties by original group then
subgroup order. Span means maximum weighted path, idle means
twice elapsed less CPU. All figures below in seconds.

| Residual model | Launches | CPU | Span | Elapsed | Idle |
|---|---:|---:|---:|---:|---:|
| TR14 | 364 | 48106.22 | 22229.12 | 27146.21 | 6186.19 |
| TR14 | 375 | 48209.62 | 19247.84 | 26388.95 | 4568.28 |
| Flat | 364 | 39851.48 | 17667.25 | 22434.00 | 5016.52 |
| Flat | 375 | 39954.88 | 14744.35 | 21715.16 | 3475.43 |

The change saves 757.26 or 718.84 wall seconds here, despite
11 new launches. In TR14 the projection for B269 alone is
3340.00 before splitting. After splitting the longest single
job costs 1809.30. The old 95.07% proxy for the full graph
cannot simply be substituted for the 88.61% or 91.34% modeled
here. The omitted jobs could fill idle intervals or extend the
critical path. Measure the full schedule before taking credit.
