# Recover concurrency by splitting six large tables

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WB360 | graph, high | astra-w20 | WholeBundles2752.py --shard | 0 | +59392 | −1475.80 |
| WB378 | graph, high | astra-w20 | same, larger host reserve | 0 | +59392 | −1306.60 |

Use either instead of the WholeBundles options. CPU deltas
are launch only, versus 517 at 9.40. WB360 saves 3976.20 s
versus 783. Keep all other limitations of WholeBundles2752,
particularly the conditional LC bypass, signer restorations,
ReaderPopulation adapter, missing imports and 599 extra names.
Budget 2048 B per resulting part. Reprice imports and scopes.
No proof timing, memory or submission size certification.

## Why change the split

Let W be total worker time and S the sum of durations of jobs
that cannot run even with the smallest other job in memory.
At least S worker time is idle on two workers. Thus duration
is at least (W+S)/2 and utilization at most W/(W+S).
With WB364 weights W=18091 and S=1120 from eight singletons.
Even ideal scheduling cannot exceed 94.18% on these proxies.
This upper bound is specific to the chosen work and RSS model.

## Exact boundaries

Run WholeBundles2752.py with the same arguments plus --shard.
Use the following zero-based exclusive ends at 315d20a4c.
For each original vertex take its dependencies on every part,
put a dependency on part zero in later auxiliary parts, and
make the final part depend on all earlier parts. All original
users still import the final part. This replaces one vertex by
an acyclic group, hence introduces no cycle.

| Module suffix | Pieces | Ends or contents |
|---|---:|---|
| EndExact78Closed2752 | 8 | rows 6,13,20,28,36,46,60,79 |
| FusionEarly34DataClosed2752 | 5 | private rows 52,115,179,240,280 |
| EndIntervalFresh28 | 3 | private rows 88,176,232 |
| Alias29CachedRows | 5 | tab declaration pairs 4,8,12,17,41 |
| FinalPProductFullLowDefs | 5 | shapes 0–2, shape 3, left of 4, right of 4, assembly and 5 |
| FinalPProductEBankDefs | 3 | arms 114,201,234 |

* Concatenate the eight lists of whole rows in order. List
  recursion preserves every position. Retain crossTest and its
  proof. For both grid modules export the displaced row constants
  and leave the grid expression and name resolution intact.
* Keep fromMark, fromGrid and branch with the first tab group.
  The tab proofs use their own table with these common helpers.
  Keep known and validRows in the final part.
* Bind the two child expressions of kt4 to fresh names. Rebuild
  kt4 in the final part using its original root and these two
  children. Unfolding restores exactly the original tree. Move
  lowBank4 with the root and leave all checks intact. The script
  counts the root and small wrapper at their initial positions,
  with the 2048 B per-part reserve for moving them and headers.
* For sharedRawRankGroup make three functions returning the
  original list on their own keys and [] otherwise. Concatenate
  their answers at the same key. In the original 234 literal
  cases keys are distinct. Thus at most one summand is nonempty.
  On a match, nil_append and append_nil return the original arm.
  On a miss, all are empty. Preserve sharedRankGroupLeaf and all
  consumer checks. This proof uses no assumption on the values.

Keep the existing materialization and proof obligations in each
case. No new metaprogramming is required. Repeat the layout on
any regenerated tables. Check re-export cost before adopting.

## Model results

| Scenario | Slot GiB | Max single GiB | Active peak GiB | Forced solo | Utilization weighted | Equal time |
|---|---:|---:|---:|---:|---:|---:|
| WB360 | 10.4375 | 11.681 | 20.87391 | 0 | 96.09% | 98.90% |
| WB378 | 10.25 | 11.681 | 20.49913 | 1 | 95.14% | 98.44% |

WB360 has 12075 members in 360 bundles, 4968 external bundle
edges, at most 72 members per bundle and 288183 raw B at most.
Its two oversize bundles are B195 and B212, Cell6_16Defs
and Cell6_16Data. Pair them only under the memory admission
rule. No forced solo means only that the smallest partner
fits. Weighted work is 18111 and makespan 9424, versus 9518
for WB378. Times here are abstract weights. The old TR6 and
TR7 totals at 360 launches are 68104.29 and 79430.39 CPU s
before new work. At 95% utilization TR6 leaves only 295.71 s,
while TR7 still fails. Neither utilization proxy establishes a
real schedule. In particular importing large prefix constants
may leave more live memory than the additive screen assumes.

Weighted schedule digests in table order

    2ee62543f95207bcb1afd7a3072aaba83ce05fc2d78730e775d334b31ff0ec24
    70f24885e583dab1d5f64ac95dcdb0ccc95bb2db8e7a9596ab1db6e93a5517b9
