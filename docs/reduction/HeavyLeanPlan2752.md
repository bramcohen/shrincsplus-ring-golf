# H3 module and resource plan

Use [ProjectedLoads](HeavyProjectedLoads2752.md) at 92cc58b4f for the candidate and [GroupMajorant](HeavyGroupMajorant2752.md) at d15b41f5a for the fallback. The full heavy prices are 711.717264 and 712.240241 µG rounded up. The accounting below includes fixed overhead in addition to the earlier per-run scenarios. It is a planning estimate for a future Lean implementation. The offline evaluator supplies counts only.

## Source and fixed work

The inventory at aa5d12e5a contains 592 Heavy Lean modules totaling 1539521 bytes. Traversing direct Heavy imports from HeavyEarlyFinal2752 reaches 121 including itself, totaling 296105 bytes. This smaller cone omits other suppliers such as the book validity proof. For sizing include the whole inventory once, even the donors used by H2m. Remove the overlap when reconciling the verifier manifest. The following are proposed module stems, byte allowances and fixed seconds per pass. Add 2752 to each new stem.

| Module | Responsibility | Bytes | Seconds |
|---|---|---:|---:|
| HeavyBase01 through HeavyBase16 | existing inventory repackaged |1539521 total|12 each|
| HeavyExtend | embedding, visit exclusions and averaging |32768|12|
| HeavyLoadCharge | division-free nine-group comparisons |24576|8|
| HeavyGroupOrder | onSet group order and flag equality |40960|16|
| HeavyProject | projected advance, counts and run_dual |65536|22|
| HeavyColumns | two-step packet bound and merged activations |81920|24|
| HeavyPacked | binomial runs, no-carry rounding and extraction |98304|32|
| HeavySchedule | common prefixes, masks and keyed accumulation |49152|20|
| HeavyEndpoints | terminal price and summed eight-date implication |24576|14|
| HeavyAllowance | large_rows and hH1 substitution |16384|6|

The existing files average 2601 bytes. The new allowances range from about six to 38 such files and are engineering targets. Bundle the inventory in dependency order, initially 37 files per base module. Move imports to the head, close local scopes and check private declaration names before joining. A base bundle of 37 original bodies is at most 189033 bytes since the largest is 5109. Reserve the remaining source headroom for rewrites or additional imports. The proposed 16 bundles replace 592 file entries only after successful repackaging. External dependencies stay in the shared allocation. No raw integer transcripts enter Lean.

## Nine independent leaf checks

Use one closed endpoint inequality per module, with a single evaluation of all eight dates. Each depends on HeavyEndpoints. HeavyAllowance imports their results and HeavyLoadCharge. Use 1024 bytes of module overhead plus 256 per date, or 3072 bytes per leaf. Times below are seconds **per pass** rounded up, including six fixed seconds per leaf. Pairs use 52000 and 19000 packed runs/s. The fallback includes the same fixed budget. Neither rate is a measurement of the new code.

| Leaf stem | Width | Load | Projected runs | Projected seconds | Fallback runs | Fallback seconds |
|---|---:|---:|---:|---:|---:|---:|
| Heavy16Q30 |16|30|3755584|79–204|5476443|112–295|
| Heavy32Q31 |32|31|3551814|75–193|5173598|106–279|
| Heavy16Q33 |16|33|2787875|60–153|4050717|84–220|
| Heavy32Q36 |32|36|2821466|61–155|4102829|85–222|
| Heavy64Q37 |64|37|2215070|49–123|3225612|69–176|
| Heavy16Q39 |16|39|2112118|47–118|3047789|65–167|
| Heavy16Q45 |16|45|2108878|47–117|3040448|65–167|
| Heavy32Q45 |32|45|2115041|47–118|3055008|65–167|
| Heavy64Q45 |64|45|1689154|39–95|2426976|53–134|

Fixed time allowance per pass is 16 × 12 + 154 + 9 × 6 = 400 s, including imports, proofs, launch and export overhead. Treat the clean build and replay as two such passes. For N runs the planned serial time is 800 + 2N/rate, using unrounded leaf times.

| Route | Two-pass seconds rounded up | Minimum runs/s for 4000 s | Worst leaf at 1 KiB/run before overhead |
|---|---:|---:|---:|
| Projected |1691–3238|14474|3.59 GiB|
| Group majorant |2093–4337|21000|5.23 GiB|

Thus the fallback misses the slower scenario once fixed costs are reserved. The projected choice has 762 seconds of headroom in that scenario. At 4200/s both fail. Total planned source is 1539521 + 434176 + 27648 = 2001345 bytes across 34 modules, leaving 661055 bytes against 2600 KiB. Source and time allowances are provisional. No measured fixed overhead, packing performance or process peak is available.

## First decision

After paper clearance, submit the common proofs and a pilot for Heavy16Q30. Measure a phase-one layer, the full leaf and its exported replay separately. Include packet preparation and the terminal comparisons, and verify that common layers really reduce once. Charge any extra fixed costs against the 400 seconds, then recompute the required throughput as N divided by the remaining seconds per pass. Reject or revise the schedule if the projected full pass exceeds 2000 seconds, any process exceeds 10 GiB or bundling exceeds the manifest allowance. If sharing is lost, recalculate the run count from the repeated paths before extrapolating. A successful pilot would still leave the full clean verifier test outstanding.

## If a leaf exhausts memory

Use [heavy_projected.py](scripts/heavy_projected.py) to count the effect of splitting at aligned boundaries. Give each logged layer a unique index. For date 36 take layers 0 through 36. Date 38 inherits the first 24 from 36. Dates 40 and 42 inherit the first 28 from 38. Each odd j inherits the first j−9 from j−1. Append the new layers in the log for that date. The inherited state includes the accumulated loss and the new portion begins before the first date-dependent transition. Thus recomputing inherited layers outside the original module changes neither the endpoint checks nor the charged price. Take the union of the layer indices within a leaf and sum its run counts. Within-leaf sharing still needs implementation and measurement.

For m leaves set the fixed allowance per pass to 346 + 6m seconds and the source estimate to 1539521 + 434176 + 72 × 256 + 1024m bytes. Charge all leaves together before rounding elapsed time up. The memory column is the per-run contribution alone at 1 KiB/run.

| Dates per leaf | m | Runs | Largest leaf | GiB | Bytes | Two passes at 19000/s | Required runs/s |
|---:|---:|---:|---:|---:|---:|---:|---:|
|8|9|23157000|3755584|3.59|2001345|3238 s|14474|
|4|18|25391298|2156049|2.06|2010561|3581 s|16424|
|2|36|29483960|1442858|1.38|2028993|4228 s|20504|
|1|72|39060867|972593|0.93|2065857|5668 s|31965|

For a four-date split sum the two partial endpoint inequalities before applying the extension charge. Applying a separate ceiling to each half can change the price. Try the four-date schedule first if the eight-date peak is too high. At 19000/s smaller leaves would need improved throughput or lower overhead.
