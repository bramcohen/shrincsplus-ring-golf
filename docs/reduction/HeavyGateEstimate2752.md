# Estimates for the heavy proof gates

This is a planning model for census rows 3.6, with the workload measured independently of Lean. None of the estimates constitutes a gate pass. The [gate definition](../Uniform2754GatePlan.md) includes a clean build and kernel replay on two CPUs, with the whole process group limited to 24 GiB. Test both the group and each module. The [measurement plan](HeavyResourceChecks2752.md) identifies the data still to collect.

## Size

For 3.6.1, 3.6.1.1 and 3.6.1.1.2 use 14,466,734 bytes as the provisional incremental inventory under the seven-glob convention in HeavyResourceChecks. This includes both H2m and H3 in the 1,539,521-byte Heavy family. It omits dependencies outside the globs and might include unused modules. The H3 checks themselves need only the 51 cuts if evaluation recomputes all outputs. For a planning allowance of 256 bytes per date for declarations and 1024 per group for wiring, add 156,672 bytes. Group the eight dates in a single theorem per width and load and use projections in consumers. Avoid per-transition source. A single byte for each positive emission would already exceed the whole limit by a factor of 22.

For 3.6.1.2 use the two-root projection reported by the census maintainer at revisions 315d20a4c and 6263f64d0, 53,042,366 bytes before this inventory is reconciled. With overlap x and all other changes set to zero the estimate is 67,665,772 − x bytes. For x between zero and the full donor inventory the excess over 33,554,432 ranges from 19,644,606 to 34,111,340 bytes. This is a conditional sizing scenario. It says nothing about reachability after changing the proof. At 846 donor entries plus 51 group files even the isolated plan leaves only 103 of 1000 entries before directories. Pack small proofs separately from memory-heavy calculations.

## Work per H3 certificate

[HeavyDateCosts2752.csv](HeavyDateCosts2752.csv) gives width, load, date, cutoff, emissions without sharing, 24 times the amortized count and three conditional times in seconds. The factor 24 clears all sharing denominators. An emission is a call with positive rate after pair eligibility and before destination rounding in the optional integer column experiment of [HeavyPenultimate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/aa5d12e5a/docs/reduction/HeavyPenultimate2752.md). It excludes rank lookups, preparation of the packet columns and terminal pricing.

For each width and load the replay logs 120 layers. Read dates in increasing order, taking layers 0…36 for date 36, 24…38 for 38, 28 through the date for 40 and 42, and the last ten layers for each odd date. As a check, the segment lengths are 37,10,15,10,13,10,15,10. Recover every date's complete path as follows.

* Layers 0…23 are common to all eight dates.
* Layers 24…27 belong to the 36,37 pair or the six remaining dates.
* Thereafter use the even member of a pair through the layer strictly before the even date minus eight. The remaining layers belong to the date alone.

Charge each layer in full on each path for the standalone count. For the shared count divide by the number of paths using it. The CSV columns sum to 1,042,561,498 and 17,798,492,472 respectively. Dividing the latter by 24 gives 741,603,853, saving 28.87% of the standalone work. This sharing requires one computation of the common layers. Separate reductions of a function at eight date arguments need not achieve it.

The shared mean is 1,817,657 emissions per date. The worst is width 16, load 29, date 37 with 3,954,353 amortized and 4,715,664 standalone. The group at width 16 and load 29 is also largest at 19,045,484 emissions. Width 64 and load 45 is smallest at 8,910,039. A 51-group average conceals this factor of 2.14.

## Time scenarios

The [older benchmark](../CHECKLIST.md#L598) concerns different transitions. It reports kernel rates of 19,000 to 52,000 per second and an end-to-end rate of 4200. There is no measured Lean rate for these H3 emissions. Use these three throughputs only as sensitivity tests. A scalar sweep action, a selection test and a packed emission have different costs. Replace each proxy independently after sampling.

| Census row and work represented | 52000/s | 19000/s | 4200/s |
|---|---:|---:|---:|
| 3.6.2.1 sweep dense contractions | 223 s | 610 s | 2758 s |
| 3.6.2.2 front plus selection and transport | 4479 s | 4651 s | 5607 s |
| 3.6.2.3.2 H3 emissions per shared date, mean | 35 s | 96 s | 433 s |
| 3.6.2.3 H3 emissions, all dates | 14262 s | 39032 s | 176572 s |
| 3.6.2 and 3.6.2.4 total modeled serial work | 5.27 h | 12.30 h | 51.37 h |

The sweep model is 12,870 block actions times 30² scalar entries. The early and middle estimate takes 4380 seconds from the cached front estimate and adds 10,134 × (494+3) selection tests and 118,728 transport inequalities, per [selection](https://github.com/bramcohen/shrincsplus-ring-golf/blob/e9265d769/docs/reduction/RetainedSelectionCheck2752.md) and [transport](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1b6c24256/docs/reduction/RetainedTransportCheck2752.md). Missing costs include producing matrices and tariffs, non-split rows, other root dependencies, elaboration when using kernel rates and replay when not included in a measured rate.

For the modeled work alone ideal division by two gives 2.63, 6.15 or 25.69 hours per pass. Two identical passes at ideal utilization give the serial times in the table. To fit H3 alone in two CPU-hours per pass requires 103,001 emissions/s. To fit two passes in two CPU-hours requires 206,002/s. These are diagnostic targets, with no such allowance assigned by the root.

## Peak scenarios

* For 3.6.3.1 the front estimate peaks at 6.6 GB per component. For a sweep contraction retaining eleven dense 30×30 matrices, 1 KiB per entry gives 9.67 MiB of matrix storage. For the largest selection batch of one endpoint, retaining 1126 × 497 results at 1 KiB each would cost 546.51 MiB. These payloads exclude the Lean environment, reduction caches and matrix construction.
* For 3.6.3.2 the logged maxima were 86,864 next states, 14,345 closing keys and 11,164 packet keys. Five layers including checkpoints, four prices per closing key and 72 scalars per packet at 64 bytes each give 79.07 MiB of raw payload. The separate probe's observed maximum RSS was 87,490,560 bytes. A Lean run can retain many intermediate terms that this representation frees.
* For 3.6.3 and 3.6.3.3 model retained reduction data at 1 KiB per emission as a sensitivity point. The largest layer would occupy 0.91 GiB, the largest standalone cell 4.50 GiB and the largest group 18.16 GiB before all other costs. At 2 KiB these double. Two concurrent full groups in the 1 KiB scenario already exceed 24 GiB. A group plus the largest reported front component also exceeds the cap in this scenario. Measure the no-swap peak of the actual group. A failure calls for splitting the calculation and measuring the duplicated work.

## Proposed allocations and verdicts

The census coordinator proposed the following planning targets for both passes combined. Use 10 GiB per active job at concurrency two, leaving 4 GiB for other group costs. No clean Lean measurement is available for the complete supplier.

| Rows | Target KiB | Target serial seconds | Comparison |
|---|---:|---:|---|
| H1 | 600 | 800 | Sweep sources 273951 B before shared dependencies. Dense contraction proxy 446–5516 s twice. |
| H2 | 640 | 1000 | Front sources alone 2362983 B. Cached front estimate alone 4380 s once. |
| H2m | 768 | 1100 | Shared Heavy family fits the pooled H2m and H3 source allowance. Separate timing unresolved. |
| H3 | 2600 | 4000 | Two emission passes at 52000/s cost 28523 s. |
| All | 4608 | 6900 | Snapshot plus H3 wiring 14623406 B exceeds 4718592 B by 9904814 B before overlap corrections. |

The H3 target is 9.804 seconds per date across both passes, about 4.902 seconds per pass. The mean required rate is 370802 emissions/s. This is 7.13 times the optimistic proxy. At 10 GiB the worst group could retain at most 564 bytes per emission even if nothing else needed memory. First sample the 949337-emission layer at width 16, load 29, date 37, turn 33. Measure the same path through the final comparison, then the eight-date group to detect loss of sharing. Track baseline peak, additional peak, retained keys and seconds per million emissions with the queue. Allocate probes separately from any claim about the final gate.

## Reducing the emission count

Fix a source, a retained subset of its marked lanes, a mode and an action. Let a range over the anonymous survivors. The center coordinate increases by one per increment of a. The other destination fields, the rate and the denominator shift stay fixed apart from these exceptions.

1. The final move and a pair action each have only one allowed a.
2. Separate the idle Old case at i=k from Skip when the test depends on i. Here i is a plus the number of surviving marked lanes.
3. For the phase-two packet evaluator handle destination centers up to three separately. Above three the Old price is the Skip price. Start a fresh run at four when present.

This rule uses the exact packet evaluator variant. For the ordinary path each weight before the common shift is a fixed multiplier times choose(anonymous,a). For the packet path above three the variable factor is choose(k,i). The mark update for a fixed nonclosing action depends on the retained marked subset and the source k, so it is constant throughout a run. The closing step has no output marks.

For a run of m numerators uᵢ and common shift d, set B=2^w strictly above every uᵢ+2^d−1 and at least 2^d. Form U as the sum of uᵢ B^i. Adding (2^d−1) times the length-m repunit cannot carry across digits. Shift right by d, then mask each digit to its low w−d bits. The high d bits of each resulting digit came only from the discarded remainder of the next digit. The mask deletes precisely those bits. The resulting digits therefore equal the individual upward roundings, including zero numerators. Prepack the binomial vector and multiply by the common scalar before the bias addition. Choose the width from a proven maximum or check the bound first. Store adjacent destination centers as a vector per remaining key. Add only with a proven bound on total digit mass, or widen before accumulating. Extract the original digits before the next cut. This preserves the original cut decisions and loss charges.

A second integer pass counted a new run at a=0, on any singleton case, on the exceptional full idle case, and for each packet center at most four, counting overlapping reasons once. Positive-rate checks occur before counting. The phase totals were 51504133, 135835988, 136023339 and 77220752. The sum is 400584212 runs for the same 741603853 emissions. The replay still returned 114960882 ticks. This instrument counted candidate runs and evaluated scalar prices. It did not execute packed Lean arithmetic.

At the optimistic proxy even one transition cost per run implies 15407 serial seconds for two passes. The target would require 200293 runs/s. Therefore test packing only if it can also combine common action destinations or avoid repeated reductions. Before paying for 51 groups, compare scalar and packed on the identified worst layer, preserving every output coefficient. If the measured throughput misses the target, seek a coarser certified recurrence. Increasing the cut without rechecking each cap is unsafe given the margin failures documented in HeavyPackedLanes.
