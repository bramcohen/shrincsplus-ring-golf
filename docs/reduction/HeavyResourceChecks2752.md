# Heavy resource checks at 2,752

Rows 3.6.1–3 of the census. The baseline is 9b5586cc3. This is a measurement plan with component estimates. A pass still requires the assembled root. Use 32 MiB, 10 h elapsed and 24 GiB per module for the census, consistently with [EndToEnd](EndToEnd2752.md). Record CPU and elapsed separately since [CHECKLIST §4.2](../CHECKLIST.md) also tracks 20 thread-hours. These numbers are not interchangeable.

## Source

For planning, read the blob size and path from git ls-tree -rl REV src, restrict to immediate Lean files matching each glob below, and discard paths seen in earlier rows. This requires no Lean invocation. A conflicting path uses the first snapshot only for the estimate.

| Revision | Filename glob | Added files | Bytes | Largest |
|---|---|---:|---:|---:|
| aa5d12e5a | Heavy*2752.lean | 592 | 1539521 | 5109 |
| af03faba0 | Uniform2752LargeSweep*.lean | 83 | 273951 | 12217 |
| 3ebc95883 | Uniform2752RetainedFront*.lean | 55 | 2362983 | 259563 |
| e9265d769 | Uniform2752RetainedSelection*.lean | 24 | 2141842 | 204454 |
| 1b6c24256 | Uniform2752RetainedTransport*.lean | 11 | 9046 | 3952 |
| b24ab5a60 | Uniform2752Retained*.lean | 36 | 6449282 | 5239877 |
| 2c1b0c3c0 | Uniform2752Retained*.lean | 45 | 1690109 | 1446020 |
| Union | | 846 | 14466734 | 5239877 |

The largest file is Uniform2752RetainedArithmeticData.lean. The union includes alternative paths and excludes common dependencies. Neither bound direction follows. The count alone makes packing important if most paths survive. The [size checker](../../tools/build.py) also records 1000 entries including directories and 8 MiB per file.

For the actual gate take the assembled revision's manifest through the build queue. Record paths, byte sizes and the exact root. Reject incomplete accounting if there are absent tables, unknown external modules, conflicting blobs at one path or missing sizes. Let H be paths reached through the heavy supplier and O paths reachable through other consumers. Report separately H minus O and H intersect O. Sum over O plus H minus O to count every path once. Repeat after packing on the final layout including generated source. Compare that sum to 33554432. An inventory of the unassembled donor snapshots cannot substitute for this step.

## Elapsed time

Use the same revision and host profile for the manifest and queued run. Partition reachable modules into sweep, early and middle shared work, final-date work, and other dependencies, assigning shared modules once. Record cold-start and completion timestamps for the entire root, job intervals, CPU, thread setting, cache status and successful exit per module. Compute the union of job intervals for each group for diagnosis. Use the entire root wall interval for the 36000 second comparison. Exclude queue waiting from the checker run. A gap between scheduled jobs inside the run remains elapsed time.

* Sweep has 78 live rows. Track both bracket contractions per row except for the missing lower at endpoint one. Eight endpoints give 78 × 15 = 1170 directed passes, each with eleven blocks, hence 12870 block actions before sharing. Use the actual live cells at the three widths for timing samples, including (16,48) and (32,47).
* [RetainedFrontSieve](RetainedFrontSieve2752.md) estimates 8 + 20 × (125+70)/60 = 73 minutes for the shared front work with cached dependencies. This omits the selection and transport modules and all other row evaluations. Repeated uses of a shared module must be deduplicated by path in the assembled run.
* [HeavyLean](https://github.com/bramcohen/shrincsplus-ring-golf/blob/aa5d12e5a/docs/reduction/HeavyLean2752.md) estimates 4–40 seconds for the final comparisons assuming the operands are already available. Measure their production independently. With one shared prefix computation per width and load, record all 51 groups and their eight cap comparisons. The optional penultimate-column integer probe over the installed cases recorded 6120 layers and 741603853 positive emissions. The resulting 114960882 ticks fit the individual caps in that probe. The installed bill remains 114961936. This exploratory probe uses different code and does not establish the Lean checks or their speed.

For a sensitivity test only, 36000 seconds divided by 741603853 gives 48.54 microseconds per emission if that entire wall allowance were consumed in a serial run by these emissions alone. Any estimate based on that workload must charge the remaining work as well. Recompute if the chosen contraction changes.

## Memory

Use queued Linux peak measurements in bytes under the agreed no-swap configuration. For each reachable module store the peak with its exact source revision, host configuration, status and measurement method. Reject missing samples, killed checks and incompatible runs as evidence of a pass. Compare the maximum of complete module peaks against 25769803776 bytes. Track concurrent machine demand separately. Splitting a module changes the manifest and can duplicate computation, so repeat all three checks after such a change.

The largest reported front component is 6.6 GB with cached dependencies. The packed integer probe saw at most 74427 live entries in its logged layers. A single array of that length would have about 338 KiB per live entry if given the entire 24 GiB, before counting destinations, retained layers, code, shared data and evaluator overhead. Record peak RSS for the layer producer and terminal evaluator, especially where the largest input and output layers coexist. Neither that diagnostic nor a successful small-module check gives a bound on a combined module.
