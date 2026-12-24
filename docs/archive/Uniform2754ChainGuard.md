# Terminal rows

Import `Uniform2754ChainGuardFinish` and open `Uniform2754.ChainGuard`. All nine Lean modules use the ordinary-history terminal price. No floating arithmetic enters the proof.

* `exactPrice` is an equality for both moments. The integer state has four changing cells and a saturated cell at one. For each ticket p the update is `(2048-p)*x + p*y` with a matching factor of 2048 in the denominator. The fold applies H at 48, W at 12 and free at 6. Permutation invariance removes dependence on ticket order and the remaining labels carry zero tickets.
* `padded` proves that raising W to 48 and inactive noncenter labels to 6 is conservative for each moment. The scalar terminal uses this bound. The detailed table uses the original ticket counts.
* For `Small.scalar_receipt`, use `withSeed q T` with `d = 111/100`. Its final hypothesis is `lastSeeded T hq`, where hq proves at most 28 owners. If a supplied table already contains these values, use `scalarLast hq upper`. Both expose the same terminal price. Earlier blocks must use the same block-11 values in their own comparisons.
* For `ChainBins.Memo.last`, use `withGuard F` and `lastGuard D F`. At block 11, `positive` and `symmetric` supply the corresponding properties. `laneEq` gives the exact rational terminal expression after scaling. `memoDyadic` also accepts an external table above the upward-rounded lane. The integer rounder handles lane zero, no followers and both quote branches. One final ceiling is applied per output at scale 2^244.

## Verification

`python3 -B Uniform2754ChainGuardGenerate.py` regenerates Seeds and Probe from `uniform2754_small_exact.py` and `pack_join_moments.csv`. Seeds checks 110 (k,n) cases covering k < 4, k+n ≤ 28 via `decide +kernel`. At k ≥ 4 saturation is proved directly. Probe checks nine independently calculated lane values, including W, no followers, saturation, and lanes 0, 1, 16 and 65. The general proofs do not import Probe.

Source hashes, peak RSS and timings are in `Uniform2754ChainGuardMetrics.jsonl`. Build with `LEAN_RSS_LIMIT_KIB=11534336 bash alias29_test.sh Uniform2754ChainGuard` then the suffixes Raise, Scalar, Seeds, Last, Memo, Dyadic, Finish and optionally Probe.
