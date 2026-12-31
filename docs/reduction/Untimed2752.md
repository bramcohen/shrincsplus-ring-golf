# Which untimed modules to measure next

The fitted estimate is **17,643.54 CPU seconds for 8,228 untimed modules**.
Adding the 4,205.56 observed seconds gives 21,849.10 for residual
bodies. This replaces the 17,232.54 term in TR14. Keep launch costs
and other work separate. The 364-launch C56 projection moves from
72,317.33 to about 76,934 seconds. This sensitivity cannot establish
a time bound. In particular the two validation populations behave
very differently.

## Validation

Predict max(user − 3, 0) + max(system − 6.4, 0) per module in seconds.
These are recorded process times with an assumed launch cost removed.
They need not equal the marginal cost inside a merged build.

| Test | Count | Actual sum | Predicted minus actual | Mean absolute error | Root mean square error | Constant mean error, absolute / RMS |
|---|---:|---:|---:|---:|---:|---:|
| Original, module folds | 1442 | 2303.22 | +5.27 | 1.3502 | 3.7121 | 1.5335 / 4.2322 |
| Original, family folds | 1442 | 2303.22 | −96.00 | 1.3665 | 3.9789 | 1.5367 / 4.2369 |
| Later observations | 710 | 1902.34 | −849.93 | 2.5847 | 7.1742 | 2.9961 / 7.5475 |

Hash the name by SHA256 modulo five, train on four folds and predict
the remaining fold, rotating once through every fold. For family folds
replace each decimal run by a single # before hashing. The constant
comparator uses only the training mean. Fit on all original observations
for the later test. There were originally 8,938 unknowns. The later
710 already have timings and are excluded from the queue list.

Use 48 randomized regression trees for validation and 96 for the final
fit to all 2,152 observations. Each tree samples 80% without replacement.
At each split sample ten features, a random observed threshold per
feature and maximize squared error reduction subject to three cases
per child. Stop at depth 13, fewer than ten cases or no improvement.
Average the training responses in each leaf and then average trees.
Features include byte length, dependency count, inventory group,
declarations, numeric runs and their lengths, line length, imports,
decide, rfl, simp, omega and other token counts. These are lexical
proxies including comments and digits in names. They miss effects
of imported definitions, kernel reduction and machine load.

The 1,420 generated entries without frozen text use size, dependencies
and group with all text features set to −1. They contribute 1,623.41
seconds and have no corresponding validation sample. The 6,808 other
unseen modules contribute 16,020.14. Round only after summing. The
later test underestimates total work by 45% despite improving on the
constant in both individual error metrics. Avoid extrapolating a tight
error bar from the first row.

## Choosing forty probes

Hold the fitted predictions fixed. For design only, model the error for
module i as sᵢ Z_f + εᵢ where sᵢ is the population standard deviation of
tree predictions, f the name family above, Z independent standard normal
family effects and ε independent normal errors of variance r = 3.7121².
This is a working covariance assumption. Tree spread is uncalibrated.
It favors large, repeated groups whose costs may move together.

With remaining family weight W = Σ sⱼ and posterior family variance v,
the covariance of the remaining total error with error i is r + v sᵢ W.
The variance of i is r + v sᵢ². Subtracting the optimal linear multiple
of error i from the total reduces its variance by the squared covariance
divided by this variance. This follows by minimizing the quadratic in
the multiplier. Under the normal model the residual is independent
of the observation. Updating the precision adds sᵢ²/r by completing
the square in the likelihood. Start with v = 1, pick the largest
reduction, remove sᵢ from W and repeat. Include all unseen members
in W but require the probe to match its exact source on main at
7804c3cce7. This leaves 5,240 eligible. The selection is greedy,
ignores prerequisite costs and is unsuitable for estimating a
population average by a simple sample mean.

| Rank | Module | Blob prefix | Predicted s | Tree spread s | Variance reduction s² |
|---:|---|---|---:|---:|---:|
| 1 | `Alias29Eval5207` | 820e107dbd | 7.695 | 10.877 | 388647.88 |
| 2 | `Alias29MEval2100` | 180d1823ca | 10.454 | 11.489 | 385704.82 |
| 3 | `Alias29Check05I` | 19dcbbe7c3 | 20.768 | 18.275 | 207051.2 |
| 4 | `Uniform2754ChainWarmProofTraceSlice16B8Q9` | 01334efed8 | 16.311 | 16.683 | 184115.14 |
| 5 | `Alias29Check07E` | 65acec596b | 12.468 | 16.523 | 107189.75 |
| 6 | `Alias29Check07D` | 33fd546e5c | 12.468 | 16.523 | 107189.75 |
| 7 | `Alias29Check07C` | 9a522f8031 | 10.39 | 15.285 | 105475.0 |
| 8 | `Alias29Check07B` | 0105934039 | 13.45 | 15.942 | 102098.99 |
| 9 | `Alias29Check09F` | 9d7cc95e6d | 13.166 | 16.078 | 101466.32 |
| 10 | `Alias29Check28A` | 4e31d2c85a | 9.724 | 11.887 | 62858.59 |
| 11 | `Alias29Check10H` | beb99c0da3 | 5.734 | 9.224 | 47990.62 |
| 12 | `Alias29Check14G` | 546a98f6ab | 6.012 | 10.143 | 42317.96 |
| 13 | `Uniform2754PairedHighMediumStep10` | d515610cd1 | 20.393 | 18.903 | 27215.26 |
| 14 | `Uniform2754PairedHighStep9` | c4b7c7053e | 17.807 | 19.251 | 23081.88 |
| 15 | `Alias29Eval5206` | cce1b50a5e | 7.695 | 10.877 | 21388.42 |
| 16 | `Alias29MEval1200` | 689bc23dea | 10.454 | 11.489 | 19134.88 |
| 17 | `Alias29Small64x3` | 504889438b | 6.518 | 7.692 | 15649.07 |
| 18 | `Uniform2754SmallReplay5` | b28f56810d | 16.61 | 15.813 | 8688.57 |
| 19 | `Alias29Eval5205` | f684ca279a | 7.695 | 10.877 | 7662.39 |
| 20 | `Alias29MEval1100` | 395c86a001 | 10.454 | 11.489 | 6807.29 |
| 21 | `Alias29ContactsPairSmall4W2` | 4d55961fc0 | 7.622 | 8.49 | 5091.59 |
| 22 | `Uniform2754ChainWarmProofTraceSlice16B8Q10` | 35affaa673 | 15.473 | 16.661 | 4441.72 |
| 23 | `PairBatch2` | 5254f24eff | 8.395 | 12.349 | 4207.43 |
| 24 | `Alias29Check04I` | 83783b63dc | 20.768 | 18.275 | 4185.31 |
| 25 | `Uniform2754RimArithmeticReducedBank7` | c51561954a | 15.434 | 16.134 | 4042.06 |
| 26 | `Alias29Eval5204` | 6583d4690c | 7.695 | 10.877 | 3939.6 |
| 27 | `Alias29Check09H` | 401faba83f | 5.734 | 9.224 | 3595.28 |
| 28 | `Alias29MEval2101` | 81a087ef0b | 10.494 | 11.459 | 3477.68 |
| 29 | `Uniform2754PairedHighStepU64` | c8d13e189a | 17.834 | 19.231 | 3289.07 |
| 30 | `Uniform2754PairedHighMediumStepU64` | eac64b3939 | 20.393 | 18.903 | 3176.64 |
| 31 | `Uniform2752CapsHT2` | 5995792986 | 16.581 | 18.547 | 3056.87 |
| 32 | `Alias29Check28C` | d6b12697a7 | 10.714 | 15.189 | 3003.53 |
| 33 | `Alias29Check27A` | 5e7a0f785f | 9.724 | 11.887 | 2922.42 |
| 34 | `Uniform2754PairedLowProfile28B9H4` | 3b3fcfad08 | 7.837 | 9.362 | 2871.5 |
| 35 | `Alias29Check15G` | 4bac60df9b | 6.045 | 10.133 | 2653.73 |
| 36 | `Alias29Check08F` | 4cd9d7cdb0 | 13.166 | 16.078 | 2634.12 |
| 37 | `Alias29Check08B` | 5574bc3d69 | 11.564 | 15.111 | 2561.41 |
| 38 | `Alias29Check28E` | 5650b1a780 | 10.714 | 15.189 | 2433.72 |
| 39 | `Alias29Check28D` | 7a36a90501 | 10.714 | 15.189 | 2433.72 |
| 40 | `Alias29Eval5203` | fd18e7e50f | 7.695 | 10.877 | 2399.63 |

## Replay

Run `python3 -I -B docs/reduction/scripts/Untimed2752.py TABLE BLOBS TREE`.
TREE is the exact output of `git ls-tree -r 7804c3cce7 src/`.
BLOBS contains raw source files named by Git blob hash.
TABLE has tab-separated rows without header and LF endings.
Use the WholeTime2752 live inventory at e05ab6760 with sharding.
In order intersect live with added, signer minus added, R and fixed.
Sort by module inside each numbered group 0 through 3.
Write module, blob (fixed entries override the object map with
cae8a714ff where present, dash if absent), group, original user
and system centiseconds, WholeFresh2752 add.tsv user and system
centiseconds at 0e1231541, inventory size and direct graph degree.
Use −1 for absent times. The script checks input digests and every
available source blob. The timing reports are external inputs.

## Which component failed to transfer?

Reuse the same trees and splits. In each leaf average clipped user
time separately. By linearity subtracting this prediction from the
total gives exactly the prediction for clipped system time. The
test below fits only to the first 1,442 and scores the later 710.
All columns after count are CPU seconds.

| Inventory | Count | User fit | User observed | System fit | System observed |
|---|---:|---:|---:|---:|---:|
| Added | 326 | 242.97 | 217.05 | 105.23 | 142.27 |
| Signer outside added | 372 | 607.29 | 691.82 | 84.93 | 836.91 |
| R | 6 | 2.02 | 2.62 | 1.70 | 1.30 |
| Fixed | 6 | 6.36 | 8.30 | 1.90 | 2.07 |

The signer system shortfall of 751.98 accounts for 88.5% of the
net 849.93 shortfall. The original 452 signer observations had
only 62.90 clipped system seconds between them. The change may
reflect the sample composition or the build environment. It does
not establish an increase for a fixed source. Only six of the
710 later observations test the fixed group, which dominates the
final projection.

| Inventory | Untimed | User fit | System fit |
|---|---:|---:|---:|
| Added | 277 | 171.48 | 104.49 |
| Signer outside added | 1195 | 1737.21 | 1051.16 |
| R | 465 | 343.97 | 288.68 |
| Fixed | 6291 | 9607.53 | 4339.02 |

## Necessary mean under ordinary slots

Use the conditional C56 assumptions of WholeLimit2752 at ead2cf645.
Replacing the flat 0.58 price on exactly 8,228 unknowns by their
total T leaves the other bodies at 60640.995204 − 8228 × 0.58 =
55868.755204. None of the four forced solo bodies is untimed.
For any number n of launches with n ≥ 701 and wall ≤ 36000,

    72000 ≥ 55868.755204 + T + 9.40 n + 4693.92
          ≥ 67152.075204 + T.

Hence T ≤ 4847.924796, a mean below 0.590. This is a necessary
condition even if all other idle time vanishes. Under the fitted
user projection alone the total is about 11860.19. Even setting
every untimed system component to zero requires cutting that user
projection by more than 59% to meet this condition. This comparison
retains all known prices, peak assumptions and the ordinary slot
rule. The fitted user total itself has no lower-bound guarantee.

With quantities in microseconds the arithmetic statement is

~~~lean
theorem untimed_ceiling (n T wall : Nat)
    (launches : 701 ≤ n)
    (cost : 55868755204 + T + 9400000 * n + 4693920000 ≤ 2 * wall)
    (deadline : wall ≤ 36000000000) :
    T ≤ 4847924796
~~~

The proof substitutes the launch lower bound and the deadline
and cancels 67152075204 on both sides.

The 701 floor applies to the original 12,075 vertices. WholePrune2752
at b3fa1a481 deletes 101 zero-body vertices and changes the floor to
662 under seven consumer rewrites. With the same other hypotheses the
ceiling then rises by 39 × 9.40 to 5214.524796 seconds, still below
0.634 per untimed module. At 670 launches it is 5139.324796 seconds.

For the specific Trim.670 partition WholeIsolated2752 at b5249597a
raises forced idle to 5935.87 s. Using that displayed rounded figure
reduces the 670-launch allowance to about 3897.37 seconds. Even
flat pricing needs 4772.24. This stronger test depends on fixed
bundles and their precedence edges.

## Additional historical measurements

The 8,228 figure describes the frozen table. A cache hit gives no
new measurement. Search the earlier logs before treating an entry
as unmeasured. In a snapshot of 1,266 queue directories with 15,744
logs, 435 of the 8,228 names occurred. For these names 501 logs
matched the frozen source blob. Exclude 22 without a manifest
and 92 without matching trace evidence. The remaining 387 logs
cover 325 module and trace pairs and 298 distinct modules. None
of the forty chosen probes appeared in the logs.

Use the median clipped body per module across retained logs. For
sensitivity also sum the individual minima and maxima. The different
traces can have different dependencies. This comparison measures
historical cost at identical source, without certifying a fresh
launch in the target build.

| Inventory | Modules | Frozen fit s | Minimum sum s | Median sum s | Maximum sum s |
|---|---:|---:|---:|---:|---:|
| Added | 13 | 8.146 | 1.940 | 1.940 | 1.940 |
| Signer outside added | 162 | 455.807 | 297.000 | 302.960 | 310.680 |
| R | 15 | 15.477 | 2.040 | 2.195 | 2.350 |
| Fixed | 108 | 185.064 | 55.990 | 76.640 | 107.090 |
| Total | 298 | 664.493 | 356.970 | 383.735 | 422.060 |

Replacing only these fitted values changes 17,643.54 to 17,362.79
CPU seconds. Under the same ordinary-slot assumptions above,
using 383.735 for these modules leaves at most 4,464.189796
seconds for 7,930 others, a mean below 0.563. This substitution
leaves the forty original predictions intact.

For replay append the archive TSV as a fourth input to the
Untimed2752 script. Select matching Git blobs with manifest
state build, matching source SHA-256, matching trace file, output
olean, one timing line, one maximum RSS line and no failure
diagnostic. Sort tuples as strings, one per log. Write module,
Git blob, trace, wall, user, system, maximum resident bytes and
SHA-256 of the UTF-8 log text, tab-separated with LF endings
and no header. The script pins the aggregate digest.

## Replacement of the cached probes

The original batch was withdrawn. At 70f8e96eeb relative to
7804c3cce7 exactly the forty selected source blobs changed.
Each appends one LF then the line `-- probe untimed40 1231`
and one LF. The changed sources allow fresh trace keys. Check
the actual manifest and logs before counting any timings. Use
[ProbeScores2752](ProbeScores2752.md) mode `fortyb` for these IDs.

## Cache evidence for the remaining 7,930

In 333 archived manifests, compare the manifest SHA-256 with
the source bytes of each frozen Git blob. Among the 6,510 with
source, 4,973 occurred only as cached, 688 only marked build,
eight in both states and 841 had no matching entry. The other
1,420 have no source in the frozen inventory. Of these, 64 names
appear in the manifests without establishing source identity.

All forty probe sources occur exclusively as cached, in 2,241
entries altogether. Per source the range is 17 to 280, with 54 for
Alias29Eval5207. The build driver writes the manifest before
running its work list. Thus even a build entry can lack an actual
launch. Neither state gives a measured duration.

To reproduce the counts, use one MANIFEST.tsv per job directory.
The SHA-256 of sorted lowercase manifest SHA-256 values, each
followed by LF, is
`e02cbfa442a9915cae54ff126ca32f2dedf9238ded2b4f934ccf6069794e2918`.
Remove the 298 archive matches from the frozen unseen set. For
each remaining name count cached and build entries with matching
source, then the same two counts ignoring source. Sort by name.
Write name, blob or dash and these four counts separated by single
spaces, one LF per row. The result has SHA-256
`09e1f66364f7337e02c268940dd356677b24393fd2f141b619adbc183115d968`.
