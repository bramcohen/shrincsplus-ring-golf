# J3 long-side group ceilings

**Use option (b).** Keep the shared stage data for all i in one key group wherever memory permits. Cut only across additive keys. The original 257/256 factor suffices even with a much coarser unit than one H unit. No change to the 2,233,210,306-tick ceiling.

## Local and global checks

At fixed q, rate, h, column and i let d = 91·26^i. Keep the gap sweep and any maxima over competing profiles within a key intact. Let Nₛ be the exact nonnegative contribution after the inner level ceilings, before division by d. For G nonempty groups,

    ceil(Σ Nₛ / d) ≤ Σ ceil(Nₛ / d) ≤ ceil(Σ Nₛ / d) + G−1.

The first inequality follows by monotonicity and integrality. For the second the sum is strictly less than Σ Nₛ / d + G. Zero groups contribute zero. If instead each contribution is rounded up to a multiple of U, then

    ceil(Σ Nₛ / d) ≤ U Σ ceil(Nₛ / (d U)) ≤ ceil(Σ Nₛ / d) + GU−1.

For the actual certificate compute tₛ = ceil(Nₛ / (d U)) and prove Nₛ ≤ d U tₛ locally. Add the decoded integers in wide lanes. At the same h sum over i, type and columns 7a+z for f≤a≤2. Then take maxima over h and samples. Compare the result R directly by 256 U R ≤ 257 H, where H is the existing tuned envelope at (band,f,z). For H=0 require R=0. This direct check also catches any earlier grouping slack. Bounds on pure rounding below assume the unsplit evaluation fits H.

There are at most 29 long i values and three columns per output. G counts simultaneous long groups **per i**. With U=1 and unchanged short terms, the increase is ≤87(G−1). Every positive H is at least 2^183. The largest uniform G guaranteed by this coarse bound is

    1 + floor(2^175 / 87).

This is a sufficient worst-case limit. At 400 groups the increase is at most 34,713 units. Nonnegative inputs at a zero coordinate vanish individually.

## Compact option (b)

Set U = 2^150. If short terms also use this unit once per i, allow 3·6 extra roundings. The conservative test

    (87 G + 18) U ≤ 2^183 / 256

allows **385,682** groups per i. At G=400 the left side is 34,818 U. Even if a separate 16-bit share stage with at most 256 addends inflates this rounded result by 1+255/65535, use

    (257/256) / (1+255/65535) − 1 = 1/66048.

The same test with 66048 in place of 256 allows **1,494** groups per i. Count any additional short splits explicitly. There is no need for both stages in pure (b).

Each H is below 2^211. Thus a passing R is below 2^62. Pack 64-bit digits, checking fit before packing or adding. In the existing packed ceiling take the larger divisor d U with a corresponding numerator bias d U−1. Check the temporary lane width for that bias. Alternatively compute the existing ceiling, then take the upper quotient by U, since ceil(ceil(x)/U) = ceil(x/U). Mask after individual shifts to prevent neighbouring lanes entering the result.

**Prevent carries during accumulation.** Decode the digits and add them as natural numbers, or widen each lane by at least ceil(log₂(max(1,n))) bits before adding n unsigned digits. For an in-place 64-bit packed fold, start each lane at zero and require each incoming digit and each accumulator to be strictly below 2^63. Two such values sum to less than 2^64, so that addition cannot carry. Check every resulting lane is below 2^63 before continuing, including at the final step. A check on the final packed digits alone misses overflow. For example six copies of 3·2^60 give 18·2^60, leaving 2^61 in the low lane and carrying one to its neighbour. Perform the final scaled comparison in exact arithmetic.

## Size and replay

I ran [InteriorGrid](scripts/Uniform2752InteriorGrid.py) with --build-grid. The 200 rows from 208 sieve evaluations have SHA-256 a737b639c491762688706cd2ee287db70f1b1589a1dc80d04d2f508cea747bcd. Removing q,lo,hi leaves 4,200 integers, 3,577 positive. Minimum positive bit length 184, maximum 211. These are the envelope values. The calculation uses no lower bound on a partial contribution.

For 400 declarations each exporting 168 vectors of at most 14 sampled lanes, 64-bit hex payload is at most 14.36 MiB before syntax. This uses the endpoint-choice argument of [InteriorLoadBound §1](InteriorLoadBound2752.md). If checking all rates, include every required lane or prove the sampling reduction. Do not take maxima over rates separately inside each group.

If all 61 lanes must cross every boundary, another option is to sum all i in each declaration at fixed h and column, yielding a contribution A in original H units after rounding. For column 7a+z normalize against H(band,a,z), which is ≤ H(band,f,z) whenever f≤a by nonnegativity. Publish ceil(D A / H(band,a,z)) with D = 2^20−1, requiring zero A and zero share at zero denominator. For the direct comparison multiply shares by their respective envelopes and check

    256 Σ (share · H(band,a,z)) ≤ 257 D H(band,f,z).

This avoids assuming the smaller envelopes equal the larger one. With ≤400 declarations per output, at most 1200 column contributions incur share overhead ≤1200/D relative to the final positive envelope. Adding 34818/2^33 for unit rounding still costs less than 1/256. Check each share fits 20 bits locally. A single contribution close to H may exceed D after coarse rounding. In that case use D = 2^20−1−8192 throughout to leave digit headroom. This smaller D still passes the same overhead test. Dense 400·168·61·5 hex digits occupy 19.55 MiB before syntax. These are payload estimates, with kernel cost and total source size to be measured by the builder.

Apply inflation just once by [InteriorHandoff](InteriorHandoff2752.md). The margin against 2,239,234,048 remains 6,023,742 ticks.
