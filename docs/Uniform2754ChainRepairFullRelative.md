# Shared coefficient calculation

For a tile at generation j and index x, write u = 2^(10−j). Its unclipped left endpoint is (2x−1)u. Subtract the displaced start y to get d. The reach test at level i depends on x and y only through d. It asks whether the prescribed slot belongs to a cyclic interval beginning at 2^i d − 1024 and of length 2^(11+i−j). This uses 2048 ≡ −1 modulo 2049.

[Relative.interval and Relative.fee](Uniform2754ChainRepairRelative.lean) prove the interval identity and equality of the bonus at equal d and j. Apply the separate alias and edge factor afterwards. If the interval covers the ring, every slot is eligible once, with denominator 2048. The [independent numerical check](Uniform2754ChainRepairFullCheck.py) compared interior and total counts to direct reachability at every residue and span for all 14 widths in the smaller schedule. All 1,983,432 comparisons matched.

For every start group retain the possible vectors of (interior count, total count) across levels. The coefficient is the interior count times the difference between the two rates plus the total count times the endpoint rate. Both terms are nonnegative when the interior rate is at least the endpoint rate. [Relative.retained](Uniform2754ChainRepairRelative.lean) shows it suffices to bound a set of vectors that dominate all the candidates coordinate by coordinate.

The [profile audit](Uniform2754ChainRepairFullProfiles.py) counts 87,204 distinct span/displacement/window combinations across the geometry before rates, requiring 14,281 distinct sets of maximal vectors. The sets have 68,857 members counting repetitions between sets. With all rates included this becomes 100,332 sets with 491,892 members. The comparison point is 11,115,028 tile visits. These counts describe opportunities for sharing. The packed implementation still has to derive these quantities, prove the retained sets cover each window, and apply all base factors and rounding.

Run from the math directory with python3 -B Uniform2754ChainRepairFullProfiles.py and python3 -B Uniform2754ChainRepairFullCheck.py.

## Independent replay

[RelativeCount](Uniform2754ChainRepairRelativeCount.lean) handles the two endpoints, the wrapped interval and the case of a width at least 2049. [RelativeSum](Uniform2754ChainRepairRelativeSum.lean) checks the weighted formula with independent endpoint and interior rates. The [cached replay](Uniform2754ChainRepairFullReplay.py) uses the relative interval and the alternate counting formula to recompute the grids. It produced identical printed coefficients for all 268 entries across 116 parameter sets. It checks equality after floating-point printing and uses every offset, before removing dominated vectors.

```sh
python3 -B Uniform2754ChainRepairFullReplay.py /tmp/ageRound16 /tmp/sharedGrid
```

[Relative.tilePrice](Uniform2754ChainRepairRelativeBonus.lean) equates the existing gridFee to this per-level formula including its alias and edge multiplier for generation below 11 and central widths between 1 and 2048 at every level. The equality holds for rational rates. It does not supply the rates or certify numerical rounding.
