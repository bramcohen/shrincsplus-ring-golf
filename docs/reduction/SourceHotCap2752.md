# Bounding the last book by restricting its late count

For the last book in [WalkBill](Uniform2754WorkerThreeWalkBill2752.md)
write R(s,p,t;m,j) for the nonnegative rounded survivor rank at
output mask m, index j. For 0 ≤ t < p and s+p ≤ 28,

    R(s,p,t+1;m,j) ≤ R(s,p,t;m,j).

This compares the exact histogram formulas in
Uniform2754WorkerThreeMenuRank.py. To see why the signed subtraction
preserves this order, undo the frequency grouping. Fix one original
word w of the book, with digits strictly below 8. For mask S put
x_i = [i ∉ S]. Its projected digit is 8 when open and w_i otherwise.
A cumulative count at any subset of these thresholds, with the rest
open, is a polynomial with nonnegative coefficients in x. Indeed each
book word contributes its multiplicity times the product of the x_i
at tested positions where it fails the strict comparison against w_i.
A test that a projected digit equals 8 is itself x_i.

In the survivor variable J, the two coefficients of the center C
are respectively a sum of such counts times open tests with positive
weights and the full cumulative count. Each of the four pending slots
also uses only these two operations and nonnegative weights (hist in
the cited script). Thus the sum A of all slots, the sum B of slots
2 and 3, and A−B have nonnegative polynomial coefficients. The
adjacent difference before rounding is proportional to

    [J^j] C^s A^(p−t−1) B^t (A−B).

Reduce powers of x_i to their support. On a product with support I
the signed sum over S containing m vanishes if m intersects I.
Otherwise it is the alternating subset sum on the complement of
m ∪ I. It is therefore one exactly when I is the complement of m,
and zero otherwise. Summing the original positive word frequencies
preserves the order. The denominator 2025 (16·2025)^(s+p) 4096^p
and scale 2^500 are common. Taking positive parts and ceilings gives
the claim. No subtraction of rounded histograms is required.

Replace the late index in fee[p][late] by min(T,late). All subsequent
multipliers are nonnegative, including the mask weights after inversion.
The ceiling stays inside the hot and cold sums. For T=1 a uniform
baseline at min(p,1) suffices with the nonnegative difference of the
two rounded fees added on late=0 only. The dense triangle s+p≤28
then needs 841 instead of 4495 triples before the p≤25 restriction.
Allow 15–35 kB for the polynomial argument and its interface to the
histogram. This saves one index of rank generation only. Timing of
the complete terminal sum remains open.

## Numerical checks

Run [SourceHotCap2752.py](scripts/SourceHotCap2752.py) with
`12 0 1 2 3` or `q 1 --rank 6 5` for q=12,22 to combine
with [the rank envelope](SourceRankEnvelope2752.md). Excess over
the three published ceilings in units of 10^−9 µG and SHA256 of
replay output follow. The last two rows use SourceRankEnvelope2752.py
with `22 6,5 8,5` and no late restriction.

| q | T | h | excess | SHA256 |
|---|---|---|---:|---|
|12|0|–|20035704|52b79f12fb679ea7a8d3497582b013c4b47568b03be06c86c33bedc4129e55b0|
|12|1|–|57673|3b8e368c72fe6037d5da981dc3a56999da024eeb8fd6173aacb1c50cfbbd36fd|
|12|2|–|46|dbb2f27811f6180697a3450fc6d230a5d28b77d139268ecb1e0260621612f06f|
|12|3|–|0|b472ae2e8f54cea45798a2b5e2e0b34b20bcb64abe0531ea7b52df307ce20161|
|12|1|6|275219|9a7bc40c120f2e71a20b8f70b0678207d4de8c6cde66caa310fe199c8868f44c|
|22|1|6|75371802|aa191faa0dc36031d8fa20e98c4d9caa44a398bd4ea552ab124db85d0a18d923|
|22|–|6|74578354|c2a6953ae6c1eb6a4fcc31d6c18143744a222caa73d6cd3340768db808fa1d95|
|22|–|8|49177|18be8960b554388280f71f5ee5e9663f45af0e0caa8d06699fdf61e7d7afae67|

These tests do not certify any of the original individual ceilings.
