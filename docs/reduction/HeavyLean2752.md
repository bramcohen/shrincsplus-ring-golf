# Parametric H3 and H2m transcription

At main `1b346f719` the targets are the last two binders of
[heavy_of_retained](../../src/Uniform2752LargeRetained.lean).
LargeDateCaps already checks the 24 × 17 entries against dateTicks.
LargeDirect.midPrice_sum and LargePortSpill.spillTotal charge 9256927
and 21242 separately. The existing checks are sums of prices. They
do not compare a physical probability with its corresponding price.
No modules named FinalDate or RetainedContact were found.

## Shared proof instead of per-cell lemmas

Use i = q − 1 and dates j, not truncated indices on an unbounded
domain. live and q < 46 imply 29 ≤ q ≤ 45. Conversely edgeCut ≥ 46
makes all 51 loads live. Eight dates per load give 408 comparisons.
Use a single function of width, load and date. Keep dateCap as the
only installed table. No independent aggregate slack is available.

1. H3 physical split. InteriorFold.occurrence_eq absorbs the unit
   multiplier. Multiply Forest.Physical.partition by
   2^20 · 10^6 · npos · common. The residual vanishes at j ≥ 36.
   At 40–43 compare the sum, never individual physical pieces.
   Use [FinalDate](FinalDate2752.md) for the two history comparisons.
2. On finite layers use weighted vectors. For each discarded source
   split full minus kept into previous deficit and newly discarded
   weight. Each rounded edge contributes at most its linear part
   plus one. Sum by source, bound the weighted column by g times
   source weight and the rounding terms by C. If weighted input
   difference is zero, positive source weights force equality, so
   no C is charged. Induct on the number of remaining layers.
3. Pair the full terminal vector with a profile price. Each lost
   unit occurs in at most two compatible profiles, hence for
   0 ≤ K ≤ Kmax its missing contribution is ≤ 2 E₀ Kmax.
   Pay this separately per price. Combine all degrees ≥ 11 before
   rounding at 44. For each of nine groups with upper numerator N
   and positive denominator D, check N ≤ b D. Sum b ≤ dateCap.
   Lower bounds on ceilings are unnecessary. In particular exact
   division incurs no extra tick.
4. For H2m use [RetainedContact](RetainedContact2752.md) §§1–9.
   Prove the two-vector fold by the invariant V·h + Z·g, where
   V' = VX, Z' = ZX + VY, g_old = Xg, h_old = Xh + Yg.
   Swap finite sums to prove equality. Keep the two bracket tests
   on the same tariff, with compulsory arrivals consuming one slot.
   At width 32 load 29 use LargePortExit's directed saving once.
   Do not put the 21242 spill inside this row.

## Size and validation estimate

Plan 8–12 shared modules for the physical split, loss, terminal
projection, ceiling checks, bracket fold and assembly. Allow at least
another 20–40 for the history, tariff and arithmetic producers.
These are planning estimates, not a measured completion bound.
For the final comparisons alone there are 3672 H3 products plus 408
nine-term sums and 51 H2m tests. At an assumed 1–10 ms per product,
budget about 4–40 kernel seconds for that last stage. This excludes
generating the operands. The dominant unknown is the prefix fold,
not the 408 comparisons. Benchmark a single width/load/date before
predicting total kernel time. Use natural cross-products and shared
recurrences. A digest of an external replay cannot prove their values.
