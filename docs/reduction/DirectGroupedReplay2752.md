# Direct grouped comparison at all 26 active loads

Use the [grouped transfer](DirectGroupedTransfer2752.md) with
its source identifications. The terminal step in that note
requires a comparison to directLimit for each q=3..28.

    python3 -I -B docs/reduction/scripts/Uniform2754WorkerThreeGroupedPair2752.py --counts > grouped.out
    python3 -I -B docs/reduction/scripts/DirectGroupedLimits2752.py grouped.out

The second driver reads pairTicks directly from
[RetainAssembly](../../src/Uniform2752RetainAssembly.lean),
checks the number and order of the output rows, and checks
the reported price against the installed price. It tests the
integer N before rounding and verifies

    (pairTicks[q−1]−1) · 2^512 < 10^6 N,
    N ≤ floor(pairTicks[q−1] · 2^512 / 10^6).

Every one of the 26 rows passes. The second inequality and
positivity of directDen give

    zeroNat t · 2^512 ≤ N · directDen t
      ≤ directLimit t · directDen t,   t=q−1.

All these checks use the original front and rear tables and
the original paired prefix. No optional loosening is needed.
The sum of the reported prices is 1016.573717 μG, exactly
the list total since the first two entries vanish. The
smallest integer slack directLimit t−N occurs at q=22
and is positive.

SHA-256 of the 26 load lines in ASCII with LF is
`010f49ab0e7b8bac5861187c2ce22435c42a65eee5cf771eea9c847f71e82ae3`.
The independent limit check prints a digest, the sum and the
least slack. Its stdout has SHA-256
`0c73a0e01dd552b2c14f9ef90185b5eebf5385d5ff5d9c42f81699e7a7e9a11f`.

This completes the arithmetic replay underlying the direct
load rows. The transfer still uses the source hypotheses it
lists. The kernel and aggregate resources remain separate
obligations.
