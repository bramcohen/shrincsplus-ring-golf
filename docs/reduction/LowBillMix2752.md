# Buying and spending low-bill margin

Use the working caps F=1136, J=2135.5, L=1144 of
[LowBillTrades](LowBillTrades2752.md) as the reference point.
Leave the 296 μG of global headroom untouched. This test requires
all three changes to be nonpositive. The inventory, dense time
model and exclusions are those in [LowBillROI](LowBillROI2752.md).
A buy lowers the bound. A spend raises it. Zero changes are neutral.

## Two buys and another spend

| Flag | Direction | Δ μG | Δ B | Δ s |
|---|---|---:|---:|---:|
| F | buy | −4.579066021 | +4096 | +2 |
| T | buy | −6285115/1048576 | +4096 | +2 |
| S1 | spend | +1008500/1048576 | +4096 | −13.33428 |

F keeps the retained sum before the final weakening. In
[RetainSharedBudget](RetainSharedBudget2752.md) stop after adding
the 26 direct, 69 width and three small charges. For the installed
limits the result before the correction is 1131.420933979.
When changing direct or Walk add its actual increment to this
value. Without F one can add the same increments to 1136 by
weakening. In either case keep 123/1000 outside F.

For T use the unchanged case list but replace the pair thresholds
by [strict ceilings](InteriorStrictPairs2752.md). For S1 instead
use the 27 removals in [InteriorDropBands](InteriorDropBands2752.md).
In both cases take J equal to

    (3752528 + ceil(257 · sum of new thresholds / 256)) / 2^20.

Indeed each nonnegative pair is bounded by its own new threshold
after the common scaling. Sum, apply the positive handoff ratio
once, round up and add the guard spill once. T gives numerator
2232948933 and S1 gives 2240242548, compared to 2239234048.
These replace the entire interior charge and exclude each other,
S and B. All use the same late cap. Use hM1_of_balance directly
with these revised arguments. Since the net change is nonpositive,
the same sheet inequality follows by transitivity. No credit for
discarding the weaker Bands endpoint a second time.

Allow one additional small arithmetic proof per F, T or S1,
estimated at 4096 bytes and two serial seconds each, including
the endpoint change. T reuses the same 75 comparisons and the
same decimal widths or smaller. S1 assumes a fixed-width replacement
table and includes 1533428 fewer products at 10 μs. These are
planning allowances, conditional on having the corresponding
physical and numerical proofs.

## Package search

Run `python3 -I -B docs/reduction/scripts/LowBillMix2752.py`.
SHA256 of stdout including LF is
`d4db5dcefa8cd887927b800a8db162e91d7a2b18e1c3fe56fbd453ea199a4826`.

The [search](scripts/LowBillMix2752.py) tests 4 · 3 · 5 · 3 = 180
choices. F and D vary independently of unchanged Walk, R or RP. Pick at most one interior
change and choose unchanged late, E or E with M. R and RP include
respectively 783.47969 and 340.13714 seconds of fees against a baseline that
omits fees. Require a positive spend and no increase in any of
the three totals. Of 50 passing choices, fifteen survive comparison
by componentwise dominance. For each of D, R, RP, D+R or D+RP, take
E and M and one of T, F with T, or F with S.

| Selected combination | Δ μG (approx.) | Δ B | Δ s |
|---|---:|---:|---:|
| F + S1 + E + M | −3.617285 | −962369 | +1.63192 |
| D + T + E + M | −5.965862 | −946465 | −153.151736 |
| F + D + RP + S + E + M | −3.626852 | −826465 | −63070.598876 |

The first row is a near miss on time. S instead of S1
saves another 0.31832 seconds and 4096 bytes while using less
margin. The second row shows a tighter interior proof covering a
looser retained bound. The third has the largest time saving
among survivors. Its G4 share still fails the dense time budget.
All listed byte savings require the shared late banks to be
present. No package here demonstrates compliance with the gates.
