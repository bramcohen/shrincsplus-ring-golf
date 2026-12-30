# Sharing the 2,752 interior tariffs by coverage and six degrees

## Approach

Compute one tariff per distinct polynomial input. Keep every
slot, donor and charge unchanged. Prove the tariff equality
before substituting a representative. This applies to the
older slot checks and the closed arithmetic of InteriorSlotCost2752.

## Estimate

For 4 ≤ q ≤ 28 and sites 0 through 35 there are 204 distinct
load and coverage pairs, 45 coverages and 48 exact tariffs.
Only three coverages have multiple variants.

| Coverage | Last two varying decisions (entries 4 and 6, one-based) | Loads |
|---|---|---|
| 214 | 0,1 | 27 |
| 214 | 1,1 | 26 |
| 220 | 1,1 | 24,26 |
| 220 | 1,2 | 22,23 |
| 221 | 1,1 | 28 |
| 221 | 1,2 | 21,22,23 |

At 37–44 s per full tariff check the saving before the cost
of comparing degrees is 5,772–6,864 s. At most 48 full checks
remain, about 30–35 minutes. This extrapolates the load-21
measurements in BandTransportCost2752.md on branch
bramcohen/opus-h1-band3. Run
`python3 -I -B docs/reduction/scripts/InteriorTariffShare2752.py`
for both the degree census and an independent comparison of
the complete Python tariff tuples.

## Math for the proof

Only choose in leaf reads q. In split the first weight is 128
and the second is 64. Write a and b for their multiplicities.
Here 192 < c ≤ 256. At a = 2 the remaining coverage is zero,
so there are no degrees to compare. At a = 0 use b = 0,1,2,3
and at a = 1 use b = 0,1. Later b either exhausts the coverage
or fills the four positions. For these six leaves compare

    choose K q (c−128a−64b) top (4−a−b)

with top equal to 128 for a positive, else 64 for b positive,
else zero. At fixed coverage, equal choices give equal leaf
updates on any accumulator. Induct on split fuel. At an internal
node compare the two folds using the same running accumulator
and stop bit. If stopped, both leave it unchanged. Otherwise
apply the induction hypothesis at the child. The zero-coverage
and four-position updates are independent of q. The full
polynomial and then the entire tariff agree, including order
of the surviving packed rows.

## Lean cost plan

Use a Boolean test following the same fuel, excluding the
term accumulator. At an internal node test all branch indices,
including any skipped after the stop, since those children have
zero coverage. The theorem is generic in K and c. Evaluate the
degree test on representative pairs once, sharing small and
possible within a declaration, then rewrite tariffs by the
generic theorem. Never unfold tariff at the individual price
calls. No comparison of expanded matrices is needed.

### Total lookup

Select the least q in each class. Omit singletons. For every
other load in each class map (q,c) to the representative load.
Outside this finite map leave q unchanged. A successful list
lookup supplies a member of the list, so an all-test of the
156 entries gives tariff equality on every input, even if the
calling proof has not yet established coverage membership.
In particular tariff at the representative can be substituted
as a function of c, with no change to inputs off the plan.
Group the all-test into chunks if required by kernel memory.

The one-file check of all 156 substitutions took 13.9 s of
profiler type checking and 3,285,248 KiB peak in Lean 4.33.1.
`Uniform2752InteriorBandTariff.representative_eq q c` has no
premise. It rewrites `tariff TK q c` to
`tariff TK (representative q c) c`. The script also checks the
complete literal map against the independently computed classes.
