# Replaying the interior band certificates

The checked-in plan encodes a menu choice per width, load, branch and
first date. Each of the 75 rows contains two base-six integers, one for
each branch. The least significant digit corresponds to date zero. The
generator checks the SHA-256 of all 3,825 selected digits in
[the frozen plan's group order](Uniform2752InteriorFrozen.md).

Run from the repository root with the same Python environment as the
[grid replay](Uniform2752InteriorFrozen.md). The four shards may run in
parallel. The commands below leave all scratch files outside the checkout.

```sh
set -eu
work=$(mktemp -d)
driver=docs/reduction/scripts/Uniform2752InteriorBandTicks.py
plan=src/Uniform2752InteriorBandPlan.lean
for shard in 0 1 2 3
do
  python3 -IB "$driver" --plan "$plan" --work "$work" --shard "$shard"
done
python3 -IB "$driver" --plan "$plan" --work "$work" --emit "$work/src"
cmp "$work/Uniform2752InteriorBandTicks.sha256" docs/reduction/scripts/Uniform2752InteriorBandTicks.sha256
(cd "$work" && shasum -a 256 -c Uniform2752InteriorBandTicks.sha256)
shasum -a 256 -c docs/reduction/scripts/Uniform2752InteriorBandTicks.sha256
```

To start from the optimizer, pass its unrounded plan file in place of
the Lean source throughout. Use the budget of 2,516,582,400 ticks.
The generated plan and all proof modules should have the same digests.

## What is certified

* `Uniform2752InteriorBandPartition` assigns every valid path to exactly
  one cap, including paths with no adjusted exits. `schedule_sum`
  preserves the full path sum pointwise.
* `Uniform2752InteriorBandSchedule` commutes the two averages with the
  finite sum over matching paths. `PathsAt.compare` accepts an upper
  price per path and a bound on their sum.
* The 25 `Uniform2752InteriorBandTicks_q*` modules compare natural
  numbers after clearing the positive denominators. Each numerator
  is measured in units of `1 / (u^q · 2^200)`. The tick allowance is
  rounded up separately for each band.
* `Uniform2752InteriorBandTicks` combines 2,526,828,315 nonspill ticks
  with the 3,752,528 spill ticks already charged across the 75 rows.
  `Bands.joint_of_schedules` uses this sum of 2,530,580,843 ticks.
  It still requires nonnegative schedules, coverage on
  `interiorD ∧ Helpers.A`, and the per-band average bound `hX`.
  Justifying the rounded sieve tables belongs to the proof of `hX`.
  The tick inequalities alone do not certify those tables.
