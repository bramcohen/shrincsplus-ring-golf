# The stride-8 interior price

The recommended row is **q16_early** in [Plans.csv](Uniform2754ChainRimPostLagPlans.csv). Its forecast uses 1,794.746010 μG for the outside component, saving 102.526456 μG against the all-load [stride-16 forecast](Uniform2754ChainRimPostLagTotals.csv) and 171.058413 μG against the 1,965.804423 prefix reference. These comparisons overlap. A smaller total is better. This does not establish the budget of the surrounding construction.

Each window starts 8 positions after the previous one. The 124 probes include every original stride-16 probe at the even indices. In Lean, `Fine8.toCoarse` preserves the original four-marker lower bound. The marker recurrence uses the actual width of each group. At early times j ≤ 23 the duration is 11 throughout, so the product of rates depends on the length of a path alone. This lets each geometry use a single table of integer path counts. The proof allows prices above 1 at internal nodes. Dropping the internal cap has no measurable cost in these rows, and the exact rational root is checked against the original upward-rounded ceiling.

## Choosing the rows

| Plan | Active geometry | Saving vs stride 16, μG |
|---|---|---:|
| q28_first22 | 28 at j ≤ 22 | 37.702235 |
| q25_first23 | 25–28 at j ≤ 23 | 61.441943 |
| q16_early | 16–27 at j ≤ 23 and 28 at j ≤ 22 | 102.526456 |
| all | Every load and age, exploratory | 124.565157 |

All unselected cells retain the stride-16 multiplier. The q28 j=23 price can reuse the q27 width-31 witness. The selected 14-group plan deliberately leaves this one cell on stride 16 for exact agreement with the published row. The four-load variant includes it. Each row in [Bands.csv](Uniform2754ChainRimPostLagBands.csv) uses the key (load, max(23,j), width). Ceiling columns are exact decimal integer numerators over 10^50. Treat them as text when importing into a spreadsheet. State and edge totals refer to the Python dynamic program, not Lean time.

## Lean interface

Use `Uniform2754ChainRimPostLagGuard` to import both early-price routes. Within the existing `Repair` namespace the multiplier for q16_early is `Narrow.Fine8.early n j`. The ordinary and retained-suffix bounds are `Interior.guardEarly` and `Interior.Keep.guardEarly`. The corresponding local schedule lemmas are `Interior.Traffic.scheduledEarly` and `Interior.Traffic.scheduledSuffixEarly`. These replace the group table argument directly. Use `Interior.Traffic.scheduledFour` and `Narrow.Fine8.four` for q25_first23. The generic `scheduledPick` still exists for choosing arbitrary grids, but it retains the recursive definition of their prices.

`PathPrice` prices a bound on path counts through degree 28. `Pack` proves that one integer per entry with radix 64^29 gives those counts from local congruences modulo (64^29)^29. The maximum allowed fanout is 64. Each width module constructs rows with `eval%`, then checks the actual equations and fanout for all 124 rows with `decide +kernel`. The corresponding price module checks the exact root inequality. The Python [path audit](Uniform2754ChainRimPostLagPaths.csv) uses 176-bit fields independently. Lean uses 174-bit fields. Both widths exceed the maximum 168 significant bits of a degree-28 coefficient before the leading bit.

Only the multiplier is checked here. The surrounding post, activation, suffix and mixed scenario inputs remain subject to the assumptions in the [lag study](Uniform2754ChainRimPostLag.md). The all-load numerical forecast uses the same per-orientation minima as that study, scales each interior price by its ratio of ceilings, and leaves ordinary prices unchanged. No change is made to any input CSV.

## Reproduction

Start in this directory with the environment and completed 25-load inputs from the lag study.

```bash
P=Uniform2754ChainRimPostLag
python3 -B "${P}Stride.py" /tmp "${P}Stride.csv" 16,8,4,2,1 {28..4}
python3 -B "${P}Bands.py" /tmp "${P}Bands.csv" "${P}Plans.csv"
python3 -B "${P}Paths.py" "${P}Bands.csv" "${P}Paths.csv"
python3 -B "${P}Short.py" "${P}Bands.csv" "${P}Short.csv"
python3 -B "${P}Grid.py" 8
python3 -B "${P}Witness.py"
check_trial() {
  LEAN_RSS_LIMIT_KIB=11534336 bash alias29_test.sh "${P}$1"
}
for f in Grid8 Select PathPrice Pack; do check_trial "$f" || exit 1; done
for w in 37 32 31 30 29 28 27 25 24 23 22 21 20 18; do
  check_trial "W$w" && check_trial "W${w}Price" || exit 1
done
for f in Four Early Suffix Guard; do check_trial "$f" || exit 1; done
```

## Alternate q28 price

[NarrowPlans.csv](Uniform2754ChainRimPostLagNarrowPlans.csv) compares matched plans. Its `tariff_only_saving` subtracts the new total from the original total for the same geometry. The alternate uses the second age-10 row of `Uniform2754ChainCompactWindowClusterTop.py` at t = 12…35. It retains the first row at t = 11. The t = 12 envelope applies throughout the later interval, even where a separate fit at a later time would have a larger base. The unactivated base is rounded up to 12.40625, the activation increment to 27.03125, in units of 1/1024. The high-stress multipliers remain 2.8 and 1.4 respectively. The envelope is for the isolated calculation. Use on mixed or terminal histories remains a numerical proxy.

The isolated run links only the needed shared input data and writes new high-price and credit records separately. Use an empty destination. Keep the original replay intact.

```bash
N=/tmp/chainbinsNarrow
python3 -B "${P}Narrow.py" /tmp "$N"
python3 -B "${P}Replay.py" "$N" --workers 2 --parts high --loads 28
python3 -B "${P}Replay.py" "$N" --workers 1 --parts credit --loads 28
python3 -B "${P}Stride.py" "$N" "${P}Narrow.csv" 16,8,4 28
python3 -B "${P}NarrowPlans.py" "$N" "${P}Narrow.csv" "${P}NarrowPlans.csv"
```

## Remaining shorter durations

The additional 22.038701 μG under a universal stride of 8 consists of 0.353112 at q28 j=23, 0.387878 for early loads below 16 and 21.297711 for j=24…27. At these later times the duration and spacing depend on the token. [Short.csv](Uniform2754ChainRimPostLagShort.csv) tests a separate recurrence that keeps the spacing maximum independently per path length and uses a common upper rate per spacing unit. It forecasts 16.123022 μG of additional savings from shorter durations when applied only to beneficial rows. Taking only the five best cells gives 6.491938 μG, all at j=27 and loads 16–20. Merging only identical jumps instead is much cheaper to check, but recovers just 6.750019 μG across all later loads. Neither of these extra extensions has a Lean certificate here. They require new spacing checks.

## Whole-budget inputs

The same geometry with the alternate q28 price gives 1,791.936082 μG, a saving of 2.809927 against the original q16_early plan. The matched stride-16 comparison instead saves 4.472592. The two numbers cannot be added. [Targets](Uniform2754ChainRimPostLagTargets.csv) and [TargetsNarrow](Uniform2754ChainRimPostLagTargetsNarrow.csv) show every load, upward-rounded per load to 0.000001 μG.

The Lean arithmetic of `Lag.Targets.complete` and `Lag.TargetsNarrow.complete` sums these 25 targets, zeroes the first three small loads and inserts the signed offset 2,237.61 exactly once. The fixed edge has a checked 9.199 allowance and a separate hypothesis `Edge.late * 10^6 ≤ 910.307123395`. With no rebate, the resulting bounds on D1 plus retained are 3,523.587584105 for Targets and 3,526.397511105 for TargetsNarrow. Changing a load target is allowed as long as the new sum still fits. `Lag.pool` takes arbitrary targets and a different edge bound if required.

Supply the following proofs before counting either forecast.

1. For the ordered part, `Lag.Windows A` gives one price for each (age, orientation, load, shape, ticket). It consumes `Ledger.splitPhysical` through its eligible local prices and summed account invoices. `Lag.chain` discharges the pin comparison.
2. For the other part, `Lag.Residual Narrow.Fine8.early B` covers all remaining marker histories at each age, orientation, load and ticket. The checked multiplier is applied to B. The estimate that the maximum of the three normalized ordered templates supplies B still needs proof. The existing retained-suffix theorem supplies a different B.
3. For every load 4 through 28, sum both charges using `Lag.cost`, with the actual `Load.commonPrice`, target-ticket average, label multiplicity and orientation weights. Prove that sum below the corresponding target. The arithmetic on targets does not check these physical sums.
4. Supply the late edge comparison, the retained bound, and the common room inequality. The signed sum then has the exact form required by `ChainRim.signed`.

```bash
python3 -B "${P}Targets.py" --narrow
for f in Load Targets TargetsNarrow Quote Integrated; do check_trial "$f" || exit 1; done
```

The 28 width and price modules used 1,284.37 CPU seconds in aggregate on the development host. Maximum RSS among those modules was 10.164 GiB. A two-worker schedule needs to respect simultaneous memory. This timing excludes the shared symbolic lemmas.
