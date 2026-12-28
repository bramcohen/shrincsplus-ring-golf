# Separate checks for the pooled terminal prices

## Approach

Compute the pooled prices once for each date and load, then check
the invoice sums using upward-rounded versions of these prices.
This separates the memory needed for the packed recurrence on a
single date from the memory needed for four invoice sums.

## Estimate

The [replay](scripts/late_direct_rounded_pool.py) uses 14 significant
bits on the 52,932 pooled prices. The 264 integer literals take
235,762 bytes. The direct total becomes 723,140,559 ticks, leaving
469,194 under the shared direct allowance. The combined total is
1,197,539,527. The state sets and table sizes are unchanged.

## Math for the proof

For each load n and date, choose a nine-bit shift b. After the first
nine bits, position j(j+1)/2+s contains an eighteen-bit code for
s ≤ j ≤ n. Zero means zero. A nonzero code 8192q+t, with t < 8192,
means (8192+t) times 2^(b+q). The replay chooses b one less than
the smallest unrounded shift and verifies every decoded value.

The kernel only needs to compare the packed recurrence at (s,j−s)
with this decoded value. Taking j to be the smaller of n and the
sum of the terminal population and the extra count gives the
coarse invoice index. The charge bound is monotone in each such
price, including the maximum used in the tail. A date-specific
bound therefore suffices before combining the four dates.

## Scalar and source

This is the scalar used by `LateDirectSixFees`. The earlier
[degree-six replay](LateDirectSix.md) gives the baseline before price
rounding. The change affects 29 of the 66 high numerators and 13 of
their tick ceilings. All 1,221 opening terms use the same constant
polynomial calculation as in [the opening check](LateDirectRoot.md).
The largest raw value still has 1,921 bits.

Regenerate the scalar, the packed data and the per-load checks from the repository root.

```
python3 -I -B docs/reduction/scripts/late_direct_six_fees.py > src/LateDirectSixFees.lean
python3 -I -B docs/reduction/scripts/late_direct_cells.py
python3 -I -B docs/reduction/scripts/late_direct_checks.py
```

## Time and size ledger

* The initial forecast was 2.53 thread-hours before setup and extra splits.
  The estimates in CPU seconds are 5,053 for frame rows, 2,571 for
  prefix rates, 239 for terminal rates, 27 for level checks, 563 for
  pooled and detailed terminal recurrence checks and 644 for invoice
  sums. The frame estimate scales seven guarded load-20 sample ranges
  by their corresponding row counts. The terminal estimate uses
  separate date and sum pilots. The retained invoice timings in the
  partitioned checks exceed that estimate. See the measurements below.
* Source size is 4,273,042 bytes for the late direct Lean files through
  the packed frames, including 2,634,309 bytes for the new directory
  and load files. The budget is 4,800,000 bytes, including the remaining
  check declarations. Count with `wc -c src/LateDirect*.lean`.
* With the [partitioned checks](scripts/late_direct_checks.py) and
  the index reductions below, the late direct Lean source totals
  4,664,498 bytes. This leaves 135,502 bytes within the source budget.
  The per-load state, date, charge and assembly files contain 3,606
  theorem declarations, including intermediate endpoints. A fresh
  replay reproduced the directory, 22 frame files, 88 per-load check
  files and the final assembly file. Reproduction checks the source
  bytes. The kernel checks determine acceptance.

## Reusing price calculations

On load 20, the pooled invoice check for block eight took 22.92 seconds
of kernel checking across two ranges. Reducing the price indices to
numerals before doing the lookup gave 7.99 seconds on the same ranges.
These measurements cover one block and exclude module setup.

The detailed terminal recurrence uses the state only through x, y+z,
the indicator of a nonzero x tag and the sum a of the indicators of
nonzero y and z tags. Replace the state in that recurrence by

    (0, x, y+z, 0, badge(tx), min(a,1), a−1).

The x indicator is unchanged by a second application. Since a is zero,
one or two, the two new indicators sum to a. Thus all strip lengths and
numbers of marked entries agree, and each summand and its fit test agree.
Keep the original state for the two grid products. For the pooled prices
the only change is to evaluate the row and column indices explicitly
before taking a slice or a maximum. The identity for the index evaluator
therefore gives equality for both invoice checks, at every pair of
partition endpoints.

## Lean results and measurements

The final assembly in [LateDirectChecked](../../src/LateDirectChecked.lean)
uses loads 7 through 28 at widths 16, 32 and 64. For each of these 66
cases, `Rows.Six.verified` bounds the direct charge by the fee of its
numerator. The theorem `Rows.Six.weighted` gives the 723,609,753 cap
assuming the low-load charge inequalities for loads 3 through 6.
The final probe checked `loads`, `verified` and `weighted`. Each used
only `propext`, `Classical.choice` and `Quot.sound`. All 3,606 state,
date, charge and assembly declarations were probed separately in
the per-load builds.

The following measurement counts one passing compilation of each
of the 254 LateDirect modules needed by the final assembly. Each
process ran with a single Lean worker. The sum includes module
startup and excludes the probes, other dependencies, failed builds,
repeated builds and the Python replay. These are local measurements
of the individual modules across isolated builds with dependency
reuse. They do not measure the elapsed time of a full contest build.

| Modules | Count | User seconds | System seconds |
| --- | ---: | ---: | ---: |
| Invoice checks | 22 | 6,999.61 | 425.70 |
| State checks | 22 | 5,600.37 | 163.59 |
| Date checks | 22 | 871.39 | 192.25 |
| Packed frames | 22 | 32.57 | 74.35 |
| Per-load assembly | 22 | 52.88 | 73.40 |
| Pooled rate checks | 5 | 2,280.59 | 134.40 |
| Prefix rate checks | 6 | 352.76 | 29.03 |
| Other required modules | 133 | 882.40 | 1,851.95 |
| **Total** | **254** | **17,072.57** | **2,944.67** |

The sum of user and system time is 20,017.24 seconds, or 5.56
CPU hours. This exceeds the three-hour allocation by 9,217.24
seconds. The sum of individual elapsed times is 25,136.66 seconds.
The largest recorded resident set among those compilations was
8,096 MiB. For loads 26 through 28 the generator limits date scans
to three population rows per reduction. Each piece starts at the
previous endpoint and the final endpoint remains n+1.
