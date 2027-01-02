# Calibrating the unit of work for section 4

W21.93 supplements W21.92. This checks the conversion from
census rows to theorem counts independently of timing.
No incremental cost or savings.

Take StepCensus2752 at 782f528e2. Select the 87 stage 5
section 4 rows with evidence starting ReaderMeasure or
ReaderInstalled and citing 113930c70. Compare exactly that
source revision. Group equal evidence strings and count
each module in either source family mentioned there once.
In those modules match the last component of each theorem
name as a whole word against the evidence citing that
module. Count the distinct pairs of module and theorem.
A leaf is a row with no children in the entire section,
regardless of their stage. The following is reproducible
by python3 -I -B docs/reduction/scripts/ReaderStepUnits2752.py.

| Family | Rows | Leaves | Evidence strings | Rows naming theorem | Distinct named theorems | Cited modules | All theorems there | Defs there | Raw B there |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Measure | 42 | 22 | 18 | 41 | 22 | 19 | 59 | 42 | 45074 |
| Installed | 45 | 23 | 18 | 38 | 17 | 17 | 55 | 25 | 75370 |
| Total | 87 | 45 | 36 | 79 | 39 | 36 | 114 | 67 | 120444 |

For example four rows cite prepared. Two rows share
exchanged_rep, twice and stable. The eight unmatched rows
comprise one definition placement and seven module-level
citations to Fill/Producer and FirstOrder/OfferOrder.
The match counts are lexical observations. They do not
measure proof dependencies or certify a stage 5 proof.

## How to use the rates

One theorem per census row cannot be an identity. Pricing
only the explicitly named theorems gives 39/87 = 0.448 per
row, or 39/45 = 0.867 per leaf. Covering entire cited
modules gives 114/87 = 1.310 per row or 114/45 = 2.533 per
leaf. Choose a single denominator before converting.
These two sensitivities answer different questions. The
first skips supporting declarations and unnamed work.
The second includes unrelated work in a cited file and
omits work in uncited files. Neither gives a guaranteed
bound. Avoid multiplying an already deduplicated list
of exact Lean statements by either factor.

The cited files use 45074/59 = 764 B per theorem in Measure
and 75370/55 = 1370 B in Installed, rounded to whole raw
bytes. The pooled 120444/114 = 1057 B exceeds the timed
reference of 755 B. For substantial Installed wiring use
its own byte density as a separate high-size case even
when CPU rates come from Read or Compare. Apply a size
ratio to raw bytes once.

For comparison, all 139 files in the two families have
441 theorems, 254 defs and 502048 B. This recovers the
inventory in ReaderMeasureBudget2752. Charging all 441
to the cited rows would assign every alternative and
uncited helper to that subset. Do not extrapolate such
a ratio or add this inventory a second time.
