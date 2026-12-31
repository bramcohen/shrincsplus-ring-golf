# Separate startup latency from speed on paired pilot runs

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WSP | 2 high | astra-w20 | WholeSpeed2752.py | 0 | 0 | 0 credit |

Use WSF189, WSR283 and WSR499. One process at a time with
two available CPUs. No comparator, queue contention or added
work allowance. These necessary conditions give the pilots
a target without presupposing the speed of a single proof.

## Startup held fixed

Let B be body CPU seconds, n the number of launches and ℓ
elapsed seconds of nonoverlapping startup per launch. Use
ℓ = 9.40 as a scenario. Effective body cores v must be at
least B/(36000−nℓ). For flat C56 also bound the effective
cores of mandatory singletons assuming the rest achieve two,
using WholeSerial's H of 9191.855 or 19941.022 seconds.

| n | Startup wall s | Flat body cores | Flat singleton cores | TR14 body cores |
|---:|---:|---:|---:|---:|
| 189 | 1776.60 | 1.771916 | 1.081544 | 2.013118 |
| 283 | 2660.20 | 1.818877 | 1.207036 | 2.066471 |
| 499 | 4690.60 | 1.936830 | 1.819534 | 2.200481 |

## Body speed held fixed

For D seconds of singleton body work using at most one CPU
and other work using both, 2nℓ + B + D ≤ 72000 is necessary.
Take D = 0, 6774.91 for the nine successful WholeAsync donors,
or 8100.13 with the failed E placeholder also serial. Maximum
ℓ in seconds, rounded down to four decimals

| n | Flat D = 0 | Flat nine | Flat nine + E | TR14 D = 0 |
|---:|---:|---:|---:|---:|
| 189 | 30.0502 | 12.1272 | 8.6213 | 8.2123 |
| 283 | 20.0689 | 8.0991 | 5.7577 | 5.4845 |
| 499 | 11.3817 | 4.5932 | 3.2654 | 3.1104 |

TR14 with the nine serial donors fails even at zero startup.
Launch CPU and wall latency can differ. System time need not
be entirely startup. If replay needs R seconds in series,
replace 36000 by 36000−R.

## What two timings identify

Under an ideal model of equal startup a and unchanged proof
work b, elapsed times t₁ = a + b and t₂ = a + b/v satisfy
v = (t₁−a)/(t₂−a). For t₁ > t₂ > 0 and 1 < v ≤ 2,
the possible a form exactly [0, 2t₂−t₁]. A negative upper
endpoint refutes the model. Indeed multiply through by the
positive denominator to get the upper bound. Conversely any
a in the interval gives positive b and v in range. For
example t₁ = 30 and t₂ = 20 allow a = 0, v = 1.5 or
a = 10, v = 2. For target r > 1, v ≥ r requires
(r−1)a ≥ r t₂−t₁. A positive common startup does not by
itself imply speedup.

Record elapsed, user, system and peak separately for each
successful pilot and thread count. Compare user plus system
to elapsed for occupancy and compare CPU totals across the
pair for work inflation. A same-header empty-body control
at each thread count can estimate the two fixed components
conditional on cache state. Keep warm and cold runs distinct.
If those components differ use their separate estimates in
the ratio. No inference about heavy singleton speed follows
from these three pilots alone given WholeAsync's source audit.

Run WholeSpeed2752.py without inputs. The script uses quoted
rounded body seconds as rational inputs. It hashes six rows
in table order, flat then TR14 within each n. Fields are n,
body and startup microseconds, required body cores, flat
singleton cores (zero sentinel on TR14), then three launch
caps in seconds, reduced rational strings, space-separated
with LF. SHA256
9e421ef0dd820f0b5875ebd7f70391e808eaa8f69c2efdedf4aea537f6c58bb7.

## Scoring the queued runs

Use WholePilotReport2752.py with three fresh queue job directories
in B003, B032, B009 order, once per thread count. Select the
first successful fresh compile of each under MeasurementProtocol2752
at 7804c3cce. Record the revision, order, thread count, cache
conditions and failed attempts separately. A historical failure
can leave a complete-looking time line. The script checks the
pinned pilot hashes, olean presence, job completion, timing
multiplicity and all 21, 60 and 66 axiom reports. It prints
the reports for review. Incomplete or unexpected logs require
manual inspection and do not produce a triple score.

Use the original single-thread comparison for the preregistered
test. For each bundle independently floor user minus 3.00
and system minus 6.40 at zero. Sum both coordinates over all
three bundles and compare by absolute error to 74.82 and
248.12 seconds. A second thread count is a separate sensitivity.
Do not combine the fastest coordinates from different attempts.
The --self-test option checks clipping, parsing and the rejection
of abnormal or ambiguous logs. No new Lean result is claimed.
