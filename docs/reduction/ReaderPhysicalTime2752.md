# Distinguishing queue elapsed time from process cost in SignMenu

Supplement to ReaderPhysicalEstimate2752, group 3.1.1 only. These
are observations from existing logs. They cannot replace the clean
verification run or justify a smaller allocation by themselves.

## Sampling rule

Keep R's source e7a71f21ac6fc301420e3bf771ce35645f1c60d5. Compare
the three R jobs to 20261230T175037-primary-h1menu15. Match the
entire sibling .lean file of each SignMenu log to its src Git blob
at that revision. Require the sibling olean, no error line, and
one real/user/sys timing triple. All 20 R observations come from
P-20261230T150400-primary-a5lower2. The other job adds one new file,
SignMenuRouteKeyed, with 7420 bytes, 32.21 real, 3.60 user, 6.13
system seconds and 6415237120 B maximum RSS. Omit unmatched files.
The two samples overlap on 18 files totaling 115807 B.

| Selection | Files | Real s | User s | System s | User + system s |
|---|---:|---:|---:|---:|---:|
| Original R | 20 | 771.87 | 72.89 | 121.16 | 194.05 |
| h1menu15 | 19 | 926.12 | 69.90 | 111.18 | 181.08 |
| Shared files in R | 18 | 713.18 | 64.95 | 109.69 | 174.64 |
| Shared files in h1menu15 | 18 | 893.91 | 66.30 | 105.05 | 171.35 |
| R plus RouteKeyed once | 21 | 804.08 | 76.49 | 127.29 | 203.78 |

The last line covers 152900 B and the maximum observed RSS stays
6438633472 B. The retained 21 logs contain 86 printed axiom lists.
Their union is propext, Classical.choice and Quot.sound. This
observation is about those SignMenu declarations alone. It says
nothing about pending Reader declarations.

## Consequences for the ledger

On the common set real time rose by 180.73 s while process CPU
fell by 3.29 s. Individual movements have both signs. For example,
RouteFirst moved from 12.73 to 50.51 real seconds while RouteSecond
moved from 44.52 to 13.03. Identical module bodies do not imply
identical scheduling, dependencies or resident pages. In particular
do not deduct the queue's load-slot waiting field from real time.
In h1menu15 Parameters2752 reports 631 s waited but just 61.77 s
real. That deduction would give a negative run time.

Taking the faster real observation separately per module as in R
gives 694.29 s for the union, still 204.29 s above the joint
490 s allowance. The analogous minimum CPU sum is 193.57 s, using
potentially different runs. Neither is a bound on the final run.
Do not add the two samples or add this supplement to R.

A useful feasibility check is to retain the original observations
plus RouteKeyed and suppose their effective CPU fraction in a
serial schedule is f, so their combined elapsed time is 203.78/f.
If other work in 3.1 costs T seconds, feasibility in that model
requires T < 490 and f ≥ 203.78/(490−T). For T = 0, 100, 200
the thresholds are approximately 41.59%, 52.25%, 70.27%.
The observed fraction 203.78/804.08 is about 25.34%. Even at f = 1
the other 16 SignMenu and 53 Reader files plus replay would have
286.22 s together, or at most 4.15 s per file on average before
replay. This scenario assumes unchanged CPU work and serial
execution. It is not a claim that f is bounded by one in an
arbitrary multithreaded verifier.

Prioritize measuring the final reachable set and the repeated cost
of loading it. In the 21 retained observations system time is
127.29 s, but one cannot count all of it as removable by bundling.
Compare the same retained declarations in source order with and
without a proposed bundle on the target verifier. Charge its actual
load, export and replay, and check the process-group peak. Until
then keep the joint budget unchanged and report the overrun.
