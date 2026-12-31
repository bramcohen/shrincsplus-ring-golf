# How much process memory must narrower imports recover?

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WPE | 2 high | astra-w20 | WholeExternal2752.py | 0 | 0 | 0 credit |

Use WPT670 unchanged with the seven-header W22.I3 sensitivity
at 0a92e9c62. Keep its +8000 B reserve once. Grant a uniform
upper bound x bytes on peak relief per affected process,
with zero on the other three. Take any unplaced C56 charges
inside the fixed graph. Even under these assumptions the
isolation test excludes ten hours unless x reaches

* **826611712 B** with no CPU saving, or
* **749012992 B** with the entire 0.53 s credit on each
  affected launch including isolated launches.

These are necessary thresholds. Mapped file lengths and mixed
job medians do not establish RSS savings for a paired run.

## Integer cut

Use WholeExternal2752.py as WholePrune2752.py, adding
--external=FILE before the output stem. FILE is the per-name
table from NonceTimeExternal2752 with SHA256
fd32da64eb1a57de3643b6594c6cda7c87924986ca05c098b586c437fd5d7dea.
Propagate the viaMathlib flag by union through bundle members
and parents. This reproduces 667 affected bundles.

For each incomparable pair put e equal to its positive excess
over 20 GiB and k the number of affected endpoints. A feasible
overlap requires e ≤ kx. Thus the first possible x is ceil(e/k),
using zero for zero excess and infinity for k = 0 < e. Take
the minimum over partners for each job. Below this minimum
its entire time is idle on the other worker. This is monotone
in x, so it suffices to examine distinct minima. At each
breakpoint grant all permitted memory relief and deduct the
assumed time credit from both total and isolated work, once
per affected job in each sum. Extra time on existing jobs can
only raise the resulting bound.

| Credit s | Last failing breakpoint B | Wall lower at that point s | First nonexcluding B | Newly possible pair |
|---:|---:|---:|---:|---|
| 0 | 749012992 | 36159.74 | 826611712 | B198 B192 |
| 0.53 | 507656192 | 36051.66 | 749012992 | B063 B153 |

Lower bounds round down. B198 is FullLowShape4, B063 is
TopAllowanceRows. For the first case the two processes need
1653223424 B combined relief for that pair. For the second
they need 1498025984 B. Other pairs can be tested directly
with measured reductions. Reordering alone cannot make an
incompatible pair feasible. Repacking changes the thresholds.

The no-credit partial flat dispatch takes 26002.28 s with x
zero, 24922.34 at 512 MiB and 24677.72 at 1024 MiB if every
affected process receives the full reduction. These partial
times omit 24211.115204 CPU s. No integrated pass follows.
