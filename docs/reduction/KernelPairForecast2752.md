# Kernel check pairs and the full-route forecast

The 17 pairs measure process time on macOS. In all pairs the source
matches after removing the option line and the traces outside the
modified probe set agree. The true arm skips kernel checking during
the build. The comparator still checks the exported declarations.

| Family | Pairs | Real seconds, false → true | CPU seconds, false → true | User seconds, false → true | Max worker RSS bytes, false → true |
|---|---:|---:|---:|---:|---:|
| High | 10 | 2718.75 → 1636.10 | 2391.96 → 1306.28 | 2060.10 → 1189.79 | 12531236864 → 6586073088 |
| Load | 7 | 3394.75 → 1090.35 | 2681.15 → 1045.26 | 2561.10 → 995.71 | 13935329280 → 6982975488 |

These are sums of process durations and maxima of individual RSS.
Using the positive difference in clipped user time per pair, the 17
pairs supply a direct replay proxy of 2,452.11 seconds. Pooled, the
proxy is 53.65% of full clipped user time in this sample. Within the
sampled strata it is 1.17% for High generators, 99.79% for High Steps,
20.21% for Load A and 100% for Load Stages. The last figure follows
from clipping each observed skip user time to zero after subtracting
3 seconds. It is sensitive to startup accounting.

## Partial route

Start with the 1,035 successful int3m/n process logs after excluding
failed or incomplete traces. Average repeated timings by module.
For the rest of the 9,211-module Pack41 inventory use 765 historical
trace matches and 7,852 imputed bodies. Of the 8,963 assembly names,
485 have fresh process times, 631 have historical trace matches,
7,066 are imputed and 781 lie outside this inventory. All 17 pairs
are in the assembly list by name.

Charge the measured skip body and the paired proxy once for a paired
name. Use the stratum ratio on other observed members of the four
strata. For the remaining names the pooled estimate applies 53.65%
to clipped user time or the full body imputation. In the family-only
case attribute zero additional replay to those names. Schedule the
helpers on two slots with 20 GiB of combined worker memory screens
and 4 GiB reserved. Keep the original launch allowance.

| Grouping and replay assumption | Build wall s | Serial replay proxy s | Total before export s | Margin to 36,000 s |
|---|---:|---:|---:|---:|
| Pack41 pooled | 19,928.40 | 38,089.92 | 58,018.32 | −22,018.32 |
| Pack41 family only | 32,053.57 | 20,374.29 | 52,427.86 | −16,427.86 |
| Timed41 pooled | 16,677.46 | 38,089.92 | 54,767.38 | −18,767.38 |
| Timed41 family only | 27,924.82 | 20,374.29 | 48,299.12 | −12,299.12 |

The evidence ledger has SHA256
`6e70f5266222fb017ec195d96070e78d3fe90aaa4d5c47630d054fde188362a9`.
The gate table has SHA256
`dd7911a6302c8a616e1c5470b096bc19704e969886244487892a9e65c52b91b3`.
The coverage table has SHA256
`c3251ec98a0601b5b9a356db511333d3b449c448f66626e5e5f3cca246ef89d8`.
The grouping and memory admission describe a simulated schedule.

## Full route

Apply the four joint proof estimates from the [step census](StepCensus2752.md)
to the updated stages in [ScopeBridge2752](ScopeBridge2752.md).
Remove the fourteen displaced tags totaling 42,128 B and 35.666
checked CPU seconds. Add 273,000 B and 169.5 checked CPU seconds
centrally. Use the same low and high adjustments as the census.
Keep the full forecast’s phase assumptions. The new pairs are
selected import-heavy modules from two families and measure neither
the full-route export nor its comparator run.

| Full submission | Central | Low–high |
|---|---:|---:|
| Source bytes | 74,861,779 | 45,509,410–119,509,991 |
| Packaged build CPU s | 174,272 | 91,164–389,728 |
| Export CPU s | 74,688 | 24,863–458,504 |
| One comparator replay CPU s | 74,688 | 24,863–458,504 |
| Total CPU s | 323,648 | 140,889–1,306,737 |
| Wall s on two CPUs | 250,163 | 96,238–1,198,070 |

The main census at `6f99f9bd6` applies those same four changes to
the earlier proof stages, yielding 250,210 wall seconds and
323,710 CPU seconds centrally. Both ranges are scenarios.
Measure the exact packed artifact with the complete verifier.

W17.PK6 · stage 2 · astra-w17 · evidence above · 0 μG, 0 production B,
0 measured end-to-end seconds saved.
