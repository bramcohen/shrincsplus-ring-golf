# Per-process headroom and partial proof timings at 20 GiB

**Peak update.** Withdraw the memory feasibility inference. See
[WholePressure2752](WholePressure2752.md) for omitted observations.

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WPS378 | 2 high | astra-w20 | WholeSpan2752.py 13 MiB | 0 | +59392 | −1306.60 |
| WPS379 | 2 high | astra-w20 | same 16 MiB | 0 | +59392 | −1297.20 |
| WPS380 | 2 high | astra-w20 | same 25 MiB | 0 | +59392 | −1287.80 |

Replace WPP378. Each includes the same 29 split allowances.
Only launch savings from 517 at 9.40 s. Do not stack T20 cuts.
Keep all PC and parent edits. Prefer WPS380 for the partial
test. WPS378 leaves room for two extra launches.

## Why repack

With WPP378 held fixed and two workers, add 1, 2, 4, 8, 16,
32 MiB to each process peak and redispatch at 20 GiB.
Weighted finishes rise from 9463 to 9608, 9777, 10206,
11586, 14587, 17930. A small charge can invalidate many
overlaps. Repack with h MiB subtracted from the ordinary
3 GiB incremental limit and charge h on **every** resulting
process including oversized singletons. If actual peaks exceed
the unpadded estimates by at most h each, then on any active
set the actual sum is at most the sum admitted. The hypothesis
requires measurement. This observation gives no protection
against underestimated durations or greater memory errors.

## Reprice the schedule

Use NonceTimeSpan2752 at 86febb2f9. Distribute 27452.08 s
over 589 PC names by its four subtotals. Place the same
10380 residual bodies by TR14 or flat, then 9.40 per launch.
Use its remaining-path dispatch rule with a 20 GiB active
budget, breaking ties by smaller bundle ID. Compare wall s
and two-worker utilization for this partial workload.

| Plan | Member cap | TR14 wall | Use | Flat wall | Use |
|---|---:|---:|---:|---:|---:|
| WPP378 | 72 | 25889.25 | 93.16% | 21619.31 | 92.47% |
| WPS378 | 64 | 25237.75 | 95.57% | 21029.56 | 95.06% |
| WPS379 | 72 | 25225.01 | 95.63% | 21011.75 | 95.17% |
| WPS380 | 64 | 24927.43 | 96.79% | 20743.88 | 96.42% |

WPS380 improves both partial walls despite two more launches.
Selection used the same sample for evaluation. Search caps
56, 64, 72 and integer pads 8 through 28 MiB. This is a
sensitivity. C56 still leaves 24211.115204 CPU s unplaced.
Adding it gives 72467.73 TR14 CPU s for WPS380, already
above two workers for ten hours even with perfect scheduling.
Flat gives 64213.00 CPU s before replay. The partial utilization
cannot be carried over without locating the missing work.

## Reproduction

Use WholeSpan2752.py with the WholePacked2752 arguments for
WPP378, omitting the optional stem before --shard. Append
an output stem and ProductTimes.tsv from NonceTimeRank2752
after the options. Add --sweep before the stem for the search.
The TSV uses WholePacked columns, padded peak and original
proxy times. Recompute wall for each model. Output SHA256
in WPS order

    c1d94f75e3fe22bb135f27a05810b6960d12bfe53021b7df1934108cf691870c
    a693940c8a2dddcc0b1d5ff47015f481bb506d9b0b5271d0a77cfaaf1cd93bc5
    954bedb419ae2f2181c5d7b9e3078aeb94302d694ce6d1488aa6dbb9e9196c30
