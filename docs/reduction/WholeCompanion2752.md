# Pair the six FullLow shape proofs

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WPC674 | 2 high | astra-w20 | WholeCompanion2752.py 0 MiB | 0 | +59392 | +1475.80 |
| WPC679 | 2 high | astra-w20 | 25 MiB | 0 | +59392 | +1522.80 |
| WPC687 | 2 high | astra-w20 | 64 MiB | 0 | +59392 | +1598.00 |

Replace corresponding WholePrune rows. Relative to 517 launches,
including the same split allowance only. Reprice four extra
headers and scopes on actual code. No timing credit.

## Common boundary

Run WholeCompanion2752.py with WholePrune2752 arguments.
All six FullLowShape files have exactly FullLowDefs as parent
and FullLowV2 as sole user. Remove all six from their bundles,
discard empty bundles and insert six singletons immediately
after FullLowDefs. This is a valid topological order because
the only incoming edge for each new job has just become
available and the common user is later. Other names keep order.
Recompute peak and parents per resulting bundle.

Reserve both workers. Run Shape4 alongside 0 then 1 then 2.
At the later finish run 5 alongside 3. Release both workers
when done. Every input to this block is available at entry,
and its only user waits until exit. Hence it is sufficient to
replace the block by one exclusive job of the combined duration
for dispatch. Check the two maximum pair peaks separately.
They fit through 64 MiB pad. At 128 MiB the second pair fails.

| Plan | TR14 partial wall | Flat partial wall | Flat isolated jobs | Flat forced idle s |
|---|---:|---:|---:|---:|
| WPC674 | 29810.81 | 25538.20 | 9 | 4842.42 |
| WPC679 | 30385.21 | 26006.23 | 27 | 5584.04 |
| WPC687 | 29894.99 | 25651.04 | 36 | 5895.24 |

The isolation columns use the original six singleton nodes
after splitting and before reserving either worker. WPC674
saves 464.08 partial wall s over WPT670. Its two exclusive
windows have lengths 686.57 and 555.38. The shorter lanes
take 672.89 and 320.21, wasting another 248.85 worker s
disjoint from the isolated jobs. If the missing C56 work
goes outside these windows in existing bundles, wall is at least

    (60640.995204 + 674 × 9.40 + 4842.42 + 248.85)/2
      = 36033.932602 s.

Even this repair therefore misses. Opening the second window
to another independent job after Shape3 could recover at most
235.17 s there. WPC679 and WPC687 fail on isolation alone.
