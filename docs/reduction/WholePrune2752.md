# Align memory coverage with the 33-cell timetable

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WPT670 | 2 high | astra-w20 | WholePrune2752.py no pad | 0 | +59392 | +1438.20 |
| WPT675 | 2 high | astra-w20 | 25 MiB | 0 | +59392 | +1485.20 |
| WPT683 | 2 high | astra-w20 | 64 MiB | 0 | +59392 | +1560.40 |
| WPT699 | 2 high | astra-w20 | 128 MiB | 0 | +59392 | +1710.80 |
| WPT710 | 2 high | astra-w20 | 192 MiB | 0 | +59392 | +1814.20 |

Alternatives vs 517 launches. Keep all WPS parent trades
once, replacing its launch count. The 101 removed names
had zero placed CPU. No second source or timing credit.

## Scope correction

WholeLimit applies to the WPS vertex set. It still includes
the seven prefixes pruned by GateVerdict2752.py at 7804c3cce.
Remove all ProductCell and ProductScalar names for 6_16, 7_16,
8_16, 9_32, 10_32, 11_32 and 26_32. Retain 10_16, which has
imputed work in the PC total. Timing placement still uses
the 589 donor weights, so the imputed work remains spread.
None of the 101 names appears in those weights or the 10380
residual bills. This leaves 11974 members. Seven direct importers
need rewiring, all under Uniform2752FinalPProduct, namely CellsAll,
ModelCongr and ScalarCellsA through E. Contract removed paths
onto first surviving prerequisites. This preserves reachability
between survivors by replacing each maximal removed subpath
with a single edge. Rewiring imports alone does not preserve declarations.

## Proof obligations beyond the seven importers

ReaderTrimUses2752 at `408907efb8a93b31b6dcef4cd3556c17aa510936`
gives a counterexample. I checked it against the S revision
`cae8a714ff12afbe5e04d2c7ca754b8be88a2c0f`. In graph.tsv, with
the common Uniform2752FinalPProduct prefix omitted except on the
distinct Columns module, one path following imports is

    RootCostV2 → RootCostV1 → Uniform2752ColumnsCellData
    → ScalarAllV2 → CellsAll → Cell7_16V2 → Cell7_16Data → Cell7_16StepC

RootCostV2 line 33 rewrites by Cell7_16.gBankQ7_eq. Its declaration
is in the removed StepC at line 202. Keeping every surviving path
without providing this result leaves that rewrite unresolved.

Audit ScalarAllV2, RootCostV2 through V4, their three N variants and
RootCostV5N in addition to the seven direct importers. All eight
source blobs agree between S and 6263f64d0. Either supply compatible
declarations or retarget the uses with proofs covering the seven
redirected cases. This is a minimum audit list. Recompute graph,
bytes, memory and time after repair. All schedules using this cut
remain conditional, with no additional savings from this observation.

Redistribute the whole 1553680 PC allowance over 462 surviving
Step files, previously 3233007 B before PC, with the same
cumulative rounding. Apply WholePressure peaks. Projected
resident input 57495176 B. With this inventory the clipped
volume proof of WholeLimit requires only 662 launches at zero
pad. The same four names require 4693.92 s idle. The exact
transition from 709 to 710 in the volume lower bound now
occurs at 246370522 B pad per process. The 39971960 B threshold
does not transfer. C60 and TR14 still fail even at 662.

## Two-worker schedules

| Pad MiB | Minimum launches | Constructed | Partial TR14 wall | Partial flat wall | Flat total lower, floored |
|---:|---:|---:|---:|---:|---:|
| 0 | 662 | 670 | 30265.17 | 26002.28 | 35816 |
| 25 | 667 | 675 | 30874.68 | 26495.52 | 35839 |
| 64 | 675 | 683 | 30388.54 | 26137.90 | 35877 |
| 128 | 689 | 699 | 30493.76 | 26256.38 | 35952 |
| 192 | 702 | 710 | 33959.06 | 29811.71 | 36004 |

The final column uses the constructed count in the WholeLimit
time bound. It includes 24211.115204 unplaced CPU s. Even
WPT670 can afford only 367.084796 worker s beyond forced idle.
No integrated schedule or actual peak claim. In particular
do not treat the unplaced work as divisible across open slots.
The flat case fails on these five fixed graphs by the stronger
[isolation test](WholeIsolated2752.md).

## Reproduction

Run WholePrune2752.py as WholeSpan2752.py with the additional
option --trim-product=PEAK before the stem, using WholePressure's
digest. The TSV uses original work weights with refreshed RSS
and padded peak. SHA256 in table order

    fa0e90b5b2e47476065f425beed01024383e1675ded5b45c642fb497abcb68ce
    f65d04738fe381ae40542dcd9eda0e158a2854941fa029912d8eac3cb833d952
    db426a27521310e88bab77140fa3764967a584ba9ffa2386dbf5d42311a6134b
    41396c4712272b654fde6d30a1f656708fb4e741e4b7a10ffd9bc40d05ae4ba3
    0f0f3e15a06cc2edd0b5e83f9b4266baa332e959e29a8b7a41d56bfd597ea14e
