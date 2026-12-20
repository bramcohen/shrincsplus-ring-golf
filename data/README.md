# Data files

Small inputs that the generators in `../generators/` read, or that the provenance comments of
modules in `../src/` cite. No Lean module reads any file at elaboration time: every table is
inlined in the `.lean` sources, so these files are only needed to regenerate or re-audit them.

## Included (each under 2 MiB)

| File | Bytes |
|---|---:|
| `Uniform2753SidesCosts.csv` | 3,291 |
| `Uniform2754CarrierGuardStarts.csv` | 18,879 |
| `Uniform2754CarrierProjection.csv` | 32,712 |
| `Uniform2754ChainRepairPhysicalBulk.csv` | 6,078 |
| `Uniform2754ChainRepairPhysicalCarrierStop.csv` | 6,012 |
| `Uniform2754ChainRepairPhysicalCarrierStopEnd.csv` | 383,123 |
| `Uniform2754ChainRepairPhysicalEndDebit.csv` | 23,202 |
| `Uniform2754ChainRepairPhysicalEndGuardBill.csv` | 60,766 |
| `Uniform2754ChainRepairPhysicalEndGuardDebit.csv` | 415 |
| `Uniform2754ChainRepairPhysicalPositive.csv` | 981 |
| `Uniform2754HighEndpointMarkerExact.json` | 5,276 |
| `Uniform2754HighSourceRollingBounds78_2_8.csv` | 589,395 |
| `Uniform2754WorkerMark0FirstFree.txt` | 24,563 |
| `UniformSum.json` | 3,663 |
| `alias29_guard.csv` | 900 |
| `alias29_high_totals.csv` | 46,923 |
| `deep_prefix.txt` | 84,164 |
| `high_extend_normmom.txt` | 1,101,886 |
| `pack_high_large.csv` | 1,007,723 |
| `pack_join_early.csv` | 117,716 |
| `pack_join_moments.csv` | 30,995 |
| `pack_rank_terminal.bin` | 49,928 |
| `rankterminal.bin` | 49,928 |
| `route_hits.txt` | 144,971 |
| `u34_gap_moments.csv` | 1,482,574 |
| `u34_gap_reprice.csv` | 39,054 |

## Not included

These are too large for the repository (the rate bank `Uniform2753Rates28b0..5.xz` is left out as a
whole, although b0 to b2 are individually under 2 MiB). Regenerate them from the generators instead.
The uncompressed rate-bank outputs were reproduced byte for byte for b0, b2, b3 and b5 (see
`../generators/recovered/REPORT.md`); the `.xz` wrappers themselves may differ with the `xz` version.

| File | Bytes | Cited by | Regenerate with |
|---|---:|---|---|
| `Uniform2753Rates28b0.xz` | 131,184 | closure header | `generators/Uniform2754ChainPrefixProofAllDegrees.cpp`: `all 28 0 < ordinary.dat > rates28b0`, then `xz` (see `generators/recovered/REPORT.md` §1) |
| `Uniform2753Rates28b1.xz` | 1,641,172 | closure header | `generators/Uniform2754ChainPrefixProofAllDegrees.cpp`: `all 28 1 < ordinary.dat > rates28b1`, then `xz` (see `generators/recovered/REPORT.md` §1) |
| `Uniform2753Rates28b2.xz` | 1,885,248 | closure header | `generators/Uniform2754ChainPrefixProofAllDegrees.cpp`: `all 28 2 < ordinary.dat > rates28b2`, then `xz` (see `generators/recovered/REPORT.md` §1) |
| `Uniform2753Rates28b3.xz` | 22,422,400 | closure header | `generators/Uniform2754ChainPrefixProofAllDegrees.cpp`: `all 28 3 < ordinary.dat > rates28b3`, then `xz` (see `generators/recovered/REPORT.md` §1) |
| `Uniform2753Rates28b4.xz` | 37,242,416 | closure header | `generators/Uniform2754ChainPrefixProofAllDegrees.cpp`: `all 28 4 < ordinary.dat > rates28b4`, then `xz` (see `generators/recovered/REPORT.md` §1) |
| `Uniform2753Rates28b5.xz` | 38,229,352 | closure header | `generators/Uniform2754ChainPrefixProofAllDegrees.cpp`: `all 28 5 < ordinary.dat > rates28b5`, then `xz` (see `generators/recovered/REPORT.md` §1) |
| `Uniform2754CarrierStopCells.csv` | 8,651,489 | closure header | `generators/Uniform2754CarrierStopCells.py` (re-runs the stopped-carrier booking of `Uniform2754ChainRepairPhysicalBulk.py`) |
| `offblock_rank.dat` | 17,884,420 | generator offblock_advanced.cpp, generator pack_high_prep.py, generator pair_second_prefix.py | producer not identified; it is the rank input read by `offblock_advanced.cpp` (not reproducible from this repository alone) |
| `unified_small_prefix.txt` | 3,056,464 | generator unified_small.py | `generators/unified_small_prefix.py` writes `unified_small_prefix.cpp`, which is run as `x 3 1 0 < u32.in.tmp`; the rank input comes from `u32_build.py` (not included) |

The rate-bank input `ordinary.dat` (19,825,347 bytes, 6-block "end" version) is written by
`../generators/pack_high_prep.py`, which also needs `offblock_rank.dat` (not included, see above).
