# Section 3 and 6 sample under five text passes

Provisional size normalization for [WholeRates2752](WholeRates2752.md).
Run scripts/WholeRatesMin2752.py under python3 -I -B with the builds
directory and minify.py as arguments. The latter must match
`2bf34e5ebaa19eed11206193847747573b8d4241601cea2081c4e07341f3cd75`.
This applies comments, docs, trail, blank and indent to each measured
source in memory, with no global renaming or open insertion. It
revalidates manifest and source identity. Stdout is per module,
stderr by class, with SHA256 in that order

    6a7134caf4a22ad73d562ebea0c857f9517d44d20b47025b6e297128fc0d0af8
    4ee2b065ffeccbe2a33854efdfc0f776775d79fe2e25d8569b1c5bb5701f9354

| Class | Raw B | Five passes B | CPU s/kB | Body s/kB |
|---|---:|---:|---:|---:|
| bounds | 49578 | 47390 | 26.973 | 26.180 |
| front | 176408 | 174742 | 1.905 | 1.778 |
| prefix | 13576 | 12416 | 2.767 | 0.104 |
| ticks | 127256 | 126384 | 0.898 | 0.600 |
| rates | 23110 | 22666 | 18.296 | 16.637 |
| walk | 16535 | 15297 | 3.454 | 0.996 |
| late | 9304 | 9187 | 3.037 | 0.991 |
| concrete | 226527 | 220560 | 0.145 | 0.102 |
| rank | 634807 | 630208 | 2.186 | 2.171 |

The 28 modules go from 1277101 to 1258850 bytes. For a class divide
original measured CPU by the sum of the new lengths in decimal kB.
This changes the denominator only. Theorem rates and measured peaks
are unchanged. The five-pass outputs have no new timing or Lean check.
Use these rates only with matching byte estimates. In particular global
name shortening could alter them further. The module ratio ledger
was unavailable for this provisional comparison.

## Comparison to the delivered project ledger

The 10195 names in permodule.tsv (SHA256
`58ecbfc97fa9346e151b6eecd47fb97c04f60606f3b00b5c9b37a741b2d75c71`)
have **zero** overlap with the 28 measured modules. No per-module
dead-code or import-rewrite ratio from that ledger applies directly.
Keep the measured 1258850 five-pass bytes above for local minification.
Do not infer zero retained bytes from missing names.

For the separate FullScope2752 forecast at d747509267, strip block and
line comments, trim each surviving line and omit blank lines. This is
the census layout estimate, unsuitable as compilable text. The result
is 1239165 B. I matched the source Git blob, raw and layout lengths
against the census writer's broad and reference inventories for 27
modules. Uniform2754ChainLateProofTicks had no matching entry there.
All 28 lengths are computed directly from the archived queue sources.

| Class | FS layout B | CPU s/layout kB | Body s/layout kB |
|---|---:|---:|---:|
| bounds | 46574 | 27.446 | 26.639 |
| front | 174066 | 1.912 | 1.785 |
| prefix | 12012 | 2.860 | 0.107 |
| ticks | 123180 | 0.921 | 0.616 |
| rates | 22327 | 18.574 | 16.890 |
| walk | 14921 | 3.541 | 1.021 |
| late | 9068 | 3.077 | 1.004 |
| concrete | 212266 | 0.150 | 0.106 |
| rank | 624751 | 2.205 | 2.190 |

Run scripts/WholeRatesLayout2752.py with the builds directory and
permodule.tsv. The sample and summary TSV digests are

    13dae06ac1e5e4bc05f8e2782cbab89b2399561c68ffa0e5aae8ab2340741ade
    58b493ec59180dfc3f2438bc118380efbf01796d3f3558d181d6beda8d97934f
