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
