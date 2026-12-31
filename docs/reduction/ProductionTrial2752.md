# Combined source trial

Base 3e604e076ef0fd7f7ba26669eb44325680d6e0f3. The 108 Lean files
from 2bb97465525730535f0409273a84f21f897af50b occupy 289151 bytes.
These are 56 replacements and 52 additions. The source total describes
the changed files only. The conditional estimate in SlicePrice2752
depends on the other reductions and the frozen inventory. It leaves
853873 bytes over 32 MiB. There is no integrated build or timing claim.

The front walk uses the bin, aggregate and minimal replays. The rates
check adds both transport tables. WarmPolicy2752 and the two header
roots exercise the short tables. Alias29Images and SignImage2752 use
the shared codec. Alias29CachedRows, Alias29ReadBlock and
Alias29IntegerBase exercise the checked slices with the predecessor
schedule. The old evaluation files remain on disk. Count any of them
still reached by a final root before claiming a reduction.

Keep the independent literal comparisons on their original branches.
ImageStreamAudit2752 and ImageStreamSignerAudit2752 use a50a432a39edaee6f32301307ca2311daadbc4d3.
AlphabetAudit2752 uses 34e2c2bad. Comparing regenerated inputs with
themselves would give no evidence of preservation.

Run the four generators with companion sha256 files from the repository
root and compare stdout with the respective file. Check each file against
the source tree as well. Run alphabet_runs_2752.py, image_streams_2752.py
with --check, and image_overlay_2752.py in generators. The original
alphabet input is now pinned at 027fe2d8420f1a2b85bbc220dced730450510188.
For the complete schedule comparison run docs/reduction/scripts/CachePowers2752.py
with --all. Historical price scripts require the trial commits listed
in replay.toml.

## Reconciliation against the selected sources

Run scripts/ProductionTrial2752.py from the repository root using the
path docs/reduction/scripts/ProductionTrial2752.py. Pass the optional
arguments of SlicePrice2752 for the frozen inventory comparison.

| Group | Files | Original source B | Prior charge B | Combined source B |
|---|---:|---:|---:|---:|
| Front and transport | 54 | 6019554 | 803664 | 182401 |
| Images | 5 | 225419 | 120362 | 51665 |
| Alphabet | 2 | 18229 | 12481 | 3448 |
| Warm data | 1 | 34059 | 23319 | 11686 |
| Header tickets | 1 | 25056 | 17155 | 9995 |
| Checked cache | 45 | 1029074 | 261834 | 29956 |
| Total | 108 | 7351391 | 1238815 | 289151 |

The six sets partition the source diff at 228a314de. The written
difference is 7062240 B. Only 949664 B can be credited against the
prior projected route. The 142 historical evaluator files occupy
983892 B in both trees. The prior cache charge already covers their
projected contribution. The frozen graph has no issued evaluator
root and only one incoming client, Alias29CachedRows.

Nine trial roots reach 54 of 56 replaced sources in the frozen graph.
The tenth, InteriorBandRatesCheck, is outside that inventory. Use
c1b519f4a on 1b6c24256 for the additional RetainedTransportAll test.
The archived sources match the two old transport tables and all 11
frozen callers. The test reuses exactly the two new tables and codec
from 228a314de. Only 14 axiom queries have been added among the
callers. This covers the remaining two old sources in the inventory.
It does not demonstrate a single integrated Lean build.
