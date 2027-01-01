#!/usr/bin/env python3
# make_report.py: writes MemoryScan2752.md from estimates.tsv
import csv
r=list(csv.DictReader(open('estimates.tsv'),delimiter='\t')); G=lambda x:float(x['est_peak_MiB'])/1024
hi=[x for x in r if G(x)>14]; top=[x for x in hi if G(x)>20]
o=["""# MemoryScan2752: estimated Linux peak per module

Closure of `SignLogCompleteAssembly2752` at `46692781bd`: 10,902 modules found under `src/` (Load15..21 Stage* skipped, 10,824 scored).
Script: `tools/memscan/estimator.py` (plus `closure.py`, `triage.py`, `make_report.py`). Everything below comes from repo data only.

## Method
- Estimated peak = load size of the imports + 20 MB x kernel seconds.
- Load size: fitted from transitive import source bytes against the lowest recorded peaks in `build_timings.csv` (load-dominated modules): `1223 + 1444*ln(1 + MiB)` MiB.
- Kernel seconds: `wall_s` from `build_timings.csv` where a row exists (1,624 modules). Otherwise a log-log fit on a static heaviness score (counts of `by_decide`, `decide`, `rfl`, `interval_cases`, raised `maxRecDepth`/`maxHeartbeats`, large literals).
- Measured Linux values from `LinuxMemory2752.md` override the estimate (8 modules).
- Same-shape analogies (stated in the basis column): each `Alias29CheckNN<letter>` module takes the median of the measured same-letter modules; `Uniform2754PairedHighStep2..8` take the measured `Step9` value and `StepU16`/`StepU32` the measured `StepU64` value (identical source shape: 24 `decide +kernel` theorems over `scalarRunHit 16 9 73 (expand w10)`, same limits, only the stage number differs).

## Caveats
- Source size does not predict danger: the 8 measured heavy modules have 1-4 KiB sources and no timing row. Modules marked `source-only` are the weakest estimates.
- Analogy rows are upper-side guesses until measured.

## Result
- Above 14 GiB: %d modules, of which %d above 20 GiB. Imports alone above 12 GiB: none (largest import load %.1f GiB).
"""%(len(hi),len(top),max(float(x['load_MiB']) for x in r)/1024),"\n### Above 20 GiB\n\n| module | est GiB | basis |\n|---|---|---|"]
for x in top: o.append("| %s | %.1f | %s |"%(x['module'],G(x),x['basis']))
o.append("\n### Between 14 and 20 GiB\n\n| module | est GiB | load GiB | kernel s | basis |\n|---|---|---|---|---|")
for x in hi:
    if G(x)<=20: o.append("| %s | %.1f | %.1f | %.0f | %s |"%(x['module'],G(x),float(x['load_MiB'])/1024,float(x['kernel_s']),x['basis']))
o.append("\n### Unmeasured, worth measuring (source-only, top 25 by estimate)\n\n| module | est GiB | static score |\n|---|---|---|")
for x in [x for x in r if x['basis']=='source-only'][:25]: o.append("| %s | %.1f | %s |"%(x['module'],G(x),x['static_score']))
open('MemoryScan2752.md','w').write('\n'.join(o)+'\n'); print(len(hi),len(top))
