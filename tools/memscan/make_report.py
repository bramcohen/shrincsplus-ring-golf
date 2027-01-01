#!/usr/bin/env python3
# make_report.py: writes MemoryScan2752.md from estimates.tsv
import csv
r=list(csv.DictReader(open('estimates.tsv'),delimiter='\t')); G=lambda x:float(x['est_peak_MiB'])/1024
TH=11.0
hi=[x for x in r if G(x)>TH]; top=[x for x in hi if G(x)>20]
stale=[x for x in r if 'stale' in x['basis']]
o=["""# MemoryScan2752: estimated Linux peak per module

Closure of `SignLogCompleteAssembly2752` at `629c5ed02a` (source identical to `46692781bd` apart from one doc comment): 10,902 modules found under `src/` (Load15..21 Stage* skipped, 10,824 scored).
Script: `tools/memscan/estimator.py` (plus `closure.py`, `triage.py`, `make_report.py`). Everything below comes from repo data only.

## Method
- Estimated peak = load size of the imports + 20 MB x kernel seconds.
- Load size: fitted from transitive import source bytes against the lowest recorded peaks in `build_timings.csv` (load-dominated modules): `1223 + 1444*ln(1 + MiB)` MiB.
- Kernel seconds: `wall_s` from `build_timings.csv` where a row exists (1,624 modules). Otherwise a log-log fit on a static heaviness score (counts of `by_decide`, `decide`, `rfl`, `interval_cases`, raised `maxRecDepth`/`maxHeartbeats`, large literals).
- Every row is scored from the current source. The 8 Linux figures in `LinuxMemory2752.md` were measured before C6 (`e11e753680`, rewrote all 24 theorem bodies of the PairedHighStep modules) and C3 (replaced the `Alias29Check07..28` files with `Alias29CheckFast`), so they are NOT used as estimates. They are shown in the basis column as stale, and the same-letter / same-shape siblings of those modules are marked the same way.

## Caveats
- Source size does not predict danger: the 8 measured heavy modules have 1-4 KiB sources and no timing row. Modules marked `source-only` are the weakest estimates.
- Rows marked stale have no post-C6/C3 measurement yet; their current-source estimate comes only from the static fit and is weak. Real post-C6 peaks for Step9, StepU64 and PairedHighComplete are queued (memsplit3).

## Result
- Above 11 GiB (per-module target: lake builds 2 modules at once under the 24 GiB venue cap): %d modules, of which %d above 20 GiB. Imports alone above 12 GiB: none (largest import load %.1f GiB).
"""%(len(hi),len(top),max(float(x['load_MiB']) for x in r)/1024),"\n### Above 20 GiB\n\n| module | est GiB | basis |\n|---|---|---|"]
for x in top: o.append("| %s | %.1f | %s |"%(x['module'],G(x),x['basis']))
o.append("\n### Rows whose evidence is pre-C6/C3 (stale): %d modules\n\nThese have, or sit next to, a Linux measurement taken on the old sources. Those figures were: Step9 38.0, StepU64 26.1, Alias29Check28B 23.3, 28C 20.7, 28D 16.6, 10B 16.6, 28E 16.4, 15B 16.3 GiB. All eight were above 11 GiB before C6/C3, so against the 11 GiB target every one of the 99 stale rows stays open until a post-C6/C3 Linux peak exists. Current-source estimate for the first 12 by old evidence:\n\n| module | current-source est GiB | basis |\n|---|---|---|"%len(stale))
for x in stale[:12]: o.append("| %s | %.1f | %s |"%(x['module'],G(x),x['basis']))
o.append("\n### Between 11 and 20 GiB\n\n| module | est GiB | load GiB | kernel s | basis |\n|---|---|---|---|---|")
for x in hi:
    if G(x)<=20: o.append("| %s | %.1f | %.1f | %.0f | %s |"%(x['module'],G(x),float(x['load_MiB'])/1024,float(x['kernel_s']),x['basis']))
o.append("\n### Near the 11 GiB threshold (8 to 11 GiB, current-source estimate)\n\n| module | est GiB | basis |\n|---|---|---|")
for x in r:
    if 8<G(x)<=TH: o.append("| %s | %.1f | %s |"%(x['module'],G(x),x['basis']))
o.append("\n### Unmeasured, worth measuring (source-only, top 25 by estimate)\n\n| module | est GiB | static score |\n|---|---|---|")
for x in [x for x in r if x['basis']=='source-only'][:25]: o.append("| %s | %.1f | %s |"%(x['module'],G(x),x['static_score']))
open('MemoryScan2752.md','w').write('\n'.join(o)+'\n'); print(len(hi),len(top))
