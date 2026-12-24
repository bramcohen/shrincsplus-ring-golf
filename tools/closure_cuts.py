#!/usr/bin/env python3
"""Import-closure size of a top module with hypothetical edge cuts.
usage: closure_cuts.py SRC_DIRS(colon) EXCLUDED.csv
Counts, per stage, modules, excluded (generated-table) modules, their bytes, and Check/Bundle modules."""
import re, os, sys, csv
dirs = sys.argv[1].split(':')
ex = {r['module']: int(r['bytes']) for r in csv.DictReader(open(sys.argv[2]))}
P = 'Uniform2754'
def path(m):
    for d in dirs:
        p = f'{d}/{m}.lean'
        if os.path.exists(p): return p
imp = {}
def imports(m):
    if m not in imp:
        p = path(m)
        imp[m] = re.findall(r'^import (\S+)', open(p).read(), re.M) if p else None
    return imp[m]
def closure(top, drop, add):
    seen, q = set(), [top]
    while q:
        m = q.pop()
        if m in seen: continue
        seen.add(m)
        l = imports(m)
        if l is None: continue
        l = [x for x in l if (m, x) not in drop] + add.get(m, [])
        q += [x for x in l if x not in seen]
    return seen
def stat(top, drop=frozenset(), add={}):
    s = closure(top, drop, add)
    e = [m for m in s if m in ex]
    cb = [m for m in s if re.search(r'(Check|Bundle)', m) and path(m)]
    return len(s), len(e), sum(ex[m] for m in e), len(cb)
TEN = P + 'FinalCandidateSecureMachineTen'
I = P + 'FinalInstalled21Ten'
cuts = [
 ('0 none', set(), {}),
 ('1 Installed21Ten off FinalInstalled21 / Flexible21 (InstalledDefs in place)',
   {(I, P+'FinalFlexible21'), (I, P+'FinalInstalled21')}, {I: [P+'FinalInstalledDefs']}),
 ('2 observedWin (Installed21Ten off FinalProgram21; new def module assumed import-free)', set(), {}),
 ('3 underAverage off FinalForest (Installed21Ten off FinalAveraged; four minimal imports)', set(),
   {I: [P+'FinalPostedGame', P+'FinalSchedule', 'Alias29ColumnKernel', 'Alias29PortCostSound']}),
 ('4 FinalBudget off ReplayForecast', {(P+'FinalBudget', P+'ReplayForecast')}, {}),
 ('5 FinalRoutes off FinalConditional', {(P+'FinalConditional', P+'FinalRoutes')}, {}),
]
twins = set()
for f in os.listdir(dirs[0]):
    m = f[:-5]
    if m.endswith('Ten') and f.endswith('.lean') and imports(m):
        for x in imports(m):
            if x == m[:-3]: twins.add((m, x))
cuts.append(('6 upper bound: every Ten twin drops its edge to the non-Ten legacy twin (%d edges)' % len(twins), twins, {}))
print('stage | top | modules | excluded modules | excluded bytes | Check/Bundle')
drop, add = set(), {}
for name, d, a in cuts:
    drop |= d
    for k, v in a.items(): add.setdefault(k, []).extend(v)
    for top in (TEN,):
        print(name, '|', top[len(P):], '|', *stat(top, frozenset(drop), add), sep=' | ' if False else ' ')
for top in (P+'ReplayMean', P+'ReplayVerified23'):
    print('alone |', top[len(P):], '|', *stat(top))
# attribution: excluded modules in the Ten top closure that neither ReplayMean nor ReplayVerified23 reaches
top = closure(TEN, frozenset(), {})
cov = closure(P+'ReplayMean', frozenset(), {}) | closure(P+'ReplayVerified23', frozenset(), {})
rest = sorted(m for m in top if m in ex and m not in cov)
print('excluded in Ten top closure not reached from ReplayMean or ReplayVerified23:', len(rest), sum(ex[m] for m in rest), 'bytes')
fam = {}
for m in rest:
    f = re.sub(r'\d+.*$', '', m[len(P):] if m.startswith(P) else m)
    fam.setdefault(f, [0, 0]); fam[f][0] += 1; fam[f][1] += ex[m]
for f, (n, b) in sorted(fam.items(), key=lambda x: -x[1][1]): print(' ', f, n, b)
