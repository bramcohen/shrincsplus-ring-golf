"""Reprice the full paper census from frozen source and timing extracts."""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
from statistics import median
import re
import sys

# Matched 17-to-1 control, 19 identical cached dependencies.
NET_CREDIT = (13125-10373)/100/16
assert NET_CREDIT == 1.72

def process_cost(original, packed, gross=9.40):
    assert 0 <= packed <= original
    return gross*original - NET_CREDIT*(original-packed)

CONTROL_GROSS = (131.25 - (95.77 - 27.85))/17
assert abs(67.92 + process_cost(17,1,CONTROL_GROSS) - 103.73)<1e-8


DIGEST = {
    'arithmetic': '687954385c70a6d96a46ec8c516ebe793d9c08ed79ccd4520adcb10e3a824586',
    'checked.tsv': '928550a8ab0a6dd12a75d8dba96ce218b1b09d3331497f34d87f2bc73d239da7',
    'cuts': '095f2f2861e65ee1691c1627fe6db1e7b5f71e68ae9b2c683d1321d3b38f1f09',
    'edges': '3aacc37dd5712f2ef4ab8221c16061c3607d1845510e8aa195a4a38aef17a2f6',
    'refs': '302350f2f1bc7ec8e1f7cb590c70f01c01f6d83932184c7f39c7875b24e8ad40',
    'new': '07c8d8e8a44404f058fe56d2a0c7ed18022254da9c70d50d541809f3f67f2d0c',
    'mapping': 'bd991904c67fbcca1894b86eca7dec0dddae6c7d23941996ab423631cf0dca79',
    'price': '5a3c927db7191254ceca5b449a6549055080c64491bcdd484d8229f4eb97be46',
}


def load(root, name):
    raw = (root / name).read_bytes()
    if sha256(raw).hexdigest() != DIGEST[name]:
        raise ValueError(name)
    return [line.split() for line in raw.decode().splitlines()]


def quantile(values, p):
    a = sorted(values)
    index = (len(a)-1)*p
    i = int(index)
    return a[i]+(index-i)*(a[min(i+1,len(a)-1)]-a[i])


# Files, layout bytes, theorem count, clipped work (cache uses gross), peak.
OPERATIONS = {
    'Wire': (4,28770,31,5.72,6.531),
    'Cache': (4,9399,17,9.37,1.474),
    'Compare': (4,10361,18,2.41,6.531),
    'Count': (4,13550,26,6.28,6.560),
    'Law': (4,10245,11,3.55,6.476),
    'Read': (4,12872,20,4.76,6.551),
    'Bound': (4,47390,272,1240.67,3.636),
    'Front': (4,174742,106,310.77,4.076),
    'Prefix': (4,12416,13,1.29,6.166),
    'Ticks': (4,126384,48,75.86,8.930),
    'Rate': (4,22666,86,377.10,10.263),
    'Walk': (4,15297,25,15.24,7.325),
    'Path': (6,17603,27,.22,6.250),
    'Sheet': (6,33517,33,13.71,8.057),
    'Sum': (6,41730,64,38.79,7.034),
    'Replay': (6,30120,37,1.50,6.263),
    'Cert': (6,27820,22,7.67,6.334),
}


def operation(k):
    parts = k.split('.')
    prefix = '.'.join(parts[:2])
    family = '.'.join(parts[:3])
    if parts[0]=='7':
        return {'7.7.3':'Path','7.8.3':'Replay','7.8.4':'Sheet','7.8.5':'Sum',
                '7.8.6':'Replay','7.8.7':'Sum'}.get(family,'Cert')
    if parts[0]=='3':
        if family in ('3.1.3','3.1.4'):
            return 'Bound'
        return 'Front' if family in ('3.2.2','3.2.3') else 'Prefix'
    if parts[0]=='6':
        if prefix=='6.1':
            return 'Walk'
        return 'Rate' if '.'.join(parts[:4]) in ('6.2.2.4','6.2.2.6','6.2.2.7') else 'Ticks'
    if prefix=='2.2':
        return 'Cache'
    if prefix in ('4.1','4.2','4.3','9.1'):
        return 'Law'
    if prefix in ('4.4','5.4','5.5','9.5'):
        return 'Count'
    if prefix in ('4.5','5.6','5.7','5.8') or parts[0]=='8':
        return 'Read'
    if parts[0] in ('2','9'):
        return 'Compare'
    return 'Wire'


def estimate(root, steps, gross=9.40):
    per_file = process_cost(16,1,gross)/16
    refs = defaultdict(list)
    for c,n,h,b,z,d,t,g in load(root,'refs'):
        refs[c].append((int(z)/int(d),float(t)/int(d),float(g),int(z)/int(b),int(d),n))
    rates = {}
    calibration = []
    for c, group in sorted(refs.items()):
        size, cpu, rss, ratio, decls, names = zip(*group)
        calibration.append((c,len(group),sum(decls),median(ratio),median(decls),names[len(names)//2]))
        for level,q in zip('SML',(.50,.75,.90)):
            b = quantile(size,q)
            t = quantile(cpu,q)+per_file/median(decls)
            rates[c,level] = (round(b),round(t,3),round(quantile(rss,.95),2))
    ids = {k for k,v in steps.items() if v[3] in ('3','4','5')}
    parents = {v[2] for v in steps.values()}
    mapping = {k:ms for k,*ms in load(root,'mapping')}
    modules = load(root,'new')
    written = {r[1] for r in modules}
    by_module = defaultdict(list)
    for k,ms in mapping.items():
        for m in ms:
            if k in ids and steps[k][3]=='5':
                by_module[m].append(k)
    tags = {}
    ledger = defaultdict(lambda:[0,0.,0.])
    counts = Counter()
    def charge(k,code,b,t,g):
        if k in tags:
            raise ValueError(k)
        tags[k] = f'{code} {b} B / {t:.3f} s / {g:.2f} GiB'
        counts[code.split('-')[0]] += 1
        a = ledger['written' if steps[k][3]=='5' else 'paper']
        a[0]+=b
        a[1]+=t
        a[2]=max(a[2],g)
    for k in sorted(ids):
        v = steps[k]
        section = int(k.split('.')[0])
        if v[3]=='4' and '.'.join(k.split('.')[:2]) in {'5.10','5.11','5.12','7.10'}:
            charge(k,'Z-audit',0,0,0)
            continue
        if section>=10 or not section:
            charge(k,'Z' if v[3]!='5' else 'B',0,0,0)
            continue
        if v[3]=='5' and mapping[k]:
            if not written.intersection(mapping[k]):
                charge(k,'B',0,0,0)
            continue
        op = operation(k)
        files,layout,proofs,clipped,g = OPERATIONS[op]
        units = {'S':1,'M':2,'L':4}[v[6]]*(.5 if k in parents else 1)
        b = round(layout*units/proofs)
        t = (clipped+(0 if op=='Cache' else per_file*files))*units/proofs
        code = ('G' if v[3]=='5' or section==5 else 'R')+'-'+op
        if k.startswith('6.1.3.2.'):
            b = round(int(v[-4])*15297/16535)
            code = 'R-Width'
        charge(k,code+'×'+f'{units:g}',b,round(t,3),round(g,2))

    shares = defaultdict(lambda:[0,0.,0.,set()])
    stats = Counter()
    for k,n,h,rev,c,raw,z,d,t,g,direct in modules:
        z = int(z)
        owners = by_module[n] if by_module[n] else [k]
        if not by_module[n]:
            owners = ['imports']
        if c in ('X','N'):
            c='R'
        b0,t0,g0 = rates[c,'S']
        if t=='None':
            cpu = z/b0*(t0-per_file/median(r[4] for r in refs[c]))
            g = g0
            src = 'R' if c!='R' or n.startswith('Reader') else 'G'
        else:
            cpu = float(t)
            src = 'M'
        stats[src]+=1
        cpu += per_file
        # Existing numeric family prices include these checks. Retain a
        # separate diagnostic total for the replacement calculation.
        if c in ('A','H'):
            stats['arithmetic']+=cpu
            cpu=0
        for i,key in enumerate(owners):
            a = shares[key]
            a[0]+=z//len(owners)+(i<z%len(owners))
            a[1]+=cpu/len(owners)
            a[2]=max(a[2],float(g))
            a[3].add(src)
    for k,(b,t,g,codes) in shares.items():
        if k=='imports':
            ledger[k]=[b,t,g]
        else:
            code='G' if 'G' in codes else 'R' if 'R' in codes else 'M'
            charge(k,code+'-file',b,round(t,3),g)
    assert tags.keys()==ids
    assert sum(int(r[6]) for r in modules)==sum(v[0] for v in shares.values())
    # Unresolved imports. Also reserve the announced reader patch once.
    other = [(int(r[6]),float(r[8])) for r in modules if r[4]=='X' and r[8]!='None']
    ledger['imports'][0] += 22*median(z for z,t in other)+202
    ledger['imports'][1] += 22*(median(t for z,t in other)+per_file)
    prices = load(root,'price')
    residual = sum(float(t) for n,h,c,t in prices if c in ('1','3'))
    return tags,ledger,counts,stats,rates,calibration,residual


def tariff_check(root):
    data = load(root,'arithmetic')
    suffixes = ['', 'Data'] + [f'{j:02}' for j in range(1,19)]
    assert len(data)==20 and {r[0] for r in data}=={'Uniform2752RetainedArithmetic'+s for s in suffixes}
    cpu = sum(float(r[4])+float(r[5]) for r in data)
    peak = max(int(r[6]) for r in data)
    assert round(cpu,2)==7199.76 and peak==4982816768
    print('Tariff split', sum(int(r[2]) for r in data), round(cpu,2), peak)


def totals(result, gross=9.40):
    tags, cost, counts, stats, rates, calibration, residual = result
    # Shared sensitivity rank at 5%, 50% and 95%. Full costs include
    # a serial export and a separate serial comparator traversal.
    scenarios = []
    for i in range(3):
        dead = (0.40,12.6/46.7,0.)[i]
        layout = (0.07,2.59/46.7,0.03)[i]
        replay = (.15,.30,1.)[i]
        efficiency = (.98,.90,.72)[i]
        core = (46911215-12288)*(1-dead)*(1-layout)+12288
        fixed = 114442.56-11623/2+7199.76-1325.22+2*(1348.24,1448.12,1799.90)[i]
        # Keep the partial last bundle in the process count.
        extra = residual + process_cost(9277,(9277+15)//16,gross)
        base = fixed*(.86,1.,1.4)[i] + extra*(.55,1.,2.0)[i]
        paper = cost['paper']
        written = cost['written']
        imports = cost['imports']
        # The guarded subset has a specific central cut. Leave the
        # wider substitution scenarios intact for the two tails.
        import_size = imports[0]+6449+218
        support = (import_size*.35,
                   17043139+(import_size-17088231)*(1-dead),
                   import_size*1.4)[i]
        add = (paper[0]*(.5,1.,3.)[i]+written[0]*(.9,1.,1.25)[i]
               +support)
        work = (paper[1]*(.35,1.,5.)[i]+written[1]*(.5,1.,2.)[i]
                +imports[1]*(.35,1.,2.5)[i])
        checked = base+work
        build = checked*(1-(.45,.30,.15)[i])
        phase = replay*checked
        cpu = build+2*phase
        idle = (0,7144.63,15000)[i]
        wall = (build+idle)/(2*efficiency)+2*phase
        peak = max((17.,19.924,23.)[i],max(v[2] for v in cost.values()),
                   (12.,16.,32.)[i])+(2,4,6)[i]
        scenarios.append((core,base,add,work,core+add+40000,build,phase,cpu,wall,peak))
    return list(zip(*scenarios))


def headline(result):
    tags, cost, counts, stats, rates, calibration, residual = result
    core,base,add,work,size,build,phase,cpu,wall,peak = totals(result)
    def band(v,d=0):
        lo,mid,hi = v
        return f'{mid:,.{d}f} ({lo:,.{d}f}–{hi:,.{d}f})'
    return f"""This forecast covers the existing core and signer, additional written modules and imports, all outstanding proof rows, export and fresh kernel replay, with provisional minification applied once.

| Full submission | Central estimate (judgmental 90% range) | Limit | Central gap |
|---|---:|---:|---:|
| Source B | {band(size)} | 33,554,432 | {size[1]-33554432:+,.0f} |
| Packaged build CPU s, elaboration | {band(build)} | — | — |
| Export CPU s | {band(phase)} | — | — |
| Comparator replay CPU s | {band(phase)} | — | — |
| Total CPU s | {band(cpu)} | — | — |
| Wall s on two CPUs | {band(wall)} | 36,000 | {wall[1]-36000:+,.0f} |
| Peak GiB | {band(peak,3)} | 24 | {peak[1]-24:+.3f} |

**Planning estimates only.** The ranges use common scenario assumptions, not measured coverage probabilities. Peak remains unresolved. See [rates, accounting and assumptions](FullScope2752.md).

| Scope | Source B | CPU s before KTC adjustment | Peak GiB and scope |
|---|---:|---:|---|
| Raw S plus four signer roots and allowance | 64,638,172 | — | — |
| Existing modules after structural cuts, overlapping credits withheld | 46,911,215 | {base[1]:,.0f} | 23.924 group model |
| Minifier on existing modules, provisional | {core[1]-46911215:+,.0f} | 0 credit | 0 credit |
| Existing modules net | {core[1]:,.0f} | {base[1]:,.0f} | 23.924 group model |
| Written outside the inventory, direct | {cost['written'][0]:,.0f} | {cost['written'][1]:,.0f} | {cost['written'][2]:.2f} worker |
| Additional import support | {add[1]-cost['written'][0]-cost['paper'][0]:,.0f} | {cost['imports'][1]:,.0f} | {cost['imports'][2]:.2f} worker |
| Proofs still to write | {cost['paper'][0]:,.0f} | {cost['paper'][1]:,.0f} | {cost['paper'][2]:.2f} worker |
| KTC at packaging, once | +40,000 | {build[1]-base[1]-work[1]:+,.0f} | no credit |
| Allocation for comparison only | 28,520,448 | 30,600 including export and replay | 10 per worker plus 4 shared |

The [row tags](FullScope2752.md) cover {len(tags):,} steps including {counts['G']:,} guesses. The forecast credits 1.72 CPU s per eliminated process from the paired B003 control. The allocation is a target. The historical estimates below have narrower scope.

**KTC adopted for submission packaging only.** Development builds keep full kernel checking. The packaged build defers checking to compulsory fresh comparator replay. With a placeholder 30% share removed, projected wall falls by {.30*(base[1]+work[1])/1.8:,.0f} s. A replay failure can still invalidate the submission."""


def reach(root, steps):
    sizes = {}
    direct = set()
    for row in load(root, 'new'):
        sizes[row[1]] = int(row[6])
        if row[-1] == '1':
            direct.add(row[1])
    deps = {n:set(ms) for n,*ms in load(root,'edges')}
    assert deps.keys() == sizes.keys()

    def closure(seeds):
        todo, seen = list(seeds), set()
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo.extend(deps[n] - seen)
        return seen

    def measure(names):
        return len(names), sum(sizes[n] for n in names)

    assert closure(direct) == sizes.keys()
    groups = defaultdict(set)
    for k,*ms in load(root,'mapping'):
        if steps[k][3] == '5':
            groups[k.split('.')[0]].update(direct.intersection(ms))
    cited = set.union(*groups.values())
    print('all', *measure(direct), *measure(sizes))
    print('stage5', *measure(cited), *measure(closure(cited)))
    for k, seeds in sorted(groups.items()):
        others = (direct - cited).union(*(g for j,g in groups.items() if j != k))
        exclusive = sizes.keys() - closure(others)
        print(k, *measure(seeds), *measure(closure(seeds)), *measure(exclusive))
    counts = Counter(n for seed in direct for n in closure([seed]))
    buckets = Counter()
    for n,count in counts.items():
        buckets[min(count,5)] += sizes[n]
    print('multiplicity', sorted(buckets.items()))
    for name in ('Uniform2752RetainedFrontBound','Uniform2752RetainedSelectionAll'):
        exclusive = sizes.keys() - closure(direct - {name})
        print(name, *measure(exclusive))
        for part in ('Sieve','Front'):
            print(part, *measure({n for n in exclusive if part in n}))


def support_audit(root, steps, original):
    import json
    from collections import deque

    def report(path, digest, *alternatives):
        data = path.read_bytes()
        if sha256(data).hexdigest() not in (digest, *alternatives):
            raise ValueError(path.name)
        return json.loads(data)['per_module']

    existing = report(original,
                      '26e7ea63a93deed238d06639aa3022415a8e86888373e9a69e41cdf97903260c',
                      '96960b74958c11762397813307287bce39482737771453a7bcc9ce65f073eb67')
    guarded = report(root/'guarded.json', 'd18bedd65ff63a665488951302e1be908487e2514fa9a4cfc51e99b584188f47')
    rows = {r[1]:r for r in load(root,'new')}
    support = set(rows)
    for k,*ms in load(root,'mapping'):
        if steps[k][3]=='5':
            support.difference_update(ms)
    assert rows.keys() == guarded.keys() and not support.intersection(existing)
    deps = {n:ms for n,*ms in load(root,'edges')}
    protected = {n for n,r in guarded.items() if not r[4]}
    todo = list(protected)
    while todo:
        for n in deps[todo.pop()]:
            if n not in protected:
                protected.add(n)
                todo.append(n)
    for group in (support, support-protected, support & protected):
        print(len(group),sum(int(rows[n][6]) for n in group),
              sum(guarded[n][0]-guarded[n][1] for n in group),
              sum(guarded[n][3] for n in group))
    info, graph, paths = {}, {}, {}
    for i,n,d,l,e,*targets in load(root,'checked.tsv'):
        info[i] = (n,d.split('.')[-1],l)
        graph[i] = targets
        if rows[n][-1]=='1':
            paths[i] = [i]
    queue = deque(sorted(paths))
    while queue:
        i = queue.popleft()
        for j in graph[i]:
            if j not in paths:
                paths[j] = paths[i]+[j]
                queue.append(j)
    top = sorted(support,key=lambda n:(-int(rows[n][6]),n))[:20]
    print('Top twenty',sum(int(rows[n][6]) for n in top))
    for n in top:
        options = [path for j,path in paths.items() if info[j][0]==n]
        chain = min(options,key=len,default=[])
        print(n,rows[n][6], ' -> '.join(':'.join(info[j]) for j in chain) or 'source inspection')

    cuts = {n:list(map(int,r)) for n,*r in load(root,'cuts')}
    assert cuts.keys() == support-protected
    for n,r in cuts.items():
        assert r[:5] == guarded[n] and r[5] == int(rows[n][6])
    print('Layout difference',sum(r[5]-r[6] for r in cuts.values()))


def census(path):
    rows = {}
    for line in path.read_text().splitlines():
        v = [s.strip() for s in re.split(r'(?<!\\)\|',line)[1:-1]]
        if len(v)>=14 and v[-6]=='proof':
            rows[v[0]]=v
    return rows


if __name__ == '__main__':
    path = Path(__file__).resolve().parents[1]/'StepCensus2752.md'
    steps = census(path)
    result = estimate(Path(sys.argv[1]),steps)
    for k,tag in result[0].items():
        if not steps[k][7].endswith(' · FS '+tag):
            raise ValueError(k)
    if headline(result) not in path.read_text():
        raise ValueError('totals')
    print(headline(result))
    print(result[2],result[3],result[4],result[5])
    if '--paired' in sys.argv[2:]:
        alternate = estimate(Path(sys.argv[1]),steps,CONTROL_GROSS)
        checks = totals(alternate,CONTROL_GROSS)
        assert checks[4]==totals(result)[4]
        print('Control gross sensitivity',CONTROL_GROSS,'CPU',checks[7][1],'wall',checks[8][1])
    if '--reach' in sys.argv[2:]:
        reach(Path(sys.argv[1]), steps)
    if '--support' in sys.argv[2:]:
        support_audit(Path(sys.argv[1]), steps, Path(sys.argv[sys.argv.index('--support')+1]))
    if '--tariff' in sys.argv[2:]:
        tariff_check(Path(sys.argv[1]))
