"""Static accounting for ReaderUntimed2752. No elaboration or source writes."""
from collections import Counter, defaultdict
import csv
from math import comb
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
prefixes = ('PairedLowRun PairedLow PairedHigh RimArithmeticFusion RimArithmetic '
            'FinalPProductCell FinalPProduct FinalP ChainBins ChainCompact ChainRadius '
            'ChainRim Chain SmallPanelProd SmallPanel SmallUpper Small Check MEval Eval '
            'ContactsPair Contacts').split()


def family(m):
    s = re.sub(r'^(Uniform275[24]|Alias29)', '', m)
    for p in prefixes:
        if s.startswith(p):
            return p
    return re.split(r'(?<=[a-z])(?=[A-Z])|\d|\.', s)[0] or 'other'


def header(text):
    result = []
    for line in text.splitlines():
        words = line.partition('--')[0].split()
        if not words:
            continue
        if words[0] not in ('prelude','import','public','meta','module'):
            break
        if 'import' in words:
            result.extend(w.strip('«»') for w in words[words.index('import')+1:])
    return tuple(result)


def sources(mods, excluded):
    graph, stats, candidates = {}, defaultdict(Counter), set()
    packets = Counter()
    rank_groups = Counter()
    chunks = Counter()
    bins = set()
    upper = set()
    pages = Counter()
    for m,row in mods.items():
        base = excluded if row['kind']=='excluded' else root/'src'
        data = (base/(m.replace('.','/')+'.lean')).read_bytes()
        assert len(data)==int(row['bytes']),m
        if len(data)>100000 and 'GatherPool' not in m and 'Store' not in m:
            data = re.sub(rb'0x[0-9a-fA-F]+',b'0x0',data)
        text = re.sub(r'/-.*?-/','',data.decode(),flags=re.S)
        graph[m] = header(text)
        if row['best_s']:
            continue
        text = re.sub(r'--[^\n]*','',text)
        s = stats[family(m)]
        s['n'] += 1
        s['bytes'] += int(row['bytes'])
        s['excluded'] += row['kind']=='excluded'
        checks = len(re.findall(r'\bdecide\s+\+kernel\b',text))
        evals = text.count('eval%')
        s['kernel'] += checks
        s['eval'] += evals
        s['marked'] += bool(checks or evals)
        if not (checks or evals) and row['kind']=='main' and int(row['bytes'])<=8192:
            candidates.add(m)
        if 'FinalPProductRankCertK_' in m:
            groups = re.findall(r'^theorem grpK_\w+ :\s+checkOneGroup .*',text,re.M)
            if groups:
                assert all(line.count('finishD ')==2 for line in groups)
                rank_groups[m] = len(groups)
        if 'SmallUpper' in m:
            for args in re.findall(r'eval% Generator.hintUpper ((?:[0-9]+ ){4}[0-9]+)',text):
                u,b,r,x,y = map(int,args.split())
                assert b in (0,1)
                length = 9-b
                pages['pages'] += 1
                pages['positions'] += length**2
                pages['entries'] += length**2*(9-r)
                upper.update((u,b,x,y,z,w) for z in range(length) for w in range(length))
        if 'ChainBins' in m:
            for args in re.findall(r'eval% hintChunk ((?:[0-9]+ ){6}[0-9]+)',text):
                u,b,n,x,y,z,h = map(int,args.split())
                length = (7 if b==0 else 6 if b==1 else 8 if b<8 else 7)+2
                chunks['slices'] += 1
                chunks['positions'] += length*h
                chunks['entries'] += length*h*(5*min(4,n)+1)
                bins.update((u,b,x,y,i,w) for i in range(z,z+h) for w in range(length))
        if 'ContactsPairGatherPool' in m:
            for name,a,b,c in re.findall(r'^def (packet\w+) := trio (0x\w+) (0x\w+) (0x\w+)$',text,re.M):
                g = re.search(r'theorem '+name+r'_ok : agrees (\d+ \d+ \d+ \d+) (true|false) (true|false) '+name+r' := by decide \+kernel',text)
                assert g,name
                packets['trios'] += 1
                packets['zero'] += not any(int(x,16) for x in (a,b,c))
                packets['forced'] += (2 if g[2]=='true' else 0)
                if g[2]=='true':
                    assert int(a,16)==int(b,16)==0
    seed = 'Uniform2752FinalPProductRankSlicesAll'
    assert '"'+seed+'"' in (root/'lakefile.toml').read_text()
    seen, stack = set(), [seed]
    users = defaultdict(set)
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        for dep in graph[m]:
            if dep in graph:
                users[dep].add(m)
                stack.append(dep)
            else:
                assert dep.split('.')[0] in ('Init','Lean','Std','Mathlib','VCVio','RiscvZkvm'),dep
    assert seen==set(mods),(len(seen),len(mods))
    # Only consecutive single-import edges with one consumer, no overlap.
    succ = {}
    for m in candidates:
        if len(users[m])==1:
            v, = users[m]
            if v in candidates and family(v)==family(m) and graph[v]==(m,):
                succ[m]=v
    pairs = []
    for m in sorted(set(succ)-set(succ.values())):
        while m in succ:
            pairs.append((m,succ[m]))
            if succ[m] not in succ:
                break
            m = succ[succ[m]]
    for m,v in pairs:
        stats[family(m)]['pairs'] += 1
    print('rank slices and groups',len(rank_groups),sum(rank_groups.values()))
    print('upper',len(upper),sorted(pages.items()))
    print('bins',len(bins),sorted(chunks.items()))
    print('root',seed,len(seen),'gather',sorted(packets.items()))
    keys = 'n bytes excluded marked kernel eval pairs'.split()
    print('family',*keys)
    for g,s in sorted(stats.items(),key=lambda kv:(-kv[1]['n'],kv[0])):
        print(g,*(s[k] for k in keys))
    print('total',len(stats),'families',*(sum(s[k] for s in stats.values()) for k in keys))
    if '--modules' in sys.argv:
        for m in sorted(mods):
            if not mods[m]['best_s']:
                print('member',family(m),m)
    if '--pairs' in sys.argv:
        for m,v in pairs:
            print('join',m,v)


def rank(n, coords):
    v = 0
    for d,a in zip(range(len(coords),0,-1),coords):
        assert a<=n
        v += comb(n+d,d)-comb(n-a+d,d)
        n -= a
    return v


def tags(excluded,b):
    name = 'Uniform2754ChainCompactStore'+(str(b) if b else 'Root')
    text = (excluded/(name+'.lean')).read_text()
    line = next(x for x in text.splitlines() if x.startswith('def tags '))
    starts = int(re.search(r'def starts .*?fieldAt 24 (0x\w+)',text)[1],16)
    blocks = [int(x,16) for x in re.findall(r'0x\w+',line)]
    assert sorted(map(int,re.findall(r'if i < (\d+) then',line)))==list(range(512,512*len(blocks),512))
    assert line.endswith('(i%512)') and '(i%128)' in text
    shared = 'def read (q _u i' in text
    words = [((v>>(i*53))%2**53) for v in blocks for i in range(512)]
    def read(q,u,i):
        j = q-1 if shared else 3*(q-1)+(16,32,64).index(u)
        idx = ((starts>>(24*j))%(1<<24))+i
        return words[idx]
    return read


def panel(mods,excluded):
    stores = [tags(excluded,b) for b in range(11)]
    counts = Counter()
    for m,row in mods.items():
        g = re.fullmatch(r'Uniform2754SmallPanelProd(\d+)_(\d+)_(\d+)',m)
        if not g or row['best_s']:
            continue
        q,u,b = map(int,g.groups())
        n = min(9,q)
        counts['pages'] += 1
        for k in range(min(8,n)+1):
            cap = min(4,8-k)
            for x in range(n-k+1 if b else 1):
                for y in range(n-k-x+1 if b else 1):
                    for h in range(n-k-x-y+1 if b>=2 else 1):
                        span = n-k-x-y-h if b>=3 else 0
                        both = set()
                        detail = set()
                        for high in range(2 if span else 1):
                            idx = (k if not b else rank(n,[k,x,y]) if b==1 else
                                   high*comb(n+4,4)+rank(n-high,[k,x,y,h]))
                            counts['code tests'] += 1
                            if stores[b](q,u,idx)<2**52:
                                continue
                            counts['charges'] += 1
                            w = high*span
                            z = q-k-x-y-h-w
                            keys = [(l,a+t) for l in range(min(h,cap)+1)
                                    for a in range(min(w,cap-l)+1)
                                    for t in range(min(z,cap-l-a)+1)]
                            counts['terms'] += len(keys)
                            counts['grouped'] += len(set(keys))
                            both.update(keys)
                            good = [(l,t) for l,t in keys if t<=n-k-x-y-h and (b or t==0)]
                            counts['detail'] += len(good)
                            counts['grouped live'] += len(set(good))
                            detail.update(good)
                        counts['shared live'] += len(detail)
                        counts['shared'] += len(both)
    print('panel',sorted(counts.items()))


def legacy(mods):
    totals = Counter()
    for q in range(16,29):
        name = f'Alias29Check{q}A'
        assert not mods[name]['best_s']
        assert f'suggestTables 16 {q}' in (root/'src'/(name+'.lean')).read_text()
        for j in range(1,11):
            groups = set()
            for tx in range(2 if j in (9,10) else 1):
                for ty in range(2 if j>=10 else 1):
                    for z in range(11 if j>=3 else 1):
                        for y in range(ty,11-z if j>=2 else 1):
                            for x in range(tx,11-y-z):
                                for k in range(11-x-y-z):
                                    totals['keys'] += 1
                                    for c in range(7):
                                        for a in range(1 if j==1 else 7-c):
                                            t = k+a+c
                                            if t+x+y<11:
                                                totals['edges'] += t+1
                                                groups.add((k,x,y,tx,ty,a,c))
            totals['groups'] += len(groups)
            totals['records'] += sum(k+a+c+1 for k,x,y,tx,ty,a,c in groups)
    print('legacy',sorted(totals.items()))


if __name__=='__main__':
    with open(sys.argv[1],encoding='utf-8') as f:
        mods = {r['module']:r for r in csv.DictReader(f,delimiter='\t')}
    excluded = Path(sys.argv[2])
    sources(mods,excluded)
    panel(mods,excluded)
    legacy(mods)
