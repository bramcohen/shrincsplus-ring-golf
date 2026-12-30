"""Demand counts for ReaderTime2752, using the ranked closure TSV."""
from collections import Counter, defaultdict
import csv
from decimal import Decimal
from pathlib import Path
import re
import runpy
import sys

src = Path(__file__).resolve().parents[1] / 'src'
audit = runpy.run_path(str(src.parent / 'tools/reader_cost_audit.py'))


def inventory(mods):
    prefixes = ('PairedLowRun PairedLow PairedHigh RimArithmeticFusion RimArithmetic '
                'FinalPProductCell FinalPProduct FinalP ChainBins ChainCompact ChainRadius '
                'ChainRim Chain SmallPanelProd SmallPanel SmallUpper Small Check MEval Eval '
                'ContactsPair Contacts').split()
    groups = defaultdict(list)
    for m,r in mods.items():
        s = re.sub(r'^(Uniform275[24]|Alias29)', '', m)
        g = next((p for p in prefixes if s.startswith(p)), None)
        if not g:
            g = re.split(r'(?<=[a-z])(?=[A-Z])|\d|\.', s)[0] or 'other'
        groups[g].append(r)
    missing = Counter()
    for g,rows in groups.items():
        missing[g] = sum(not r['best_s'] for r in rows)
    print('untimed',sum(missing.values()))
    for g,n in missing.most_common():
        if n >= 30:
            timed = [Decimal(r['best_s']) for r in groups[g] if r['best_s']]
            print(g,n,len(timed),sum(timed),sum(int(r['bytes']) for r in groups[g] if not r['best_s']))
    print('smaller',sum(n for n in missing.values() if n<30))
    # Nearest-rank sensitivity model, family first, then pooled fallback.
    pool = sorted(Decimal(r['best_s']) for r in mods.values() if r['best_s'])
    for category in ('local','pooled'):
        v = [Decimal(0)]*3
        count = 0
        for g,n in missing.items():
            sample = sorted(Decimal(r['best_s']) for r in groups[g] if r['best_s'])
            if (len(sample)>=10) != (category=='local'):
                continue
            count += n
            if category=='pooled':
                sample = pool
            for i in range(3):
                v[i] += sample[((i+1)*len(sample)-1)//4]*n
        print(category,count,*v)
    print('pool',*[pool[(i*len(pool)-1)//4] for i in (1,2,3)])
    batches = Counter()
    for m,r in mods.items():
        match = re.fullmatch(r'(Uniform2754PairedLowRun\d+B\d+)X\d+',m)
        if match and not r['best_s']:
            data = (src/(m+'.lean')).read_text()
            if data.startswith('import '+match[1]+'\n') and data.count('import ')==1:
                batches[match[1]] += 1
    print('siblings',sum(batches.values()),len(batches),sum((n+2)//3 for n in batches.values()))
    for pat in (r'Uniform2754Load\d+Stage[123][LR]*',r'Uniform2754Load\d+Stage[4-9]',r'Uniform2754Load\d+Stage10'):
        names = [m for m in mods if re.fullmatch(pat,m)]
        print(pat,len(names),sum(Decimal(mods[m]['best_s']) for m in names))


def load(mods):
    totals = Counter()
    for j in range(1,11):
        seen = set()
        legacy = 0
        for k,x,y,z,tx,ty,tz in audit['keys'](j):
            totals['keys'] += 1
            if j>=8 and not tz and (j>=10 or not ty) and (j in (9,10) or not tx):
                legacy += 1
            for c in range(7):
                for a in range(1 if j==1 else 7-c):
                    t = k+a+c
                    if t+x+y>=11:
                        continue
                    # q>=15 implies n+z>=5+a+c and the loop visits this term.
                    assert 15-k-x-y >= 5+a+c
                    key = k,x,y,tx,ty,a,c
                    for label in (['raw'] if key in seen else ['raw','unique']):
                        totals[label+' groups'] += 1
                        totals[label+' edges'] += t+1
                        totals[label+' panel'] += t if k and t<7 else 0
                        totals[label+' multi'] += t>0
                    seen.add(key)
        if j>=8:
            print('old subset',j,legacy)
    for q in range(15,22):
        assert f'def data : List Tree := suggestTables 16 {q}' in (src/f'Alias29Check{q}A.lean').read_text()
        for name in 'ABCD':
            assert f'Alias29Check{q}{name}' in mods
    print('all seven',sorted((k,7*v) for k,v in totals.items()))


def offers(q,j,s,quota):
    k,x,y,h,w = s
    n = q-k-x-y-h
    for t in range(n+1 if j else 1):
        for l in range(h+1):
            m = t+l
            if k+m>8 or m>4 or q-n+t>9:
                continue
            if t==1 and l==0:
                roles = ([0] if n>w else []) + ([1] if w else [])
            else:
                roles = [2 if l==1 else 0]
            rem = h-l
            end = 9-k-x-y-m
            chord = [0,end] if 3<=j<=9 and 0<rem<end else [rem]
            for r in roles:
                for v in chord:
                    for shift in quota[min(q,q-n+w+t)] if j==3 else [0]:
                        yield (k,x,y,m,r,v),shift


def product(mods):
    text = (src/'Uniform2752FinalPProductEBankDefs.lean').read_text()
    groups = {}
    for a,b,c,d,body in re.findall(r'\| (\d+), (\d+), (\d+), (\d+) => \[([^\]]*)\]',text):
        masks = [(int(x,16)>>9)&0xfffff for x in re.findall(r'0x[0-9a-fA-F]+',body)]
        groups[tuple(map(int,(a,b,c,d)))] = (len(masks),sum(x.bit_count() for x in masks),
                                              sum(bool(x) for x in masks),
                                              sum(min(1,x.bit_count()) if x.bit_count()>=4
                                                  else x.bit_count() for x in masks))
    assert len(groups)==234 and sum(v[0] for v in groups.values())==5138
    states = list(audit['states']())
    cells = [tuple(map(int,g.groups())) for m in mods if
             (g:=re.fullmatch(r'Uniform2752FinalPProductCell(\d+)_(\d+)StepG',m))]
    stats = Counter()
    for q,u in cells:
        defs = (src/f'Uniform2752FinalPProductCell{q}_{u}Defs.lean').read_text()
        body = defs.split(f'def quota{q}_{u} ')[1].split('| _')[0]
        quota = {int(i):[int(s) for s,v in re.findall(r'\((\d+),\s*(\d+),',row) if int(v)]
                 for i,row in re.findall(r'\| (\d+) => \[(.*?)\]',body)}
        mask = int(re.search(r'buildStepBankFast \d+ \d+ 9 (\d+) ',defs)[1])
        assert set(quota)==set(range(q+1)) and all(quota.values())
        assert sum(map(len,quota.values()))==body.split('\n',1)[1].count('(')
        for j in range(11):
            sh = 0 if not j else (1 if u==16 else 2) if j==1 else 4 if j<=7 else 5
            used, rows = set(),set()
            for s in states:
                if not audit['supported'](j,s):
                    continue
                k,x,y,h,w = s
                rows.add((k,x+y,h,w))
                terms = list(offers(q,j,s,quota))
                used.update(terms)
                stats['rows'] += 1
                stats['terms'] += len(terms)
            stats['row keys'] += len(rows)
            cores = {core for core,shift in used}
            active = set()
            for k,x,y,m,v in states:
                if m>4 or k+m>8:
                    continue
                for r in range(3 if m else 1):
                    if j==0 and (not k or x+y+m+v+r):
                        continue
                    if j==1 and v+r or j==2 and r==1 or 3<=j<=9 and v and k+x+y+m+v!=9:
                        continue
                    active.add((k,x,y,m,r,v))
            assert cores <= active and all((mask if j==3 else 1)>>s & 1 for _,s in used)
            mult = mask.bit_count() if j==3 else 1
            for label,items,scale in [('active',active,mult),('hit',[c for c,s in used],1),('core',cores,1)]:
                stats[label+' count'] += len(items)*scale
                for k,x,y,m,r,v in items:
                    e,t,p,h = groups.get((sh,r,k,m),(0,0,0,0))
                    stats[label+' edges'] += e*scale
                    stats[label+' shifts'] += t*scale
                    stats[label+' packed'] += p*scale
                    stats[label+' hybrid'] += h*scale
    print('cells',len(cells),sorted(stats.items()))


if __name__ == '__main__':
    with open(sys.argv[1],encoding='utf-8') as f:
        modules = {r['module']:r for r in csv.DictReader(f,delimiter='\t')}
    inventory(modules)
    load(modules)
    product(modules)
