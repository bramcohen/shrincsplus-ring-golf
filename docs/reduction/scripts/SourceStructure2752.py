"""Lexical attribution of the S scenario. No Lean or import resolution."""
from collections import Counter, defaultdict
from pathlib import Path
import csv
import hashlib
import re
import subprocess
import sys

def family(m):
    short=re.sub('^Uniform275[24]','',m)
    for pat in ('FinalPProductCell[0-9]+_[0-9]+Step','FinalPProductCell[0-9]+_[0-9]+Defs',
                'FinalPProductCell','FinalPProductFullLow','FinalPProductRank','FinalPProduct',
                'ProductScalar','RimArithmeticEnd','RimArithmeticFusion','RimArithmeticScale',
                'RimArithmetic','PairedLow','PairedHigh','ChainRadius','ChainWarm','ChainRim',
                'Chain','Outside','Transport','FinalP','Ordinary','Alias29Contacts','Alias29Cached',
                'Alias29Check','Alias29Eval','Alias29Tree','Alias29Sr','Alias29Diff','Alias29Pin',
                'Alias29Column','Keygen','Sign','Verif','Load','High','Root','Shrink','HT','Small'):
        if re.match(pat,short):
            return re.sub(r'\[0-9\]\+_\[0-9\]\+','',pat)
    return re.match(r'Alias29[A-Z][a-z]*|[A-Z][a-z]*|.',short)[0]

def git(*args):
    return subprocess.check_output(['git', *args])

def spread(pairs,amount):
    pairs=sorted(pairs)
    total=sum(w for _,w in pairs)
    assert 0<=amount<=total,(amount,total)
    seen=0
    for name,w in pairs:
        yield name,(seen+w)*amount//total-seen*amount//total
        seen+=w

blocks=re.compile(rb'^/-((?:(?!/-|-/).)*?)-/[ \t]*\n',re.M|re.S)
head=re.compile(rb'^(?:@\[[^\n]*?\] *)?(?:(?:private|noncomputable|protected|local|unsafe|partial) )*(theorem|lemma|example|def|instance|abbrev|structure|class|inductive)\b')
number=re.compile(rb'0x[0-9a-fA-F]+|(?<![a-zA-Z_0-9])[0-9]{5,}')
def classify(x):
    c=Counter()
    clean=blocks.sub(b'',x)
    c['comment']=len(x)-len(clean)
    state='setup'
    for l in clean.splitlines(True):
        y=l.strip()
        if not y or y.startswith((b'--',b'/-',b'#',b'@[',b'set_option ',b'open ',b'variable ',b'namespace ',b'end ',b'section ',b'noncomputable section',b'import ')) and not head.match(l):
            c['scope' if y.startswith((b'namespace ',b'end ')) else 'setup']+=len(l)
            continue
        if re.match(rb'^(?:private )?def .*? := \[[-0-9, ()\[\]]+\]\s*$',l):
            left,_,right=l.partition(b':=')
            c['statement']+=len(left)+2
            c['literal']+=len(right)
            state='body'
            continue
        if re.match(rb'^theorem q[0-9]+[LR]+ ',l) or re.match(rb'^(?:private )?theorem [^ ]*\d[^ ]* .*:= by decide \+kernel',l):
            c['case']+=len(l)
            state='proof'
            continue
        h=head.match(l)
        if h:
            state='claim' if h[1] in (b'theorem',b'lemma',b'example',b'instance') else 'definition'
        def take(line,k):
            n=sum(len(v[0]) for v in number.finditer(line))
            c['literal']+=n
            c[k]+=len(line)-n
        if state in ('claim','definition') and b':=' in l:
            left,_,l=l.partition(b':=')
            take(left+b':=','statement')
            state='proof' if state=='claim' else 'body'
        cases=y.startswith((b'| ',b'case ',b'\xc2\xb7 ')) or re.search(rb'^(?:private )?theorem [^ ]*\d[^ ]* .*:= by decide \+kernel',l)
        take(l,'case' if cases else {'claim':'statement','definition':'statement'}.get(state,state))
    assert sum(c.values())==len(x)
    return c

def main(folder):
    files=[folder/'sizes.tsv',folder/'graph.tsv']
    assert [hashlib.sha256(f.read_bytes()).hexdigest() for f in files]==[
        '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13',
        'e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc']
    rows={r['module']:r for r in csv.DictReader(files[0].open(),delimiter='\t')}
    sizes={m:int(r['bytes']) for m,r in rows.items()}
    old={m:sum(8+len(t.encode()) for t in deps.split()) for m,deps in csv.reader(files[1].open(),delimiter='\t')}
    assert sum(old.values())==689677
    candidates=defaultdict(list)
    for ref in ['6263f64d0','cae8a714ff','315d20a4c','d4b7c89d3','7c68225eb','c62a59a2c']:
        for line in git('ls-tree','-rl',ref,'src/').splitlines():
            _,_,oid,n,path=line.split(maxsplit=4)
            m=path.decode()[4:-5]
            if m not in sizes and m.endswith('Closed2752'):
                m=m.removesuffix('Closed2752')
            if m in sizes and rows[m]['origin']=='src':
                candidates[m].append((int(n),oid))
    table={}
    with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as cat:
        for m,size in sorted(sizes.items()):
            n=size-old[m]
            c=Counter(unknown=n)
            for length,oid in sorted(candidates[m],key=lambda z:abs(z[0]-size)):
                if abs(length-size)>256:break
                cat.stdin.write(oid+b'\n')
                cat.stdin.flush()
                assert int(cat.stdout.readline().split()[2])==length
                x=cat.stdout.read(length)
                assert cat.stdout.read(1)==b'\n'
                if m.startswith('Uniform2754PairedLowWidthRun'):
                    x=x.replace(b'.PairedLow.WidthReplay\n',b'.PairedLow\n')
                    length=len(x)
                body=re.sub(rb'^import [^\n]+\n',b'',x,flags=re.M)
                if len(body)==n or length==size:
                    c=classify(body if len(body)==n else x)
                    if len(body)!=n:c['setup']-=old[m]
                    assert min(c.values())>=0
                    break
            table[m]=c
        cat.stdin.close()
    def charge(names,cols,amount):
        for (m,k),saving in spread([((m,k),table[m][k]) for m in names for k in cols if table[m][k]],amount):
            table[m][k]-=saving
    def match(pattern):
        return [m for m in table if re.match(pattern,m)]
    common=['proof','statement','body','case','literal','setup']
    charge(table,['comment'],1200000)
    charge([m for m in table if not m.endswith('FullLowDefs')],['scope'],500000)
    charge(match('Uniform2752FinalPProductCell[0-9]+_[0-9]+Step'),['statement','proof','case'],1803139)
    charge(match('Uniform2752FinalPProductCell[0-9]+_[0-9]+Defs'),['case','literal','body'],1406363)
    charge(match('Alias29(Eval|CachedRows)'),['literal'],1192231)
    charge(match('Uniform2752FinalPProductFullLowDefs'),common,653039)
    for name,delta in [('EBankDefs',180239),('EndExact78Closed2752',640097),('FusionEarly34DataClosed2752',409411),('EndIntervalFresh28',218553)]:
        charge([m for m in table if m.endswith(name)],['literal'],delta)
    assert sum(map(sum,(c.values() for c in table.values())))+13*8695+12*3199==44301040
    for q,u in [(6,16),(7,16),(8,16),(9,32),(10,32),(11,32),(26,32)]:
        names=match(f'(Uniform2752FinalPProductCell|ProductScalar){q}_{u}(?![0-9])')
        charge(names,common+['scope','comment','unknown'],sum(sizes[m] for m in names)//3)
    grouped=defaultdict(Counter)
    for m,c in table.items():
        c['setup']+=13+c.pop('scope',0)+c.pop('comment',0)
        grouped[family(m)].update(c)
    if len(sys.argv)>2:
        Path(sys.argv[2]).write_text(''.join(f'{m} {sum(c.values())}\n' for m,c in sorted(table.items())))
    grouped['BundleEdges']['setup']+=12*3199
    total=sum(grouped.values(),Counter())
    assert sum(total.values())==43731904
    def show(name,c):
        print(name,sum(c.values()),*[c[k] for k in 'literal case proof statement body setup unknown'.split()])
    show('total',total)
    for subset in (grouped,table):
        print('name bytes literal case proof statement body setup unknown')
        for m in sorted(subset,key=lambda m:-sum(subset[m].values()))[:30]:
            show(m,subset[m])
    print('proportional',list(spread(list(enumerate(total[k] for k in 'literal case proof statement body setup unknown'.split())),10177472)))
    print('top20files',sum(sorted((sum(c.values()) for c in table.values()),reverse=True)[:20]))
    print('first20',sum(sorted((sum(c.values()) for c in grouped.values()),reverse=True)[:20]))
    print('opaque',sum(c['unknown']>0 for c in table.values()))
if __name__=='__main__':
    main(Path(sys.argv[1]))
