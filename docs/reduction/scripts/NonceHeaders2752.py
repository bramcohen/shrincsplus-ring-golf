"""Partition SourceStructure2752 at f5ee41038 without changing its totals."""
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
detail={}
claims=[]
scans={}
commands=defaultdict(Counter)
def classify(x,m):
    fine=defaultdict(Counter)
    detail[m]=fine
    cur=None
    kind=None
    def add(line,k):
        v=len(line)-sum(len(t[0]) for t in number.finditer(line))
        if k=='setup':
            fine['setup']['other']+=v
        elif k=='statement':
            sub=head.match(line)
            name=b''
            if sub:
                token=re.match(rb' +([^ (){}:\[\]\n]+)',line[sub.end():])
                if token:name=token[1]
            n=len(name)-sum(len(t[0]) for t in number.finditer(name))
            p=len(sub[0]) if sub else 0
            fine[k]['keyword/attributes']+=p
            fine[k]['names']+=n
            fine[k][kind]+=v-p-n
            if cur is not None:
                cur.append(line.replace(name,b'_',1) if name else line)
        return v

    c=Counter()
    clean=blocks.sub(b'',x)
    c['comment']=len(x)-len(clean)
    scans[m]=clean
    state='setup'
    for l in clean.splitlines(True):
        y=l.strip()
        if not y or y.startswith((b'--',b'/-',b'#',b'@[',b'set_option ',b'open ',b'variable ',b'namespace ',b'end ',b'section ',b'noncomputable section',b'import ')) and not head.match(l):
            if not y.startswith((b'namespace ',b'end ')):
                tag=next((w.decode() for w in (b'open ',b'set_option ',b'variable ',b'#print axioms ',b'#',b'@[',b'--',b'/-',b'import ',b'section ',b'noncomputable section') if y.startswith(w)),'blank')
                fine['setup'][tag]+=len(l)
                if tag in ('open ','set_option '):commands[tag][y]+=1
            c['scope' if y.startswith((b'namespace ',b'end ')) else 'setup']+=len(l)
            continue
        if re.match(rb'^(?:private )?def .*? := \[[-0-9, ()\[\]]+\]\s*$',l):
            left,_,right=l.partition(b':=')
            kind='definition'
            cur=None
            fine['statement'][kind]+=len(left)+2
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
            kind='theorem' if h[1] in (b'theorem',b'lemma',b'example',b'instance') else h[1].decode()
            cur=[]
            claims.append((m,kind,cur))
        def take(line,k):
            n=sum(len(v[0]) for v in number.finditer(line))
            c['literal']+=n
            c[k]+=add(line,k)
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
                    c=classify(body if len(body)==n else x,m)
                    if len(body)!=n:c['setup']-=old[m]
                    if len(body)!=n:detail[m]['setup']['import ']-=old[m]
                    assert min(c.values())>=0
                    for k in ['setup','statement']:assert sum(detail[m][k].values())==c[k],(m,k,c[k],detail[m][k])
                    break
            table[m]=c
        cat.stdin.close()
    raw=Counter()
    for c in table.values():raw.update(c)
    print('raw',raw)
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
    after=Counter()
    for c in table.values():after.update(c)
    print('after',after)
    for k in ('statement','setup'):
        total=Counter()
        for m,sub in detail.items():
            parts=sub[k]
            if not table[m][k]:continue
            assert min(parts.values())>=0,(m,k,parts)
            total.update(dict(spread(sorted(parts.items()),table[m][k])))
        print(k,total,sum(total.values()))
    assert after['statement']==8244250
    assert after['setup']+after['scope']+after['comment']+13*8695+12*3199==4708093
    print('claims',len(claims))
    def eligible(m):
        return not re.search('FinalP|Interior|Salt|ShrinkTrim|RimArithmetic|Ordinary|PairedLow|Outside|Transport|ChainRadius|Alias29Contacts|High|Verif|Load|Alias29Check|ChainRim|Alias29Eval|Alias29Cached|Image|Nonce|Sign|Product|Uniform2754(Final|.*Ledger|Remaining|Limited|ChainBins|Replay|Certified)',m)
    for group in (scans,{m:v for m,v in scans.items() if eligible(m)}):
        inline=Counter()
        rep=Counter()
        for m,src in group.items():
            tail=re.split(rb'(?m)^(?:private |noncomputable )?(?:theorem|def|lemma|abbrev|instance|structure) ',src,maxsplit=1)
            if len(tail)<2:continue
            inline.update(re.findall(rb'(?m)^set_option .* in$',src))
            rep.update({k:n-1 for k,n in Counter(re.findall(rb'(?m)^set_option .* in$',src)).items() if n>1})
        print('inline',len(group),sum((len(k)+1)*v for k,v in inline.items()),inline.most_common(4))
        print('rep',sum((len(k)+1)*v for k,v in rep.items()),rep.most_common(4))
    for key in (b'set_option profiler true in',b'set_option maxHeartbeats 0 in'):
        print(Counter(family(m) for m,x in scans.items() for _ in range(x.count(key))).most_common(6))

    wp=folder.parent/'window780.tsv'
    assert hashlib.sha256(wp.read_bytes()).hexdigest()=='6a73152d19401fac81cf8dbbd7ab89f7e227bf616146ee553b949c0f8d312359'
    windows=[l.split()[1:] for l in wp.read_text().splitlines()]
    def enclosed(x):
        if b'/-' in x or b'-/' in x:return False
        lines=[l for l in x.splitlines() if l.strip() and not l.startswith(b'--')]
        if lines.count(b'noncomputable section')!=1:return False
        i=lines.index(b'noncomputable section')
        if any(not l.startswith((b'import ',b'namespace ',b'open ',b'set_option ')) or l.endswith(b' in') for l in lines[:i]):return False
        closings=[b'end '+l[10:] for l in reversed(lines[:i]) if l.startswith(b'namespace ')]
        return lines[-1-len(closings):]==[b'end']+closings
    for mode in ('all','residual'):
        runs=Counter()
        for ms in windows:
            n=0
            for m in ms+['']:
                if m in scans and (mode=='all' or eligible(m)) and enclosed(scans[m]):
                    n+=1
                else:
                    if n:runs[n]+=1
                    n=0
        print(mode,'outer',sum(k*v for k,v in runs.items()),sum(runs.values()),sum((k-1)*v*26 for k,v in runs.items()),runs.most_common(6))
    ps={m:len(re.findall(rb'(?m)^set_option profiler true in\n',x))
        for m,x in scans.items() if re.fullmatch(r'ShrinkTrimB\d+At\d+Slice2752',m)}
    print('profiles',len(ps),sum(v>0 for v in ps.values()),sum(ps.values()),28*sum(ps.values()))
    print('profiles sample',list(ps.items())[:3])
    for tag,c in commands.items(): print(tag,c.most_common(9))
    print('profiler',Counter(re.sub('[0-9].*','',m) for m,x in scans.items() for _ in range(x.count(b'set_option profiler true in'))).most_common(10))
    for replace in (False,True):
        buckets=defaultdict(list)
        for m,kind,ls in claims:
            if kind!='theorem' or not ls or not ls[-1].endswith(b':='):continue
            h=b' '.join(b''.join(ls).split())
            if replace:h=re.sub(rb'[0-9]+',b'0',h)
            buckets[h].append(m)
        d=Counter({k:len(k)*(len(set(v))-1) for k,v in buckets.items() if len(set(v))>1})
        print('cross',replace,len(d),sum(d.values()))
        for k,n in d.most_common(3):print(n,len(set(buckets[k])),buckets[k][0],k[:60])
        residual=Counter({k:len(k)*(len(set(m for m in v if eligible(m)))-1) for k,v in buckets.items() if len(set(m for m in v if eligible(m)))>1})
        print('residual duplicate',len(residual),sum(residual.values()))
        for k,n in residual.most_common(5):print(n,buckets[k][0],k[:72])
if __name__=='__main__':
    main(Path(sys.argv[1]))
