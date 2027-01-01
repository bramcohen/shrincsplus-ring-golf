#!/usr/bin/env python3
# estimator.py: estimate the Linux peak of every module in the closure of SignLogCompleteAssembly2752 from repo data only.
#   est_peak = load_RSS(imports) + 20 MB * kernel_seconds
# inputs: closure.txt, imports.tsv, src/*.lean (sizes, static heaviness), data/build_timings.csv (1,812 rows: wall_s,cpu_s,peak_mib)
import csv,os,re,math,statistics,collections
cl=[l.strip() for l in open('closure.txt')]
imp={l.split('\t')[0]:l.rstrip('\n').split('\t')[1].split() for l in open('imports.tsv')}
sz={m:os.path.getsize(f'src/{m}.lean') for m in cl}
tri={r['module']:r for r in csv.DictReader(open('triage.tsv'),delimiter='\t')}
tim={r['module']:r for r in csv.DictReader(open('data/build_timings.csv'))}
# transitive import bytes (cl is topological, imports first)
tr={}
for m in cl:
    s=set()
    for i in imp[m]: s|=tr[i]; s.add(i)
    tr[m]=s
tb={m:sum(sz[i] for i in tr[m]) for m in cl}            # transitive import source bytes
# --- fit 1: load RSS (MiB) ~ a + b*log(1+trans import MiB), from timed modules, using the LOWEST peaks (load dominates when compute is light)
timed=[m for m in cl if m in tim]
X=[math.log1p(tb[m]/2**20) for m in timed]; Y=[float(tim[m]['peak_mib']) for m in timed]
# bucket by X, take 10th percentile of peak in each bucket as the "load only" level
bk=collections.defaultdict(list)
for x,y in zip(X,Y): bk[round(x*2)/2].append(y)
pts=sorted((k,statistics.quantiles(v,n=10)[0] if len(v)>=10 else min(v)) for k,v in bk.items() if len(v)>=5)
n=len(pts); mx=sum(k for k,_ in pts)/n; my=sum(v for _,v in pts)/n
b=sum((k-mx)*(v-my) for k,v in pts)/sum((k-mx)**2 for k,_ in pts); a=my-b*mx
load=lambda m: max(0.0,a+b*math.log1p(tb[m]/2**20))
# --- fit 2: kernel seconds ~ wall_s (timed) ; untimed: from static score via log-linear fit on timed
def kern(m):
    r=tim.get(m); return float(r['wall_s']) if r else None
sc=lambda m: float(tri[m]['score'])
xs=[math.log1p(sc(m)) for m in timed]; ys=[math.log1p(kern(m)) for m in timed]
mx2,my2=statistics.mean(xs),statistics.mean(ys)
b2=sum((x-mx2)*(y-my2) for x,y in zip(xs,ys))/sum((x-mx2)**2 for x in xs); a2=my2-b2*mx2
kest=lambda m: math.expm1(a2+b2*math.log1p(sc(m)))
# --- known Linux measurements (docs/reduction/LinuxMemory2752.md): guest RSS bytes
known={}
for l in open('docs/reduction/LinuxMemory2752.md'):
    x=re.match(r'\|\s*(\S+)\s*\|\s*(\d+)\s*\|',l)
    if x: known[x.group(1)]=int(x.group(2))/2**20
rows=[]
for m in cl:
    if re.match(r'.*Load(1[5-9]|2[01])Stage',m) : continue
    ld=load(m); k=kern(m); src='timing' if k is not None else 'source-only'
    if k is None: k=kest(m)
    est=ld+20*k
    if m in known: src='current-source fit; pre-C6/C3 measured %.1f GiB (stale)'%(known[m]/1024)
    rows.append((m,est,ld,k,src,tb[m]/2**20,sc(m)))
# --- family analogy: Alias29CheckNN<letter> modules share one source shape per letter; a measured member of the same letter is the best evidence for its unmeasured siblings
meas=collections.defaultdict(list)
for m,v in known.items():
    x=re.fullmatch(r'Alias29Check\d\d([A-Z])',m)
    if x: meas[x.group(1)].append(v)
out=[]
for r in rows:
    m=r[0]; x=re.fullmatch(r'Alias29Check\d\d([A-Z])',m)
    if x and not r[4].startswith('current-source fit; pre-C6') and x.group(1) in meas:
        v=meas[x.group(1)]; e=statistics.median(v)
        r=(m,r[1],r[2],r[3],'current-source fit; same-letter sibling(s) measured pre-C6/C3 at %s GiB (stale)'%('/'.join('%.1f'%(a/1024) for a in sorted(v))),r[5],r[6])
    out.append(r)
rows=out
# --- shape analogy: Uniform2754PairedHighStep<N> / StepU<N> share the source shape (24 'decide +kernel' lines, same limits) of the measured Step9 / StepU64
out=[]
for r in rows:
    m=r[0]
    if not r[4].startswith('current-source fit; pre-C6'):
        ref=None
        if re.fullmatch(r'Uniform2754PairedHighStep\d',m): ref='Uniform2754PairedHighStep9'
        elif re.fullmatch(r'Uniform2754PairedHighStepU\d+',m): ref='Uniform2754PairedHighStepU64'
        if ref: r=(m,r[1],r[2],r[3],'current-source fit; same shape as %s measured pre-C6 at %.1f GiB (stale)'%(ref.replace('Uniform2754PairedHigh',''),known[ref]/1024),r[5],r[6])
    out.append(r)
rows=out
rows.sort(key=lambda r:-r[1])
with open('estimates.tsv','w') as o:
    o.write('module\test_peak_MiB\tload_MiB\tkernel_s\tbasis\ttrans_import_src_MiB\tstatic_score\n')
    for r in rows: o.write('%s\t%.0f\t%.0f\t%.1f\t%s\t%.2f\t%.0f\n'%r)
print('fit load: a=%.0f b=%.0f MiB; fit kernel: a=%.2f b=%.2f (log-log)'%(a,b,a2,b2))
print('modules:',len(rows),' >14 GiB:',sum(1 for r in rows if r[1]>14*1024),' >10 GiB:',sum(1 for r in rows if r[1]>10*1024),' imports-alone>12 GiB:',sum(1 for r in rows if r[2]>12*1024))
for r in rows[:12]: print('  %-48s %6.1f GiB (load %.1f, kernel %.0fs, %s)'%(r[0],r[1]/1024,r[2]/1024,r[3],r[4]))
