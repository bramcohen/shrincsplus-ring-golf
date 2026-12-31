"""Audit the Int3i timing logs on the Int3m/n root closure, from a Git checkout."""
import csv, hashlib, re, sys, json, subprocess
from pathlib import Path
from functools import lru_cache

q = Path(sys.argv[1])
job = q/'builds/P-20261231T123730-primary-int3i'
rev = 'd567274d446ca8cf5e1454e2cc4c305627e170eb'
sources={}
groups=[]
for suffix in ('m','n'):
    name='P-20261231T153250-primary-int3'+suffix
    directory=q/'builds'/name
    task=json.loads(next((q/d/(name+'.json')) for d in ('done','running','incoming')
                         if (q/d/(name+'.json')).exists()).read_text())
    assert task['sha']==rev
    with (directory/'MANIFEST.tsv').open() as f:
        rows={r['module']:r for r in csv.DictReader(f,delimiter='\t') if r['origin']!='x'}
    groups.append((task['probe'],set(rows)))
    for n,r in rows.items():
        if n in sources: assert sources[n][0]['sha256']==r['sha256']
        sources[n]=r,directory
assert len(set(groups[0][0]+groups[1][0]))==41
oids={l.split('\t')[1][4:-5]:l.split()[2] for l in subprocess.check_output(
    ['git','ls-tree',rev,'src/'],text=True).splitlines() if l.endswith('.lean')}
graph={}
with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
    for n,(row,d) in sources.items():
        if row['origin']=='extra':
            b=(d/(n+'.lean')).read_bytes()
        else:
            p.stdin.write((oids[n]+'\n').encode())
            p.stdin.flush()
            size=int(p.stdout.readline().split()[2])
            b=p.stdout.read(size)
            assert p.stdout.read(1)==b'\n'
        b=b.replace(b'\r\n',b'\n').replace(b'\r',b'\n')
        assert hashlib.sha256(b).hexdigest()==row['sha256'],n
        graph[n]=re.findall(r'^import (\S+)',b.decode(),re.M)
    p.stdin.close()
for roots,expected in groups:
    todo=roots[:]
    seen=set()
    while todo:
        n=todo.pop()
        if n in seen: continue
        seen.add(n)
        todo.extend(c for c in graph[n] if c in graph)
    assert seen==expected
    print('closure',len(roots),len(seen))
seen=set(graph)
print('extra',sum(r['origin']=='extra' for r,d in sources.values()))
for filename,digest in [
    ('MANIFEST.tsv','c05474f9bcd3e2884b260af722c6ec82c26f41bfc5d8f933c8924da4eb6f3790'),
    ('build.out','82dc1c55bc4acd52bfc8959d14939035c165b2f4e41192b33fbf952a1437d7d0')]:
    assert hashlib.sha256((job/filename).read_bytes()).hexdigest()==digest
with (job / 'MANIFEST.tsv').open() as f:
    manifest = {r['module']:r for r in csv.DictReader(f, delimiter='\t')}
out = (job/'build.out').read_text()
failed = dict(re.findall(r'^(\w+) rc (-?\d+) ',out,re.M))
measured = {}
for log in job.glob('*.log'):
    n = log.stem
    t, = re.findall(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys',log.read_text(),re.M)
    real,user,sys_s = map(float,t)
    assert manifest[n]['state']=='build'
    assert hashlib.sha256((job/(n+'.lean')).read_bytes()).hexdigest()==manifest[n]['sha256']
    if n not in failed:
        assert all((job/(n+ext)).is_file() for ext in ('.olean','.trace'))
    measured[n]=(real,user+sys_s)
print('failures',failed)
def show(label,items):
    keys=list(items)
    print(label,len(keys),round(sum(measured[k][0] for k in keys),2),round(sum(measured[k][1] for k in keys),2))
show('all',measured)
show('success',set(measured)-failed.keys())
print('manifest',len(manifest),'union',len(seen),'intersect',len(seen&manifest.keys()))
show('excluded',measured.keys()-seen)
print('changed',sorted(n for n in measured.keys()&seen if sources[n][0]['sha256']!=manifest[n]['sha256']))
assert {n for n in measured if sources[n][0]['trace']!=manifest[n]['trace']}==set(failed)
show('successful route',(measured.keys()&seen)-failed.keys())
show('reachable logs',seen&measured.keys())
keys=sorted(measured.keys()&seen,key=lambda k:-measured[k][0])
print('next',keys[20],measured[keys[20]])
top=keys[:20]
show('top20',top)
show('top19 success',top[1:])
def critical(savings):
    @lru_cache(None)
    def longest(n):
        w=measured.get(n,(0,))[0]-savings.get(n,0)
        d,p=max([longest(c) for c in graph[n] if c in seen] or [(0,[])])
        return d+w,p+([n] if w else [])
    d,p=max(longest(n) for roots,_ in groups for n in roots)
    print('path',round(d,2),[n for n in p if n in top],len(p))
critical({})
mask='ShrinkMaskColumns2752'
prior=q/'builds/P-20261231T144816-primary-int3k'
with (prior/'MANIFEST.tsv').open() as f:
    old=next(r for r in csv.DictReader(f,delimiter='\t') if r['module']==mask)
assert old['trace']==sources[mask][0]['trace'] and (prior/(mask+'.olean')).is_file()
mask_time=float(re.search(r'([\d.]+) real',(prior/(mask+'.log')).read_text())[1])
assert mask_time==5.35
delta={mask:measured[mask][0]-mask_time}
for i,k in enumerate(top,1):
    t,cpu=measured[k]
    name=k.replace('Alias29ContactsPairGatherQuad','G').replace('Alias29Diff','D')
    src=(job/(k+'.lean')).read_text()
    if name.startswith('G'):
        units=src.count('def packet')
        cost=measured['Alias29ContactsPairGatherIndex4'][0]
        saving=(t-cost)*(units//2)/units
        how=f'{units//2}+{(units+1)//2} packets'
    elif k=='Uniform2754PairedHighDirect':
        saving=t-60
        how='P2 aliases'
    else:
        caps=[int(c) for c in re.findall(r'^theorem lev\d+ : lev \d+ \d+ (\d+) ',src,re.M)]
        assert len(caps)==src.count('theorem lev')
        root=int(re.search(r'(?:^def J : Jn := ⟨\d+,|^theorem root : rt \d+ \d+ )(\d+)',src,re.M)[1])
        fraction=min(root,sum(caps))/(root+sum(caps))
        cost=measured['Alias29SearchSound'][0]
        saving=0.8*(t-cost)*fraction-cost
        how=f'{len(caps)} levels vs root ({sum(caps)}/{root})'
    delta[k]=saving
    print(f'| {i} | {k} | {t:.2f} | {cpu:.2f} | {how} | {saving:.1f} |')
for prefix in ('Alias29ContactsPairGatherQuad','Alias29Diff','Uniform2754V4'):
    show(prefix,[k for k in top if k.startswith(prefix)])

critical({k:delta[k] for k in failed if k in seen})
critical(delta)
print('serial allowance',36000-60-mask_time-sum(measured[n][0] for n in keys if n not in failed))
print('other top reductions',round(sum(delta[n] for n in top[1:]),2))
assert len(keys)==423 and len(seen)==9194
print('untimed',len(seen)-len(keys))
print('cached',sum(manifest[k]['state']=='cached' for k in seen&manifest.keys()))
print('missing vs manifest',len(seen-manifest.keys()))
print('refs',[(k,measured[k]) for k in ('Alias29SearchSound','Alias29SearchRows','Alias29ContactsPairGatherIndex4')])
