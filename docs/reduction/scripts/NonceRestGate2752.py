"""Non-Product matched samples. Arguments: census directory, queue builds, ResourceHistory2752.py at e4d24fb1c."""
from pathlib import Path
from hashlib import sha256
from collections import defaultdict,Counter
import re,sys
s,b=map(Path,sys.argv[1:3])
sizes={m:int(v) for m,v,l in (r.split('\t') for r in (s/'projection/sizes.tsv').read_text().splitlines()[1:])}
for r in (s/'projection/redirects.tsv').read_text().splitlines()[1:]:
    m,_,_,d=r.split('\t')
    sizes[m]-=int(d)
def group(m):
    if re.search('FinalPProduct|^ProductScalar',m):return 'Product'
    if re.search('^Uniform2752(Interior|Retain|WalkGuard|LatePort|LocalFourHM1)|^LowBalance2752|^Uniform2754(ChainLateProof|LateProduct)|^LateDirect|^Retain|^Heavy',m):return 'suppliers'
    if re.search('Reader|Coupled',m):return 'reader'
    if re.search('Keygen|Verif|Image',m):return 'image'
    if 'Sign' in m:return 'sign'
    if 'RimArithmetic' in m:return 'rim'
    if 'Load' in m:return 'load'
    if 'Chain' in m:return 'chain'
    if re.search('Paired|Ordinary',m):return 'pair'
    return 'rest'
from hashlib import sha1
from subprocess import check_output
def blobs(rev):
    return {p[:-5]:meta.split()[2] for meta,p in (x.split('\t') for x in check_output(['git','ls-tree',rev+':src'],text=True).splitlines()) if p.endswith('.lean')}
base=blobs('cae8a714ff')
data={}
jobs=0
for p in sorted(b.iterdir()):
    key=p.name.removeprefix('P-')
    if not re.match(r'\d{8}T\d{6}-',key) or key[:15]>='20261231T000000':continue
    if not (b.parent/'done'/(p.name+'.json')).exists():continue
    jobs+=1
    for l in p.glob('*.log'):
        m=l.stem
        if m not in sizes or group(m)=='Product':continue
        src=l.with_suffix('.lean')
        if not src.exists() or src.stat().st_size!=sizes[m] or not l.with_suffix('.olean').exists():continue
        if m not in base or sha1(f'blob {sizes[m]}\0'.encode()+src.read_bytes()).hexdigest()!=base[m]:continue
        body=l.read_bytes()
        if b'error:' in body:continue
        a=re.findall(rb'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys',body)
        if not a:continue
        r,u,k=map(float,a[-1])
        data[m]=min(data.get(m,(float('inf'),)),(round(u+k,2),u,k,r,p.name))
print('jobs',jobs,len(sizes),len(data))
for g in sorted(set(map(group,sizes))):
    ms={m for m in sizes if group(m)==g}
    obs=ms&data.keys()
    print(g,len(ms),sum(sizes[m] for m in ms),len(obs),sum(sizes[m] for m in obs),*[round(sum(data[m][i] for m in obs),2) for i in range(3)])

for pat in ['A','Stage[123](?![0-9])','Stage(?:[4-9]|10)','']:
    sub=[m for m in data if re.match('Uniform2754Load1[5-9]'+pat,m) or re.match('Uniform2754Load2[01]'+pat,m)]
    print('load',pat,len(sub),[round(sum(data[m][i] for m in sub),2) for i in range(3)])
from statistics import median,mean
print("sample digest",sha256("".join(m+' '+' '.join(map(str,data[m]))+'\n' for m in sorted(data)).encode()).hexdigest())
import runpy
inventory=runpy.run_path(str(Path(sys.argv[3])))['inventory'](s/'projection/sizes.tsv')
H={m:(float(u)+float(k),float(u),float(k)) for g,m,t,u,k in (r.split() for r in (s/'cpu').read_text().splitlines()) if g.split('.')[0] in ['3','7']}
V={line.split()[1] for line in (s/'cpu').read_text().splitlines() if line.startswith('8.3 Verifier')}
assert len(V)==81
names={m for m in sizes if group(m) not in ['Product','suppliers']}-V
extra={m for m,(g,_,_) in inventory.items() if g.split('.')[0] in ['3','7']}-names
print('base',len(names),'extra',len(extra),'V',len(V))
obs={m:v[:3] for m,v in data.items() if m in names}
obs.update({m:v for m,v in H.items() if m in extra})
print('measured',len(obs),'sums',[round(sum(r[i] for r in obs.values()),2) for i in range(3)])
U=len(names|extra)-len(obs)
proxy=[v[0] for m,v in obs.items() if group(m)!='load']
print('U',U,'proxy',len(proxy),min(proxy),median(proxy),mean(proxy))
fixed=29567.01524249384
for rate in (0,7.2,median(proxy),mean(proxy)):
    for saving in (0,5.76,7.2):
        launches=(len(names|extra)+11)//12
        t=fixed+sum(max(0,v[0]-saving) for v in obs.values())+U*max(0,rate-saving)+launches*saving
        print('cost, saving, launches, work, gap',round(rate,2),saving,launches,round(t,2),round(72000-t,2))
print('fixed+observed',fixed+sum(v[0] for v in obs.values()))
print('largest nonload',sorted([(v[0],m) for m,v in obs.items() if group(m)!='load'],reverse=True)[:10])

def cost(rate,saving,cap=12):
    return fixed+sum(max(0,r[0]-saving) for r in obs.values())+U*max(0,rate-saving)+((len(names|extra)+cap-1)//cap)*saving
load={m:v for m,v in obs.items() if re.match('Uniform2754Load(1[5-9]|2[01])',m)}
assert len(load)==106
load_after=sum(max(0,r[0]-5.76) for r in load.values())
print('Load removable',load_after)
print('median sans Load',cost(median(proxy),5.76)-load_after)
print('threshold net',(72000-cost(0,5.76))/U)
for cut in (0,0.5,0.8):
    for rate in (0.94,2,3,4.46):
        print(cut,rate,round(72000-cost(5.76+rate,5.76)+load_after*cut,2))
print('full system elimination user only',fixed+sum(v[1] for v in obs.values())+median(v[1] for m,v in obs.items() if group(m)!='load')*U)
print('CPU savings if 20 files',cost(median(proxy),5.76)-cost(median(proxy),5.76,20))
