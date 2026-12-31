"""Compare frozen bundle members to historical unbundled queue records."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import csv,re,runpy,subprocess,sys

assert __debug__
builds,archive=map(Path,sys.argv[1:3])
assert sha256(archive.read_bytes()).hexdigest()=='a5b1bbf584f6d150f87d741a179bb90d377ead4d8f0e2c18add7e7c379c96802'
with archive.open() as f:
    ledger={r['module']:r for r in csv.DictReader(f,delimiter='\t')}
plan=runpy.run_path(str(Path(__file__).with_name('WholePilotReport2752.py')))
def git(spec):
    return subprocess.check_output(['git','show',spec])
script=git('4fd523b6f86c7a495f31254fd762e377de77f5c6:docs/reduction/scripts/WholePilot2752.py').decode()
groups={tag:body.split() for tag,body in re.findall(r"'(B\d+)': '''(.*?)'''\.split",script,re.S)}
assert list(map(len,[groups[t] for t in ('B003','B032','B009')]))==[17,40,72]
base='aa18b507155880fe6bc4701ca1c85506f69064f2'
raw={m:git(base+':src/'+m+'.lean') for members in groups.values() for m in members}
hashes={m:sha256(b).hexdigest() for m,b in raw.items()}
index={m.encode():m for m in raw}
counts={m:Counter() for m in raw}
jobs=0
for f in sorted(builds.glob('*/MANIFEST.tsv')):
    stamp=f.parent.name.removeprefix('P-')[:15]
    if not re.fullmatch(r'\d{8}T\d{6}',stamp) or stamp>='20261231T055700':continue
    jobs+=1
    for line in f.read_bytes().splitlines():
        m=index.get(line.split(b'\t',1)[0])
        if not m:continue
        _,origin,digest,trace,state,vs=line.decode().split('\t')
        if digest!=hashes[m]:
            counts[m]['other']+=1
            continue
        counts[m][state]+=1
        p=f.parent/(m+'.log')
        if p.exists():
            counts[m]['log']+=1
            print('inspect',f.parent.name,m,state)
print('manifests',jobs)
for tag,ms in groups.items():
    print(tag,len(ms),sum(len(raw[m]) for m in ms),sum((counts[m] for m in ms),Counter()))
    for m in ms:
        r=ledger.get(m)
        status='different' if not r or r['targetSHA256']!=hashes[m] else r['evidence']
        if status!='none' or tag=='B003':
            print(m,status,len(raw[m]),raw[m].count(b'decide +kernel'),counts[m])
job=builds/'P-20261231T042812-primary-pilotB003'
with (job/'MANIFEST.tsv').open() as f:
    row,=[r for r in csv.DictReader(f,delimiter='\t') if r['module']=='WholePilotB003']
assert row['state']=='build' and row['sha256']==plan['PLAN'][0][2]
wall,u,s,rss=plan['measure'](job,plan['PLAN'][0])
print('B003',wall,u,s,rss,'gross',u+s,'clipped',plan['clipped'](u,s))
