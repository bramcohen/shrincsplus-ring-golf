"""Compare repeated stage-five citations with distinct theorem names and file sizes."""
import io,re,subprocess,tarfile
from collections import Counter
def git(*args):
    return subprocess.check_output(['git',*args])
census=git('show','782f528e2:docs/reduction/StepCensus2752.md').decode()
rows=[[x.strip() for x in l.split('|')[1:-1]] for l in census.splitlines() if re.match(r'^\| 4\.\d',l)]
parents={r[2] for r in rows}
src={}
with tarfile.open(fileobj=io.BytesIO(git('archive','113930c70',
        'src/ReaderMeasure*.lean','src/ReaderInstalled*.lean'))) as files:
    for f in files:
        if f.isfile():
            b=files.extractfile(f).read()
            ts=re.findall(rb'(?m)^(?:private )?theorem (\S+)',b)
            ds=re.findall(rb'(?m)^def ',b)
            src[f.name[4:-5]]=(len(b),[t.decode() for t in ts],len(ds))
assert len(src)==139
for group in ['Measure','Installed']:
    prefix='Reader'+group
    data={m:v for m,v in src.items() if m.startswith(prefix)}
    selected=[r for r in rows if r[3]=='5' and r[7].startswith(prefix) and '113930c70' in r[7]]
    used=set()
    hits=set()
    with_hit=0
    evidence=Counter(r[7] for r in selected)
    for ev,n in sorted(evidence.items()):
        found=set()
        for m in data:
            if m not in ev:
                continue
            used.add(m)
            for th in data[m][1]:
                if re.search(r'(?<!\w)'+re.escape(th.split('.')[-1])+r'(?!\w)',ev):
                    found.add((m,th))
        if found:
            with_hit+=n
        print(n,ev.split(' (')[0],','.join(t for m,t in sorted(found)))
        hits.update(found)
    print(group,len(selected),len(evidence),sum(r[0] not in parents for r in selected),with_hit,len(hits))
    for subset in [used,data]:
        print(len(subset),sum(data[m][0] for m in subset),sum(len(data[m][1]) for m in subset),
              sum(data[m][2] for m in subset))
