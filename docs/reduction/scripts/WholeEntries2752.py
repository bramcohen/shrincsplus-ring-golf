"""Price the flat ordinary-import package layout against contest a0ba3289."""
from pathlib import Path
import runpy,sys,hashlib
w=runpy.run_path(str(Path(__file__).with_name('WholeFrontier2752.py')))
z=w['z']
for args in [(2,72,10),(3,72,10),(2,72,6),(3,72,6)]:z['run'](*args)
print('totals',sum(z['ctx']['resident'][m] for m in z['g']))
for n in [499,283,529,371,242,240,207,190,189]:
    data=Path(sys.argv[-2]+f'.{n}.tsv').read_bytes()
    plan=[line.split('\t') for line in data.decode().splitlines()]
    assert len(plan)==n and sum(len(a.split()) for *_,a in plan)==11974
    placed=set()
    raw=wire=largest=peak=0
    for i,(key,flag,r,size,deps,body) in enumerate(plan):
        assert key==f'B{i:03d}' and set(deps.split())<=placed
        placed.add(key)
        header=f'import ShrincsGolfCandidate.B{i-1:03d}\n' if i else ''
        wrap=len('\nsection\n\nend\n')*len(body.split())
        overhead=len(header)+wrap
        raw+=int(size)
        wire+=overhead
        largest=max(largest,int(size)+overhead)
        peak=max(peak,int(r))
    # Reserve Solution at 64 KiB including its own imports and claim at policy maximum.
    total=raw+wire+65536+512
    print('layout',n,n+3,997-n,largest,2**23-largest,raw,wire,total,peak,hashlib.sha256(data).hexdigest()[:12])
