"""Extend the frozen signer-name screen to cross-file references."""
from hashlib import sha256
import sys
s=sys.stdin.read()
assert sha256(s.encode()).hexdigest()=='e01be47d41d70deb2f0e8743b7b442f23c2fcf509fbe8947d0d234f75d86dfa4'
s=s[:s.index('manifest =')]+'''from hashlib import sha1
files={}
for l in Path(sys.argv[1]).read_text().splitlines():
    if l.startswith(('four\\t','owner\\t')):
        _,m,h,n=l.split()
        raw=(Path(sys.argv[3])/h).read_bytes()
        assert len(raw)==int(n) and sha1(b'blob '+n.encode()+bytes([0])+raw).hexdigest()==h
        files[m]=raw
assert sha256(Path(sys.argv[2]).read_bytes()).hexdigest()=='bf92a6154f692ac2b734ef1837b478ba2ad20928ccd06ea884ac9198e0c07c13'
''' + s[s.index('assert len(files)'):]
s=s.replace('for m, src in files.items():','bodies={}\nfor m, src in files.items():')
s=s.replace('    printed = set()', '''    printed = set()
    if m not in skip:
        bodies[m]=body''')
s=s.replace('for name in sorted(names):','mapping={}\nfor name in sorted(names):')
s=s.replace('    alias = next(labels)','    alias = next(labels)\n    mapping[name]=m,alias')
print(s)
print('''assert trace.hexdigest()=='2e91187093a09bfa3e1a00b356bd04aabc2103272c1a4f9105c0b0cb08c5c3a6'
labels=(p+a+b for p in "yY" for a,b in product(alphabet,repeat=2) if p+a+b not in used)
new={}
for name in sorted(mapping):
    if name[0].islower() and len(name)>=8 and name not in ('submission','certificate','candidate','images2752'):
        new[name]=next(labels)
print(len(new))
edges=Counter()
for mod,b in bodies.items():
    for name,n in b.items():
        if name in new and mapping[name][0]!=mod:
            edges[name,mod]+=n
delta=Counter()
digest=sha256()
for name,label in new.items():
    owner,local,printed=sites[name]
    count=min(12,local[name])+int(name in printed)
    delta[owner]+=count
    digest.update(f"{owner} {name} {label} {count}\\n".encode())
cross=Counter()
for (name,m),n in sorted(edges.items()):
    owner=mapping[name][0]
    c=min(3,n)
    cross[name]+=c
    digest.update(f"{owner} {name} {m} {c}\\n".encode())
for name,n in cross.items():
    delta[mapping[name][0]]+=min(10,n)*(len(name)-3)
print(len(edges),sum(delta.values()),digest.hexdigest())
for k in [0,250,500]:
    gone=set(sorted(by,key=lambda m:(-by[m],m))[:k])
    both=Counter()
    for (name,m),n in edges.items():
        if m not in gone and mapping[name][0] not in gone:
            both[name]+=min(3,n)
    external=sum(min(n,10)*(len(t)-3) for t,n in both.items())
    extra=sum(min(12,sites[t][1][t])+int(t in sites[t][2]) for t in new if mapping[t][0] not in gone)
    print(k,sum(v for m,v in by.items() if m not in gone),external,extra)
loss=by.copy()
for name in new:
    m,local,printed=sites[name]
    loss[m]+=min(12,local[name])+int(name in printed)
seen=Counter()
for (name,m),n in sorted(edges.items()):
    c=min(n,3,10-seen[name])
    seen[name]+=c
    charge=c*(len(name)-3)
    loss[m]+=charge
    loss[mapping[name][0]]+=charge
gross=sum(by.values())+sum(delta.values())
worst=sum(sorted(loss.values(),reverse=True)[:250])
print(gross,worst,gross-worst)
''')
