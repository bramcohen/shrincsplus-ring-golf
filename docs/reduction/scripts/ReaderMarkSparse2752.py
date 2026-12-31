"""Check a sparse difference table and all 582 marked comparisons."""
import re, itertools, collections
import subprocess
from hashlib import sha256

assert __debug__


def read(module):
    return subprocess.check_output(["git","show",f"315d20a4c:src/Alias29{module}.lean"],text=True)


defs = read("MarkRows")
files = subprocess.check_output(["git","ls-tree","--name-only","315d20a4c:src"],text=True).splitlines()
digest = sha256()
alphabet=read('Alphabet')
marks={}
for name,body in re.findall(r'def (mark[ABC]_\d+) .*?:=\n(.*?)\n\n',defs,re.S):
    ts=[]
    for line in body.splitlines():
        if 'cnt ' not in line:continue
        m=re.search(r'(?:if n ≤ ([xyzw]) then )?cnt b ([nxyzw] [nxyzw] [nxyzw] [nxyzw]) \* \((\d+) \* v\^(\d+)\)',line)
        guard,args,mult,e=m.groups()
        ts.append(('xyzw'.index(guard) if guard else 4,tuple('xyzwn'.index(x) for x in args.split()),int(mult)<< (136*int(e))))
    marks[name]=ts
modules = {}
all_terms = {}
cases=collections.defaultdict(list)
for file in files:
    if not re.fullmatch(r'Alias29MEval\d+\.lean',file):continue
    src=read(file[7:-5])
    for b,s,d,k,a,c,z in re.findall(r'markValue (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) base = \((0x[0-9a-f]+):Int\)',src):
        modules[tuple(map(int,(b,s,d,k,a,c)))] = file
        cases[b,s,d].append((int(k),int(a),int(c),int(z,16)))
tot=collections.Counter()
computed = {}
for b,name,n,r in [('1','second',7,255),('2','middle',9,1445),('8','last',8,2025)]:
    word=int(re.search(r'def '+name+r' : Nat := (0x[0-9a-f]+)',alphabet)[1],16)
    count=collections.Counter()
    diff=collections.Counter()
    for j in range(r):
        x=tuple((word>>(16*j+4*k))%16 for k in range(4))
        assert max(x)<n
        count[x]+=1
        for key in itertools.product(*[(v,n) for v in x]):
            diff[key]+=(-1)**key.count(n)
    print(b,len(count),len(diff),sum(1 for i in diff.values() if i))
    for i in range(4):
        for key in itertools.product(range(n),repeat=4):
            if key[i]:
                t=list(key)
                t[i]-=1
                count[key]+=count[tuple(t)]
    grid = list(itertools.product(range(n+1),repeat=4))
    delta = {x:count[tuple(v-1 for v in x)] for x in grid}
    for i in range(4):
        delta = {x:delta[x]-delta.get(x[:i]+(x[i]+1,)+x[i+1:],0) for x in grid}
    assert {x:h for x,h in delta.items() if h} == dict(diff)
    for key,h in sorted(diff.items()):
        digest.update(f"{b} {key} {h}\n".encode())
    tot["support"] += len(diff)
    tot["grid"] += len(grid)
    def val(name,x):
        return sum(mult*count[tuple(x[i]-1 for i in args)] for guard,args,mult in marks[name] if x[guard]>=n)
    for (bb,s,d),rows in cases.items():
        if bb!=b:continue
        terms=collections.Counter()
        for key,h in diff.items():
            x=key+(n,)
            terms[val('markC_'+d,x),val('markA_'+s+d,x),val('markB_'+s+d,x)]+=h
        live=[(key,h) for key,h in terms.items() if h]
        all_terms[int(b),int(s),int(d)] = live
        tot["groups"] += 1
        for k,a,c,z in rows:
            value = sum(h*C**k*A**a*D**c for (C,A,D),h in live)
            assert value == z
            computed[int(b),int(s),int(d),k,a,c] = value
            tot["checked"] += 1
            if z:
                tot["nonzero"] += 1
                tot['dense']+=(n+1)**4
                tot['diff']+=len(diff)
                tot['live']+=len(live)
                tot['skip']+=sum(1 for (C,A,D),h in live if (C or not k) and (A or not a) and (D or not c))
assert tot["checked"] == 582 and tot["nonzero"] == 313
print(tot,digest.hexdigest())
