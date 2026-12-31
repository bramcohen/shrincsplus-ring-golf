"""Cross-validate clipped body CPU and select a first batch of measurement targets."""
from pathlib import Path
from hashlib import sha1, sha256
from collections import defaultdict
from statistics import mean
from random import Random
from math import sqrt
import re, sys

table, root, tree = map(Path, sys.argv[1:4])
data = table.read_bytes()
assert sha256(data).hexdigest() == 'b8a37f157f9df907c5660211821758c893f2d479fc01839a8998115afd3594da'
X, Y, group, blob = {}, {}, {}, {}
old, new, unseen = [], [], []
U = {}
for row in data.decode().splitlines():
    m,h,g,u,s,v,t,b,d = row.split()
    g,u,s,v,t,b,d = map(int,(g,u,s,v,t,b,d))
    group[m], blob[m] = g,h
    (old if u>=0 else new if v>=0 else unseen).append(m)
    if u<0:
        u,s = v,t
    if u>=0:
        U[m] = max(0,u-300)/100
        Y[m] = (max(0,u-300)+max(0,s-640))/100
    if h!='-':
        text = (root/h).read_bytes()
        assert sha1(f'blob {len(text)}\0'.encode()+text).hexdigest()==h
        literals = re.findall(rb'[0-9]+',text)
        fs = [len(re.findall(rb'\b(?:def|theorem|lemma|abbrev|instance|structure|inductive)\b',text)),
              len(literals),sum(map(len,literals)),max(map(len,literals),default=0),
              max(map(len,text.splitlines()),default=0)]
        fs += [text.count(k) for k in b'import decide rfl simp omega exact apply calc rw norm_num by theorem def ['.split()]
    else:
        fs = [-1]*19
    X[m] = [b,d]+[int(g==j) for j in range(4)]+fs
assert (len(X),len(old),len(new),len(unseen))==(10380,1442,710,8228)
def family(m):
    return re.sub('[0-9]+','#',m)

def predict(train,test,seed,trees=48):
    rng = Random(seed)
    values = {m:[] for m in test}
    users = defaultdict(float)
    def visit(a,z,depth):
        if not z:
            return
        best = 0
        if len(a)>=10 and depth<13:
            total = sum(Y[m] for m in a)
            for j in rng.sample(range(len(X[a[0]])),10):
                cut = X[rng.choice(a)][j]
                left = [m for m in a if X[m][j]<=cut]
                k = len(left)
                if 3<=k<=len(a)-3:
                    gain = (sum(Y[m] for m in left)-total*k/len(a))**2/(k*(len(a)-k))
                    if gain>best:
                        best,index,threshold = gain,j,cut
        if best:
            for direction in (True,False):
                def part(seq):
                    return [m for m in seq if (X[m][index]<=threshold)==direction]
                visit(part(a),part(z),depth+1)
        else:
            v = sum(Y[m] for m in a)/len(a)
            u = sum(U[m] for m in a)/len(a)
            for m in z:
                values[m].append(v)
                users[m] += u/trees
    for _ in range(trees):
        visit(rng.sample(train,len(train)*4//5),test,0)
    if seed in (109,110):
        for g in range(4):
            cells = [m for m in test if group[m]==g]
            u = sum(users[m] for m in cells)
            v = sum(mean(values[m]) for m in cells)
            print('split',seed,g,len(cells),round(u,2),round(v-u,2),round(v,2))
            for pool in (old,new):
                obs = [m for m in pool if group[m]==g]
                a = sum(U[m] for m in obs)
                b = sum(Y[m] for m in obs)
                print('actual',len(obs),round(a,2),round(b-a,2))
    return values

def check(train,test,seed):
    pred = predict(train,test,seed)
    base = mean(Y[m] for m in train)
    return [(Y[m],mean(pred[m]),base) for m in test]

def report(label,rows):
    print(label,len(rows),'actual',round(sum(r[0] for r in rows),2))
    for j in [1,2]:
        e = [r[j]-r[0] for r in rows]
        print('fit' if j==1 else 'constant','bias sum, MAE, RMSE',
              *(round(x,4) for x in (sum(e),mean(map(abs,e)),sqrt(mean(x*x for x in e)))))

for kind,key in [('module',str),('family',family)]:
    fold = {m:int(sha256(key(m).encode()).hexdigest(),16)%5 for m in old}
    rows = []
    for i in range(5):
        rows.extend(check([m for m in old if fold[m]!=i],[m for m in old if fold[m]==i],100+i))
    report(kind,rows)
report('later',check(old,new,109))
P = predict(old+new,unseen,110,96)
print('known',sum(Y.values()),'predicted',sum(mean(v) for v in P.values()))
from statistics import pstdev
assert sha256(tree.read_bytes()).hexdigest() == '4b66ea62a2565e38e41b7a5b0f2e6ffdad9c2cafeb0c9af0860397756359fb32'
main = {p[4:-5].replace('/','.'):h for _,_,h,p in map(str.split,tree.read_text().splitlines())
        if p.endswith('.lean')}
for h in (True,False):
    cells = [m for m in P if (blob[m]=='-')==h]
    print('missing',h,len(cells),sum(mean(P[m]) for m in cells))
sd = {m:pstdev(P[m]) for m in P}
eligible = [m for m in P if main.get(m)==blob[m]]
print('eligible',len(eligible))
weight = defaultdict(float)
variance = defaultdict(lambda:1.)
for m in P:
    weight[family(m)] += sd[m]
noise = 3.7121**2
def score(m):
    f = family(m)
    return (noise+sd[m]*variance[f]*weight[f])**2/(noise+sd[m]**2*variance[f])
for i in range(40):
    m = max(eligible,key=lambda m:(score(m),m))
    f = family(m)
    print(i+1,m,blob[m][:10],round(mean(P[m]),3),round(sd[m],3),round(score(m),2))
    variance[f] = 1/(1/variance[f]+sd[m]**2/noise)
    weight[f] -= sd[m]
    eligible.remove(m)

if len(sys.argv) == 5:
    from statistics import median
    data = Path(sys.argv[4]).read_bytes()
    assert sha256(data).hexdigest() == '044bd7a8b83daf6c9d37e829c8f08bd9ab55c24cfec6436e66ec720be94fc857'
    samples = defaultdict(list)
    traces = set()
    for line in data.decode().splitlines():
        name,source,trace,wall,user,system,peak,log = line.split()
        assert source == blob[name] and name in P
        traces.add((name,trace))
        samples[name].append(max(0.,float(user)-3)+max(0.,float(system)-6.4))
    print('archive',len(samples),len(traces),sum(map(len,samples.values())))
    for g in [0,1,2,3,None]:
        names = [n for n in samples if g is None or group[n]==g]
        print(g,len(names),round(sum(mean(P[n]) for n in names),3),
              *(round(sum(fn(samples[n]) for n in names),3) for fn in [min,median,max]))
    print('updated',sum(median(samples[n]) if n in samples else mean(P[n]) for n in P))
