"""Check the date-three arithmetic with real edges and synthetic padded panels."""
from pathlib import Path
from hashlib import sha256
from time import process_time
from collections import defaultdict, Counter
import re
import runpy
import sys

data = runpy.run_path(str(Path(__file__).with_name('ShrinkTrie2752.py')))
rank = data['rank']
states = list(rank)
groups = {}
src = Path(__file__).resolve().parents[3] / 'src' / 'Uniform2752FinalPProductEBankDefs.lean'
B = 1 << 144
U = lambda n: (B**n-1)//(B-1)
mask = B**48-1
flat48, flat70 = U(48), U(70)
for role,k,m,body in re.findall(r'\| 4, (\d+), (\d+), (\d+) => \[([^\]]*)\]',src.read_text()):
    edges = groups[int(role),int(k),int(m)] = []
    for pack in re.findall(r'0x[\da-f]+',body):
        z = int(pack,16)
        rest = z >> 29
        values = {}
        for j in range(21):
            if z >> (8+j) & 1:
                values[j-1] = rest % (1<<60)
                rest >>= 60
        assert not rest
        f = values.pop(-1,0)
        shifts = list(values.items())
        edges.append((z%16,z//16%16,f,shifts,sum(values.values()),
                      sum(w << (144*(19-r)) for r,w in shifts)))
assert groups
panels = []
for i in range(len(rank)):
    t = (1<<72) - 1 - i
    p = sum((t*(49-min(48,max(0,j-3)))//49) << (144*j) for j in range(72))
    panels.append((t,p))
wanted = defaultdict(list)
for i in sorted(data['addresses']):
    wanted[i//4].append(i%4)
work = []
hist = Counter()
for qr,ss in wanted.items():
    k,x,y,m,old = states[qr//3]
    rows = []
    for a,b,f,shifts,mass,word in groups.get((qr%3,k,m),[]):
        t,p = panels[rank[k+m-a-b,y+b,a,x,old]]
        rows.append((t,p,f,shifts,mass,word))
        hist[len(ss),len(shifts)] += 1
    work.append((ss,rows))
print('edge calls',sum(n*h for (n,l),h in hist.items()),'core edges',sum(hist.values()))
print('scalar shifts',sum(n*l*h for (n,l),h in hist.items()),
      'wide multiplies',sum(h for (_,l),h in hist.items() if l))

def direct(ss,rows):
    for s in ss:
        a = y = 0
        for t,p,f,shifts,_,_ in rows:
            a += f*t
            y += f*t*flat48
            for r,w in shifts:
                a += w*t
                y += w*((p >> (144*(r+s))) & mask)
        yield a,y

def wide(ss,rows):
    a = z = c = 0
    for t,p,f,_,m,w in rows:
        a += (f+m)*t
        c += f*t
        z += p*w
    assert a < B
    x = z+c*flat70
    for s in ss:
        yield a,(x >> (144*(19+s))) & mask

def scalar(ss,rows):
    a = z = c = 0
    for t,p,f,shifts,m,_ in rows:
        a += (f+m)*t
        c += f*t
        for r,w in shifts:
            z += w*(p >> (144*r))
    assert a < B
    x = z+c*flat70
    for s in ss:
        yield a,(x >> (144*s)) & mask

def run(fn):
    start = process_time()
    pairs = [p for ss,rows in work for p in fn(ss,rows)]
    print(fn.__name__,round(process_time()-start,4),'CPU seconds',file=sys.stderr)
    return pairs

out = run(direct)
assert run(wide) == out
assert run(scalar) == out
print('matches',len(out),'nonzero',sum(a>0 for a,_ in out),'max bits',max(a.bit_length() for a,_ in out))
print('pairs sha256',sha256(b''.join(a.to_bytes(18,'little')+y.to_bytes(864,'little')
                                     for a,y in out)).hexdigest())
