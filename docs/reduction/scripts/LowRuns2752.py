"""Reconstruct every low table row using only line run lengths and the bill."""
from hashlib import sha1, sha256
from pathlib import Path
import re
import sys

p = Path(sys.argv[1])
assert sha256((p/'new').read_bytes()).hexdigest() == '07c8d8e8a44404f058fe56d2a0c7ed18022254da9c70d50d541809f3f67f2d0c'
S = 2**64
files = tables = lines = rows = total = removed = added = 0
for record in (p/'new').read_text().splitlines():
    _,name,b,*rest = record.split()
    if not re.fullmatch(r'Uniform2752LowTables[0-2]P[0-9]+',name):
        continue
    data = (p/'src'/(name+'.lean')).read_bytes()
    assert sha1(b'blob %d\0'%len(data)+data).hexdigest()==b
    total += len(data)
    files += 1
    text = data.decode()
    def triples(key):
        expr, = re.findall('^noncomputable def '+key+r' : List \w+ := (.*)$',text,re.M)
        values = [tuple(map(int,t)) for t in re.findall(r'⟨(\d+), (\d+), (\d+)⟩',expr)]
        assert expr == '['+', '.join('⟨%d, %d, %d⟩'%t for t in values)+']'
        return values,len(expr.encode())
    pattern = (r'^noncomputable def c(\d+) : Cert := .linear (\d+) \d+ (\d+) \d+ 0 (\d+) '
               r'\[\] ls\1 \(List.replicate ls\1.length \4\) rows\1 ')
    nodes = re.findall(pattern,text,re.M)
    assert len(nodes)==text.count('Cert := .linear')==text.count('noncomputable def rows')
    for i,m,n,h in nodes:
        ls,_ = triples('ls'+i)
        rs,size = triples('rows'+i)
        counts = [0]*len(ls)
        for _,_,k in rs:
            counts[k] += 1
        assert all(counts)
        out = []
        for k,((a,b,c),count) in enumerate(zip(ls,counts)):
            assert c>0
            for _ in range(count):
                r = len(out)+1
                N = a*S+b*int(m)*(r*S+int(h))
                D = c*S
                q = (N+D-1)//D
                assert (q-1)*D < N <= q*D
                out.append((r,q,k))
        assert out==rs and len(out)==int(n)
        tables += 1
        lines += len(ls)
        rows += len(rs)
        removed += size
        added += len(str(counts))
print(files,tables,lines,rows,total,removed,added)
assert (files,tables,lines,rows)==(12,23,650,58287)
target = total-removed+added+60000
print(target,1968165-target)
