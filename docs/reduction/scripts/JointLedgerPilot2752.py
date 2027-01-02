"""First 100 entries for width 16 q21, matrix reuse and exact replay."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path('docs/reduction/scripts').resolve()))
import Uniform2754WorkerThreeInteriorCheap as C

F = C.F
cases = [v for v in C.selected().values() if (v.u,v.q)==(16,21)]
print("band count",len(cases))
counts = Counter()
matrix_ids = set()
row_ids = set()
prefixes = set()
local = set()


old_m,old_t,old_a = F.matrix,F.terminal,F.advance


def observe(book,sites,hi,lo,slots,rel,last,force=-1,free=0):
    key = book,sites,hi,lo,slots,rel,last,force,free
    mat = old_m(*key)
    prefix = F.limits(book), book==0,sites,slots,rel,last,free
    prefixes.add(prefix)
    for name,group in (("band",local),):
        counts[name+" lookups"] += len(group)
        if key not in group:
            counts[name+" misses"] += 1
            group.add(key)
    counts['matrices'] += 1
    if key not in matrix_ids:
        matrix_ids.add(key)
        counts['distinct matrices'] += 1
        counts['source rows'] += len(mat)
        for row in mat:
            row_ids.add(row)
            counts['cells'] += len(row)
            for entry in row:
                counts['binary'] += sum((v.bit_length()+7)//8 for v in entry)
    return mat


def advance(op,V,f):
    counts['advances'] += 1
    counts['cell visits'] += sum(map(len,op))
    return old_a(op,V,f)


F.terminal = lambda g: C.terminal(g,False)
F.matrix = observe
F.advance = advance
digest = sha256()
reference = replay = 0
try:
    for i,x in enumerate(cases[:100]):
        local.clear()
        p = F.P.rates(x.u,x.q,x.e,x.j,x.triple,cover_price=F.price)
        y = F.value(x.u,x.q,x.j,x.triple,x.e,x.previous,p,blend=C.blend)
        assert 0 <= y <= x.x
        reference += x.x
        replay += y
        digest.update(f"{x.i} {x.e} {y}\n".encode())
        if i%20==19:
            print(i+1,dict(counts))
finally:
    F.matrix,F.terminal,F.advance = old_m,old_t,old_a
print("prefixes",len(prefixes),"miss comparisons",len(prefixes)*(len(prefixes)-1)//2)
print("rows",len(row_ids),"unique cells",sum(map(len,row_ids)))
for fn in (F.price,F.masks,F.core,F.tail,F.first_terms):
    print(fn.__name__,fn.cache_info())
print(reference,replay,digest.hexdigest())
