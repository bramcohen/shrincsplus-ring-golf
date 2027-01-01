"""Check group and quota premises for the uniform Product metadata lemmas."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeColumns as C


def main():
    assert __debug__
    data = C.edge_bank(C.page("EBankDefs"))
    stats = Counter()
    digest = sha256()
    for sh in (0,1,2,4,5):
        for role in range(3):
            for k in range(9):
                for m in range(5):
                    edges = data.get((sh,role,k,m),())
                    assert sum(e[2] for e in edges)<2**59
                    for a,b,v,f,shifts in edges:
                        assert a+b<=k+m and all(i<=13 for i,p in shifts)
                        assert v == f+sum(p for i,p in shifts)
                        stats['shifts'] += len(shifts)
                    stats['groups'] += 1
                    stats['edges'] += len(edges)
                    digest.update((repr((sh,role,k,m,edges))+'\n').encode())
    assert stats['edges']==sum(map(len,data.values()))
    for q,u in sorted(C.PRODUCT):
        if q<9 or (u==32 and not 12<=q<=25):
            continue
        page = C.page(f'Cell{q}_{u}Defs')
        mask = int(re.search(r'shiftMask3Val : ℕ := (\d+)',page)[1])
        _,quota,_ = C.cell_inputs(q,u,page)
        for i,row in sorted(quota.items()):
            for h,num,den in row:
                assert h<4 and mask>>h&1
            stats['quota'] += len(row)
            digest.update((repr((q,u,mask,i,row))+'\n').encode())
        stats['cells'] += 1
    assert stats['cells']==33
    for j,sh in ((0,0),(1,1),(1,2),(2,4),(3,4),(8,5),(10,5)):
        for k in range(9):
            for x in range(10-k):
                for y in range(10-k-x):
                    for m in range(min(4,8-k,9-k-x-y)+1):
                        rest = 9-k-x-y-m
                        for w in range(rest+1):
                            for role in range(3 if m else 1):
                                if j==0 and (not k or x+y+m+role+w):
                                    continue
                                if j==1 and w+role or j==2 and role==1 or 3<=j<=9 and w not in (0,rest):
                                    continue
                                edges = data.get((sh,role,k,m),())
                                stats['oldGroups'] += 1
                                stats['oldEdges'] += len(edges)
                                stats['oldShifts'] += sum(len(e[-1]) for e in edges)
    print(dict(stats),digest.hexdigest())


if __name__=='__main__':
    main()
