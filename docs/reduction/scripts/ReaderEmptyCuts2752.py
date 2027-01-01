"""Count nonempty address cuts by the original PC stream boundaries."""
from pathlib import Path
import sys
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent))
import ReaderSlices2752 as S
edges=S.PO.C.edge_bank(S.PO.C.page('EBankDefs'))
assert len(edges)==234 and all(edges.values())
flat = {a for a,g in edges.items() if all(v==f for _,_,v,f,_ in g)}
assert flat == {a for a in edges if a[2]==0}
assert len(flat)==18 and all(not z for a in flat for _,_,_,_,z in edges[a])
assert all(not z for (_,_,k,m),g in edges.items() for x,y,_,_,z in g if x+y>=k+m)
make=S.PO.make
lost=Counter()
def filter_make(q,u,quota,stats):
    read=make(q,u,quota,stats)
    def live(rad,j,k,d,h,w):
        pay,terms=read(rad,j,k,d,h,w)
        shape=(0 if j==0 else 1 if u==16 else 2) if j<2 else 4 if j<=7 else 5
        keep=[]
        for term in terms:
            m,role,older,shift,wt=term
            assert shift<=3
            if (shape,role,k,m) in edges:
                keep.append(term)
            else:
                lost[shape,role,k,m]+=1
        return pay,keep
    return live
S.PO.make=filter_make
groups=S.main()
print('Quartets',sum((n+4*S.CAP[t]-1)//(4*S.CAP[t]) for (t,*_),n in groups.items()))
print('Missing groups',len(lost),lost.most_common(8))
