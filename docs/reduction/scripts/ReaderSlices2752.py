"""Count cuts with hard boundaries at each cell-stage or batch-stage."""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import ReaderOffer2752 as PO

CAP = dict(guard=32,offer=32,projection=256,contract=64,schedule=32)


def main():
    counts = Counter()
    batches = [('single',[(q,16) for q in (9,10,11,26,27)])]
    for first in (12,19):
        for u,mode in ((16,'store'),(32,'reuse')):
            batches.append((mode,[(q,u) for q in range(first,first+7)]))
    saved = set()
    for idx,(mode,keys) in enumerate(batches):
        here = defaultdict(set)
        for q,u in keys:
            rad,quota,_ = PO.C.cell_inputs(q,u,PO.C.page(f'Cell{q}_{u}Defs'))
            cost = Counter()
            read = PO.make(q,u,quota,cost)
            for j in range(11 if u==16 else 5):
                group = set()
                for k in range(9):
                    for d in range(10-k):
                        for h in range(10-k-d):
                            for w in range(10-k-d-h):
                                if j==0 and (not k or d+h+w) or j==1 and h+w or j==2 and w:
                                    continue
                                if j>=4 and w not in (0,9-k-d-h):
                                    continue
                                before = cost['keys']
                                pay,terms = read(rad,j,k,d,h,w)
                                counts['schedule',q,u,PO.family(j)] += cost['keys']-before
                                counts['offer',q,u,j] += 1
                                group.update((k,d,*term[:-1]) for term in terms)
                counts['projection',q,u,j] += sum(d+1 for k,d,*_ in group)
                core = {(k,d,m,role,older) for k,d,m,role,older,shift in group}
                if mode=='reuse' and j==4:
                    assert core <= saved
                    continue
                here[j].update(core)
            if u==16:
                counts['guard',q,u,11] = sum((10-k-d-h) for k in range(9)
                    for d in range(10-k) for h in range(10-k-d))
        if mode=='store':
            saved = here[4]
        for j,core in here.items():
            counts['contract',idx,0,j] = sum(d+1 for k,d,*_ in core)
    digest = sha256()
    total = 0
    for tag,limit in CAP.items():
        values = [n for (name,*_),n in counts.items() if tag==name]
        clips = sum((n+limit-1)//limit for n in values)
        print(tag,sum(values),len(values),clips)
        total += clips
    for key in sorted(counts):
        digest.update((repr((*key,counts[key]))+'\n').encode())
    print(total,digest.hexdigest())
    return counts


if __name__=='__main__':
    main()
