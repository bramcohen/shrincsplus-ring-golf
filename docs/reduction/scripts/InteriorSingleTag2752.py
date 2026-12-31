"""Count structural single-tag positions on the selected plan."""
from collections import Counter
import re
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import LowBillDimensions2752 as D

def main():
    assert __debug__
    src=D.git("show",D.MAIN+":src/Uniform2752InteriorBandPlan.lean")
    pairs=re.findall(r"\| ([012]), (\d+) => \((0x[0-9a-f]+), (0x[0-9a-f]+)\)",src)
    assert len(pairs)==75
    counts=Counter()
    mixes=0
    for k,q,first,second in pairs:
        k,q=int(k),int(q)
        for tr,raw in enumerate((first,second)):
            for j in range(5-k if tr else 1,28):
                key=int(raw,16)//6**j%6
                caps=[x for x in D.MENU[key] if x<q]+[q]
                assert caps==sorted(set(caps))
                ref=D.profile(j,tr)
                for i,e in enumerate(caps):
                    suffix=12*25
                    counts['suffix']+=suffix
                    counts['mixed' if i else 'new']+=ref['visited']-suffix
                    if not i:
                        mixes+=ref['mix']
                    counts['cases']+=1
    assert counts['cases']==9704
    assert sum(counts[t] for t in ['suffix','new','mixed'])==42648496
    print(sorted(counts.items()),mixes)
    gross=5*counts['suffix']+4*counts['new']+mixes
    print('products',gross,'net us',gross*10-10*(counts['new']+counts['suffix']))
    # Small cross-checks of both scalar identities and the missing-child assumption.
    for b,child in [(10,[0,4]),(9,[0,2,4,6])]:
        for f in ([0,2,4,6] if b==10 else range(8)):
            assert 2*f%8 in child and (2*f+1)%8 not in child
    for x in range(5):
        for y in range(5):
            for z in range(5):
                for l in range(5):
                    for r in range(5):
                        new=x*l+y*r+z*max(l,r)
                        assert new==((x+z)*l+y*r if l>=r else x*l+(y+z)*r)
                        if r==l:
                            assert new==(x+y+z)*l

if __name__=='__main__':
    main()
