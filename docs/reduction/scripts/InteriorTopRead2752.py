"""Count the top-block advance and mix alone on the dense selected plan."""
from collections import Counter
from pathlib import Path
import re
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import LowBillDimensions2752 as D

def main():
    assert __debug__
    src=D.git("show",D.MAIN+":src/Uniform2752InteriorBandPlan.lean")
    pairs=re.findall(r"\| ([012]), (\d+) => \((0x[0-9a-f]+), (0x[0-9a-f]+)\)",src)
    assert len(pairs)==75
    x=Counter()
    for k,q,first,second in pairs:
        k,q=int(k),int(q)
        for tr,raw in enumerate((first,second)):
            for j in range(5-k if tr else 1,28):
                key=int(raw,16)//6**j%6
                caps=[a for a in D.MENU[key] if a<q]+[q]
                for i,e in enumerate(caps):
                    x["cases"]+=1
                    last=2 if tr else 6
                    top=j<4
                    old=1+2*last if top else 1
                    live=1+sum(1+int((16<<k)<<t>1024) for t in range(j+1,j+last+1)) if top else 1
                    x["dense"]+=old
                    x["live"]+=live
                    x["old"]+=29*(8*old*(6 if i else 2)+13*top*(2 if i else 1))
                    x["projected"]+=(q+1)*(8*old*(4 if i else 2)+13*top)
                    x["actual"]+=(q+1)*live*(8*(4 if i else 2)+top)
                    hi=e+2*(k==0)
                    lo=caps[i-1]+2*(k==0) if i else 0
                    for c in range(q+1):
                        x["rows"]+=live
                        x["sparse"]+=live*top
                        for h in range(8):
                            tags={int(not lo or c-hh>lo) for hh in range(min(c,18)+1)
                                  if min(hh,7)==h and c-hh<=hi}
                            x["sparse"]+=2*len(tags)*live
                            x["tags"+str(len(tags))]+=live
    assert x['cases']==9704 and x['live']==13264
    print(sorted(x.items()))
    print('projected saved',x['old']-x['projected'])
    print('sparse saved',x['old']-x['sparse'],'net',x['old']-x['sparse']-2*x['rows'])

if __name__=='__main__':
    main()
