"""Analytic extra reserves for the projected complement. Integer and rational operations."""
from collections import Counter
from functools import cache
from pathlib import Path
import sys,csv
from fractions import Fraction as F
from math import comb,ceil
src=Path('Uniform2754ChainRepairPhysicalPositive.py').read_text().split('out=[]')[0]
# The same late test works up to load 73 with the larger power for q=54..73 only.
ns={}
exec(src.replace('**53','**73').replace('raw*factor < Q(101,100000)','raw*factor < 1').replace("int(row['q'])<=53","int(row['q'])<=73").replace('assert set(fees)=={(u,q)for u in (16,32,64)for q in range(29,54)}','assert len(fees)==129'),ns)
fees,clip=ns['fees'],ns['clip']

# Per j, bound number of positive transition increments tested against epsilon.
# r newly active, a early. An incoming flag requires a pair of early roles.
# A current tag 1 implies at least one new mandatory pair, losing one survivor.
@cache
def increments(k,x):
    return sum(2*((r+1)*(k+r+1)+ # no old flag and no pair
              sum((k+r)*int(a>=2 or r-a>=2) for a in range(r+1))+
              max(0,r-1)*(k+r)) # old flag
              for r in range(29-k-x))
states=Counter()
tests=Counter()
for k in range(29):
    for x in range(29-k):
        for y in range(29-k-x):
            for z in range(29-k-x-y):
                tags=2**sum(v>0 for v in [x,y,z])
                for j in range(7):
                    if j<3 and z or j<2 and y or j<1 and x:continue
                    states[j]+=2*tags
                    if j<6:tests[j]+=tags*increments(k,x)
places=sum(states.values())+sum(tests.values())
print('degree tail places',sum(states.values()),'ordinary places',sum(tests.values()))
def omit(u,q):return places*F(2)**(-140+max(0,(q-30)//3)-2*(u.bit_length()-5))
rows=[]
for (u,q),weight in sorted(fees.items()):
    a=0 if q<=53 else ceil(clip(u,q)*weight*2**20)
    b=ceil(omit(u,q)*weight*2**20)
    rows.append((u,q,a,b))
for index,label in [(2,'extra physical overflow through 73'),(3,'projection omissions')]:
    x=sum(r[index]for r in rows)
    print(label,x,x/2**20)
exc=sum(a+b for _,_,a,b in rows)
print('extra',exc,exc/2**20)
old=list(csv.DictReader(open('Uniform2754ChainRepairPhysicalPositive.csv')))
exc+=sum(int(r['overflowTicks'])+int(r['omittedTicks']) for r in old)
print('both schedules, shared overflow',exc,exc/2**20)
bulk=list(csv.DictReader(open('Uniform2754ChainRepairPhysicalBulk.csv')))
for case in ('exactMax','twoBins','threeBins','firstFree'):
    ticks=sum(int(r[case+'Ticks'])for r in bulk)+exc
    print(case,ticks,ticks/2**20,'additional debit over reference',(ticks-853474933)/2**20)
if len(sys.argv)>1:
    with Path(sys.argv[1]).open('x')as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(('width','q','extraOverflowTicks','projectionOmittedTicks'))
        w.writerows(rows)
