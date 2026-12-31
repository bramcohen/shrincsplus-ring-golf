"""Exact conditional account balances, independent of source forecasts."""
from fractions import Fraction as Q

D = 2**20
s = Q(5713,4002)
assert s==Q(197,138)
cap = Q(71358,100)
fixed = Q(109*4002,4379)
limit = (cap-fixed)*D
print('high limit',limit,int(limit))
def show(x):
    return f'{int(x*10**9)//10**9}.{int(x*10**9)%10**9:09d}'

base = 5284316+388974387+9278169+236771465
for tag,t in [('624',base),('287 + omit 20',base+50810+3),
              ('221 package',5801368+388974387+9278169+3+1547711+236771465+1320238)]:
    room = (limit-t)/D
    assert room>0
    print(tag,t,int(limit)-t,show(room),show(room*s))
print('first ceiling',int(limit)-base+388974387)
for tag,J,L in [('direct',Q(4271,2),1144),('bands',Q(2530580843,D),1144),
                ('speed',Q(4271,2)+47,Q(1144)+Q(2715,100))]:
    room = Q(9423,2)-1136-J-L
    assert room>0
    print(tag,show(room),show(room*s),*[show(x+room) for x in (Q(1136123,1000),J,L)])
for name,t in [('omit20',3),('omit13',36688),('split',1547711),('27 cases',1008500)]:
    print(name,t,Q(t,D),float(Q(t,D)))
for name,low,t in [('fresh',296,base),('bands',Q(19031701,D),base),
                   ('speed',Q(22185,100),643693341)]:
    print(name,'scaled total',show(s*(low+(limit-t)/D)))
assert int(limit)-base==3479689
assert int(limit)-643693341==94685
