import re,sys
from fractions import Fraction as F
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from Uniform2754WorkerThreeEarly import weights,T
src=HERE.parents[2]/"src"
rows={(int(k),int(i)):tuple(F(int(x),2**192*(16<<int(k))**(int(i)+1)) for x in (a,b)) for k,i,a,b in re.findall(r'\| (\d+),(\d+) => \((\d+),(\d+)\)',(src/'Alias29CostLiteral.lean').read_text())}
tg={(int(k),int(i)):tuple(F(x.strip()) for x in items.split(',')) for k,i,items in re.findall(r'\| (\d+), (\d+) => \(([\d, /]+)\)',(src/'Uniform2752ColumnsTargets.lean').read_text())}
assert len(rows)==84 and len(tg)==33,(len(rows),len(tg))
W=weights([(k,i+1) for k,i in rows])
def term(key,chosen):
 k,i=key
 w=W[16<<k,i+1]*5713/(4002*T)
 if chosen:
  a,b,c=tg[key]
  return w*a,w*c,w*b*4/7
 m,f=rows[key]
 return w*m,w*f,w*min(m/2,f)
def price(chosen):
 return tuple(sum(u) + v for u,v in zip(zip(*(term(x,x in chosen) for x in rows)),(0,F(30980811,151000000),0)))
cap=29625,9625,F(704628,100)
base=price(tg)
print('default',list(map(float,base)), 'all literal',list(map(float,price([]))))
print('spare',[float(c-p) for c,p in zip(cap,base)])
assert base[0] <= 28080 and base[1] <= 9625 and base[2] <= cap[2]
assert all(price(set(tg)-{x})[2]>cap[2] for x in tg)
rho=F(5713,4002)
H=F(108586245,10**6)*4002/4379+F(520025277,2**20)
hh=rho*(H+92+F(2,10**10))
M=F(5713,4379)*F(2786815191,10**6)+rho*F(48299*100+9322,1000)
assert hh<=981 and M<=10544
assert 28080+10544<=40000 and 9625+10544==20169 and 20169+981==21150
print("heavy and repair bounds",float(hh),float(M))

# Frontier for the existing 9625 fee cap.
b=F(108586245,10**6)*4002/4379
fixed=b+92+F(2,10**10)
P=F(5713,4379)*F(2786815191,10**6)
dmax=int((F(1150)/rho-fixed)*T)
joint=int(((11525-P)/rho-fixed-F(9322,1000))*T)
assert (dmax,joint)==(644188467,5584610697)
for u in range(16,22):
    d=5284316+114961936+F(u,16)*398252556
    late=F(int(10*((joint-d)/T-1250-F(4271,2))),10)
    assert d<=dmax and d+T*(1250+F(4271,2)+late)<=joint
    print(F(u,16),d,late)
