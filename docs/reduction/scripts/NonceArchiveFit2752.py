"""Score the frozen Untimed prediction before fitting to the 305 additional observations."""
from pathlib import Path
from hashlib import sha256
from statistics import mean
import runpy,sys
fit=Path("docs/reduction/scripts/Untimed2752.py")
assert sha256(fit.read_bytes()).hexdigest()=="c087fb7f652eb878a639c44a42a353d34bc2d0a1b9baba1b1df2a7f1d9e32a32"
data=Path(sys.argv.pop()).read_bytes()
assert sha256(data).hexdigest()=="2ecee228a3b29cd3ce8dced271ab9f582fe7760c10d7438b597f670eb399da4d"
state=runpy.run_path(str(fit))
P,U,Y,old,new,unseen,group,predict=[state[k] for k in "P U Y old new unseen group predict".split()]
test=[]
for m,c,u,s,r in map(str.split,data.decode().splitlines()):
    assert m in P and m not in Y and int(u)+int(s)==int(c)
    test.append(m)
    U[m]=max(0,int(u)-300)/100
    Y[m]=U[m]+max(0,int(s)-640)/100
left=[m for m in unseen if m not in Y]
assert len(left)==7923
def report(g,ms):
    a=sum(Y[m] for m in ms)
    p=sum(mean(P[m]) for m in ms)
    e=[mean(P[m])-Y[m] for m in ms]
    print("test",g,len(ms),*[round(v,4) for v in (a,p,p-a,mean(map(abs,e)),mean(x*x for x in e)**0.5,sum(U[m] for m in ms))])
for g in range(4):report(g,[m for m in test if group[m]==g])
report("all",test)
print("replace",sum(Y.values()),sum(mean(P[m]) for m in left),sum(Y.values())+sum(mean(P[m]) for m in left))
for seed in range(110,113):
    F=predict(old+new+test,left,seed,96)
    print("refit",seed,sum(mean(v) for v in F.values()),sum(Y.values())+sum(mean(v) for v in F.values()))
