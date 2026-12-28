"""Row floors after distinguishing late visits from idle B to A."""
from collections import Counter
from fractions import Fraction as Q
from math import floor
from pathlib import Path
import importlib.util
import tempfile

spec = importlib.util.spec_from_file_location("second",Path(__file__).with_name("three_grid_second.py"))
D = importlib.util.module_from_spec(spec)
spec.loader.exec_module(D)
R = D.R
P = R.P


def six(worker,N,base,j,s,role_prices=None):
    if role_prices is None:
        role_prices = R.roles
    if j%4!=3:
        return R.price(worker,N,j,base,s,role_prices)
    head = Counter()
    for (k,h,n),x in base.items():
        for g,v in role_prices(s,0).items():
            if k+h+g+n<=N:
                head[k,h+g,n,h] += x*v
    W = Counter()
    for (k,g,n,h),v in head.items():
        skip = D.colors(g,n,h)
        for z,x in R.colors(g,n).items():
            if x>skip[z]:
                W[k,*z] += v*(x-skip[z])
    return R.forward(worker,j+1,W)


def row(i,fw):
    q,N = i+4,min(10,i+5)
    total = Q(0)
    book = 0
    with P.M.processor(fw) as worker:
        R.init(worker,N)
        for j in range(3,28):
            for index in range(3):
                if P.shapes.active(j,index):
                    base = R.prefix(j,index,i)
                    assert P.shapes.fraction_s(q,j,(0,None))==1
                    total += sum(six(worker,N,base,j,s) for s in range(3)
                                 if P.shapes.eligible_s(q,j,s,index,(0,None)))
                    book += P.rows.read_interior(P.rows.WORD[i],j,index)
    ticks = floor(total*2**32)
    print(i,ticks,book,float(total),max(0,ticks-book),flush=True)
    return ticks,book


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exe,fw = str(Path(tmp)/"words"),str(Path(tmp)/"forward")
        P.M.compile_words(exe)
        R.compile_forward(fw)
        R.check(fw)
        with P.M.processor(exe) as R.H.worker:
            rows = [row(i,fw) for i in reversed(range(11))]
            print("totals",sum(x for x,y in rows),sum(y for x,y in rows),
                  sum(max(0,x-y) for x,y in rows))
