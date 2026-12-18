"""Apply computed search costs to the existing 26-level model."""
from pathlib import Path
import ast,math,re
here=Path(__file__).resolve().parent
r=here.parent/'root64/reserve.py'
env={'__file__':str(r)}
exec(r.read_text().split('lo, hi = 0, 100000')[0],env)
def recalc(X,hard):
    rows=[w[0]for w in ast.literal_eval(re.search('^def ws .* := (.*)',(here/'UniformSum.lean').read_text(),re.M)[1])]
    for j in (1,2,3,15):rows[j]-=5352
    for j,v,w in zip([4,5,6,0,1,2,3],X,env['vector']('X'),strict=True):rows[j]+=v-w
    for j,v,w in zip([9,10,11,8],hard,env['vector']('HB'),strict=True):rows[j]+=v-w
    rows[15]+=hard[3]-95356
    env['rows']=rows
    price=env['price']
    lo,hi=-20000,20000
    while hi-lo>1:
        mid=(lo+hi)//2
        if price(mid)[0]<65536:lo=mid
        else:hi=mid
    ans=price(lo)[0]
    nxt=price(lo+1,True)[0]
    print('X',X,'hard',hard,'base upper',float(price(0)[0]),'reserve',lo,'upper',float(ans),'next lower',float(nxt),flush=True)
    for lower,v in [(False,lo),(True,lo+1)]:
        for n,w,u,d,m in price(v,lower)[1]:
            assert ((w*d+u)*3744996<=16*n*d and m**d<=2**u*10**(12*d)) if lower else ((w*d+u)*3744996>=16*n*d and m**d>=2**u*10**(12*d))
    return lo
if __name__=='__main__':
    recalc(env['vector']('X'),env['vector']('HB'))
    recalc([33024,36375,35769,12478,18038,18890,21637],[124152,155688,146200,97508])
    recalc([32450,36375,35199,12478,18038,18890,21637],[124152,155688,146200,97508])
