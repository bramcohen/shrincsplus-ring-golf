from uniform2753_check import *
import uniform2753_screen as sc
from math import erfc,sqrt
ts=[next(t for t in options(i) if t.v==v and not t.dc)for i,v in enumerate([435,396,434,396])]
mods=((108,512,256,128,64,32,16,16),(72,512,256,128,68,32,16,16,1),(90,512,256,128,60,32,16,8))
for i,m in enumerate(mods):print(build(i,m),storage(m,*build(i,m)))
for j in [0,16,32,64,128,512]:
 sc.layer.cache_clear()
 sc.level,=general(g,['level'],[('2**b','b'),('get(b,','get((b.bit_length()-1 if b&(b-1)==0 else -1),'),('if T>80','if b<=%d or T>80'%j),('if d>0:', '''if 1<c<=%d and T<=800:
                    h=int(W*math.erfc((d+c/2)/math.sqrt(2*p[i]*(c-1)))/2)
                    if h<q:acc+=g[i]*(q-h);q=h
                elif d>0:'''%j),('start=bisect.bisect_right(p,X) if b<=%d or T>80 else 0'%j,'start=0 if b<=%d and T<=800 else bisect.bisect_right(p,X) if T>80 else 0'%j)])
 print(j,calc(ts,mods,2),flush=True)
