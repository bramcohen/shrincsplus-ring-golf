from pathlib import Path
from functools import cache
from deep_shapes import cap
@cache
def grant(t,q,i):
 if not i:return '0 1 0 0 0'
 h=(-t)%4
 J=8-i
 d=512>>J
 goal=512-cap(q,t+i+10,512)-q*d
 if goal<=0:return '0 1 0 0 0'
 f=[0.]*4
 for j in range(J+1):
  count=1 if j==0 else (1<<(j-1))+1
  def weight(v):return min(1.,max(0.,v-d)/goal)
  a=weight(512>>j)
  b=weight(1024>>j) if count>2 else a
  f[0]+=a*min(count,2)+b*max(0,count-2)
  for k in range(1,4):f[k]+=b*2.**(j-min(11,max(9,h-i+4*k)))
 return '1 '+' '.join(map(str,f))
def builder(src):
 src=src.replace('[11][11]','[12][12]').replace('min(10,b)','min(11,b)').replace('min(10-i,c)','min(11-i,c)')
 src=src.replace('int L=q+1-k-m;', 'int extra; double x0,x1,x2,x3;cin>>extra>>x0>>x1>>x2>>x3;int L=q+1-k-m-extra;')
 src=src.replace('b+=w[d+term.l][term.i][term.j]*fall[d+term.l][term.l]*term.w;', '''{
       int y=d+term.l;
       double v=x0*w[y][term.i][term.j]+x1*w[y][term.i+1][term.j]+x2*w[y][term.i][term.j+1];
       if(y+1<N)v+=x3*w[y+1][term.i][term.j]*(y+1);
       b+=v*fall[y][term.l]*term.w;
      }''')
 src=src.replace('pow(p,m+h)','pow(p,m+h+extra)')
 return src
p=Path('pair_second_join.py').read_text()
p=p.replace("def run(name,tiers,out):","def run(name,tiers,out):").replace("'pair_second_prefix'","'pair_second_partial'")
p=p.replace('assert not e and len(v[6:])','assert e<=(-t)%4 and len(v[6:])').replace('key=t,w,q,k,m','key=t,w,q,k,m,e')
p=p.replace('for (t,w,q,k,m),','for (t,w,q,k,m,e),').replace('g(w,t),*data','g(w,t),grant(t,q,e),*data[int(grant(t,q,e)[0]):]')
p=p.replace("  subprocess.run(['clang++'","  (tmp/'x.cpp').write_text(builder(Path('pair_second_join.cpp').read_text()))\n  subprocess.run(['clang++'").replace("'pair_second_join.cpp','-o'","str(tmp/'x.cpp'),'-o'")
p=p.replace('assert (t,w,q,k,m) in seen','assert all((t,w,q,k,m,e) in seen for e in range(1+((-t)%4 if t>=5 else 0)))')
p=p.replace('pair_second_merged.csv','pair_second_total.csv')
exec(p)
