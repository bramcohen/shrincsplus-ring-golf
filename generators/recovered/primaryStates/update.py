s=open('uniform2753_splitstop.py').read()
a=s.index(' # per-bucket')
b=s.index('def mixed')
s=s[:a]+''' N=80
 pm=[1.]+[0.]*N
 out=[[0.]*(C+1) for _ in pm]
 for n in range(1,C+1):
  for j in range(N,0,-1):pm[j]+=(pm[j-1]-pm[j])/m
  pm[0]*=1-1/m
  q=0.;v=0.
  for j in range(N-1,-1,-1):
   q+=pm[j+1];v+=q
   out[j][n]=out[j][n-1]+2*v
 return out
''' +s[b:]
a=s.index('   for ratio')
b=s.index('  v.append',a)
s=s[:a]+'''   def gap(n):
    y=n*(n+1)
    jj=bisect.bisect_left(h,(y,))
    e,f=h[jj-1];l,o=h[jj]
    return ((y-a)-(f-b+(o-f)*(y-e)/(l-e))/slope)/m
   stops=[C]*32
   n=math.ceil(math.sqrt(c))
   for k in range(1,32):
    lo=n;hi=C
    while lo<hi:
     mid=(lo+hi)//2
     if gap(mid)>=k:hi=mid
     else:lo=mid+1
    n=lo;stops[k-1]=n
    if n==C or k>=16:break
   for base in range(1,45):
    if b+slope*(x-a+m*(base-1))>=best:break
    extra=base-1
    prev=0
    for k,n in enumerate(stops):
     extra+=pr[base+k][n]-pr[base+k][prev]
     if n==C:break
     prev=n
    best=min(best,math.ceil(b+slope*(x-a+m*extra)))
''' +s[b:]
open('uniform2753_multistop.py','w').write(s)
