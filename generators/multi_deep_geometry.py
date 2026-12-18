from collections import defaultdict
def positions(x,r):
 # target r rooted at y, sibling at z
 y=x>>(4-r);z=y^1
 for j in range(J[r-1]+1):
  n=1<<j
  for k in ([0] if not j else range(n//2+1)):
   h=(k if z<y else n-k)+n*z
   yield r+j,(1024+h)%2049,j
def reachable(a,b,h):
 return (b-(a<<h))%2049 < (1<<h)
J=(8,7,6,5)
def verify():
 old={}
 for x in range(16):
  for i in range(1,5):
   y=x>>(4-i)
   # actual direct departures, including sends to sibling
   d=[(i,(y+(1-2*(y%2))*g)%2049,0)for g in (1,2)]
   for u,z,j in (*positions(x,i),*d):
    for v in range(0,4):
     if v>=u:
      y=x>>(4-v)
      for b in [y,(y+1024)%2049,(y+1025)%2049]:
       assert not reachable(z,b,v-u),(x,i,u,z,v,b)
     elif j or (u,z,j)not in d:
      # Descendants of any direct contact before marker.
      y=x>>(4-v)
      for b in (y,(y+1024)%2049,(y+1025)%2049):
       assert not reachable(b,z,u-v),(x,i,u,z,v,b)
    if u<=4:assert not reachable(z,x,4-u)
    else:assert not reachable(x,z,u-4)
    for f in range(1,5):
     if f==i:continue
     for v,b,k in positions(x,f):
      if v>=u:
       assert not reachable(z,b,v-u),(x,i,u,z,f,v,b)
      else:assert not reachable(b,z,u-v),(x,i,u,z,f,v,b)
    # Every later terminal alternate is in [1024,1024+2^a].
    for a in range(10):
     v=a+4
     if v>=u:
      b=(z*(1<<(v-u))-x*(1<<a))%2049
      if any(((b+j)%2049-1024) in range((1<<a)+1)for j in range(1<<(v-u))):
       old[i,j]=min(old.get((i,j),20),v-u)
     else:
      for b in range(1024,1025+(1<<a)):
       assert not reachable((x*(1<<a)+b)%2049,z,u-v),(i,a,x,z,u,b)
    # Noncenter guard starts at 44.
    for v in (-513,-512,512,513,-1024,1024):
     if any(reachable(z,(x*256+y+v)%2049,12-u)for y in range(256)):
      old[i,j]=min(old.get((i,j),20),12-u)
 print(old)
if __name__=='__main__':verify()
