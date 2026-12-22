"""Build high-load tables. Widths share blocks 2 through 10."""
from rates import *
from tiles_lib import capital
def replay(u,q,prior=None):
 D=10 if q==44 else 8
 stages={}
 H=[terminal(k,0,(q-k if q-k!=1 else 0),2 if q-k>=2 else 0,int(k<q),True)for k in range(q+1)]
 W={(k,x,y,z):final(q,k,x,y,z)for k in range(min(q+1,6)) for x in range(9)for y in range(9)for z in range(9)}
 if prior is not None:
  W,H,_=prior
 for b in ([1] if prior is not None else range(10,1,-1)):
  tails=[]
  block=0 if b==0 else u.bit_length()-4 if b==1 else 4 if b<8 else 5
  def wide(t,tag):return H[t]
  U=[]
  if b:
   for k in range(q+1):
    n=q-k
    U.append(sumRates(((p*2048**(n-d),combine(mixed(block,k,d),wide)) for d,p in enumerate(binRates(n))),2048**n))
  V={}
  @cache
  def dens(kx,y,z):return mass_rates(*rates(u,b,q,kx,0,y,z,D),D)
  for k in range(min(q+1,6) if b else q+1):
   M=q-k
   limit=M if b else 0
   # Diagonal masses use one bound for each total activation count d.
   tail=[(0,0,0)]*D
   for d in range(D,limit+1):
    if d<13:
     cost=tuple(map(max,zip(*(combine(kernel(block,k,a,d-a),wide) for a in range(d+1)))))
    else:
     mass=capital(block,d)
     sx,sy,sz=map(sum,zip(*H[:k+d+1]))
     cost=tuple(up(m*v,8*16**d) for m,v in zip((mass[0],mass[0],mass[1]),(2*sx+sy+3*sz,3*(sy+sz),3*(sy+sz))))
    tail.append(cost)
   tails.append(tail)
   for x in range(9 if b else 1):
    n=M-N[x]
    if n<0:continue
    for y in range(9 if b>=2 else 1):
     if N[y]>n:continue
     C={}
     for d in range(min(D,n+1) if b else 1):
      rem=code(min(N[y],n-d),T[y])
      def cont(t,tag):
       if t>=6:return H[t]
       key=(t,code(k+d-t,tag),x,rem)
       return W[key]
      for j in range(d+1):
       C[d,j]=combine(kernel(block,k,j,d-j),cont)
     for z in range(9 if b>=3 else 1):
      if N[z]+N[y]>n:continue
      divisor,E,big=dens(k+N[x],y,z)
      v=sumRates([(p,C[d,j])for p,d,j in E]+[(p,tail[d])for p,d in big if p],divisor)
      assert v[0]<=v[1]
      V[k,x,y,z]=v
  assert all(a<=b for a,b,c in U)
  W,H=V,U
  stages[b]=W,H,tails
 return stages
def atom(values,bits):
    def chunk(offset):
        w=sum(x<<(i*bits) for i,x in enumerate(values[offset:offset+32]))
        if offset+32>=len(values):return hex(w)
        return f'({hex(w)} + ({chunk(offset+32)} <<< {bits*32}))'
    return chunk(0)

def emit(q,b,u,stage):
    W,H,tails=stage
    yc=1 if b==1 else 9
    zc=1 if b<=2 else 9
    n=f'Q{q}B{b}' + (f'U{u}' if b==1 else '')
    ns=f'Alias29.PairLite.Tape.P2Kernel.Tile.{n}'
    s=f"""import Uniform2754PairedHighTailCap
namespace {ns}
def read208 (z i : Nat) := (z >>> (208*i)) % 2^208
def read416 (z i : Nat) := (z >>> (416*i)) % 2^416
def localWords : Nat → Nat
"""
    for k in range(6):
        for y in range(yc):
            values=[v for x in range(9) for z in range(zc) for v in W[k,x,y,z]]
            s+=f'  | {k*yc+y} => {atom(values,208)}\n'
    s+='  | _ => 0\ndef tailWords : Nat → Nat\n'
    for k,t in enumerate(tails):
        s+=f'  | {k} => {atom([v for row in t for v in row],416)}\n'
    s+=f"""  | _ => 0
def wideWord : Nat := {atom([v for row in H for v in row],208)}

def output : Rates := fun w f k x y z =>
  if w then read208 wideWord (k*3+f)
  else read208 (localWords (k*{yc}+y)) ({zc*3}*x+3*z+f)
def tails : Arrivals := fun f k d => read416 (tailWords k) (3*d+f)
end {ns}
"""
    Path(f'Uniform2754PairedHigh{n}Data.lean').write_text(s)

for q in (30,34,44):
    stages=replay(16,q)
    for b,stage in stages.items():emit(q,b,16,stage)
    for u in ((16,32) if q==30 else (16,32,64)):
        emit(q,1,u,replay(u,q,stages[2])[1])
    print(q,flush=True)
