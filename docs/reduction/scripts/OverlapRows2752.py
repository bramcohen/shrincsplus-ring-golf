from pathlib import Path
import re,sys
s=(Path(sys.argv[1])/'Uniform2754OutsideStoredOverlapUnits.lean').read_text()
s=s.replace('=> reusedWord0','=> '+re.search(':= (0x\\w+)',s)[1])
def dec(m):
 n,z=int(m[1]),int(m[2],16)
 v=w=0
 for j in range(n):
  t=z%4
  z>>=2
  if t==3:v=z%(2**49);z>>=49
  elif t!=2:v=2**48 if t else 0
  w+=v<<(49*j)
 assert z==0
 return hex(w)
s=re.sub(r'\(eval% ShrinkFieldTags2752.read 49 (\d+) (0x\w+)\)',dec,s)
def fields(name):
 lines=s.split('def '+name+' :')[1].split('def ')[0]
 return [int(v,0) for v in re.findall(r'\| \d+ => (\w+)',lines)]
I,P,N,C,H=map(fields,['indexRow','reprRow','nReps','costRow','billRow'])
E=[((2*x-1)*2**(9-i),((2*x+1)*2**(9-i)+15)//16) for i in range(10) for x in range(2**i+1)]
R=[[e for e in E if e[0]<16*b+37 and b<e[1]] for b in range(62)]
def elig(p,l,z):return not p or l>=16*(p-1)+37 or z<p
def ix(b,p):return I[b]>>(3*p)&7
def rep(b,i):return P[b]>>(6*i)&63
S=2**48
def fee(b,p,m):
 return S if b+3*m>=62 else (C[b]>>(49*(21*ix(b,p)+m)))%(2*S)
def calc(b,p,m):
 if b+3*m>=62:return S
 return min(S,max([(26*sum(fee(z,b+1,m) for l,z in R[b] if elig(p,l,z))+2046)//2047]+[fee(b+3*t,p,m-t) for t in [1,2,4,6,12] if t<=m]))
diff=[(b,i,m,fee(b,rep(b,i),m),calc(b,rep(b,i),m)) for b in range(62) for i in range(N[b]) for m in range(21) if fee(b,rep(b,i),m)!=calc(b,rep(b,i),m)]
print('diff',len(diff),diff[:3])
print(len(I),len(P),len(N),len(C),len(H))
assert not diff
for b in range(62):
 keys=[tuple(e for e in R[b] if elig(p,*e)) for p in range(b+1)]
 idx=[p for p in range(b+1) if keys.index(keys[p])==p]
 assert N[b]==len(idx) and idx==[rep(b,i) for i in range(N[b])]
 assert all(ix(b,p)==idx.index(keys.index(keys[p])) for p in range(b+1))
print('reps',sum(N),max(N))
assert set(C[b]>>(49*(21*i+m))&(2*S-1) for b in range(62) for i in range(N[b]) for m in range(21) if b+3*m>=62)=={S}
def bill(h,m):return S if m>=21 else (H[h]>>(49*m))%(2*S)
assert not sum(bill(h+1,m)!=min(S,(sum(w*bill(h,m+t) for w,t in [(1795,1),(192,2),(32,4),(16,6),(12,12)])+2046)//2047) for h in range(8) for m in range(21))
s=(Path(sys.argv[1])/'Uniform2754OutsideStoredDepleteWholeTable.lean').read_text()
s=re.sub(r'\(eval% ShrinkFieldTags2752.read 49 (\d+) (0x\w+)\)',dec,s)
W=fields('wholeRow')
def whole(b,p):return S if b>=62 else W[b]>>(49*p)&(2*S-1)
def estimate(b,p):return min(S,(41*sum(whole(z,b+1) for l,z in R[b] if elig(p,l,z))+2047)//2048)
miss=[(b,p,whole(b,p),estimate(b,p)) for b in range(62) for p in range(62) if whole(b,p)!=estimate(b,p)]
reachable={(0,0)}
for b in range(62):
 for p in range(b+1):
  if (b,p) in reachable:reachable.update((z,b+1) for l,z in R[b] if z<62 and elig(p,l,z))
assert not any((b,p) in reachable for b,p,*_ in miss)
assert all(whole(b,p)==S or (b,p) in reachable for b in range(62) for p in range(62))
assert H[0]==C[0]
for b in range(62):
 assert I[b] < 8**(b+1) and P[b] < 64**N[b]
 assert C[b] < 2**(49*21*N[b]) and W[b] < 2**(49*62)
assert all(h < 2**(49*21) for h in H)
print('whole',len(reachable),len(miss))
