"""Regenerate the HeaderTickets rates, tilts and certificates at 315d20a4c."""
from ast import literal_eval
from collections import Counter
from functools import cache
from hashlib import sha256
from math import comb,perm
import subprocess

assert __debug__
src = subprocess.check_output(["git","show","315d20a4c:src/Alias29HeaderTickets.lean"],text=True)
old = literal_eval(src.split("def tilts : List ℕ := ")[1].splitlines()[0])
digits = []
for z in old:
    prev = 500
    for j in range(49):
        x = z>>(9*j)&511
        if -41<=x-prev<=42:
            digits.append(x-prev+41)
        else:
            digits.extend([84,x//85,x%85])
        prev = x
encoded = bytes(33 if i==57 else i+35 for i in digits)
it = iter(57 if i==33 else i-35 for i in encoded)
tilts = []
for q in range(16,79):
    t = 500
    z = 0
    for j in range(49):
        token = next(it)
        t = next(it)*85+next(it) if token==84 else t+token-41
        assert 0<=t<512
        z += t<<(9*j)
    tilts.append(z)
assert next(it,None) is None and tilts==old
R = 1<<40
hi = 1102492706220
lo = hi-1
calls = Counter()
prices = []
power_args = []


def up(a,b):
    return (a+b-1)//b


@cache
def weight(q,i):
    k = 40-max(i,1)
    a,b = k-20,max(k-30,0)
    t1 = (k-9)*2**(k-11)
    t2 = (a*(a-1)//2+a-1)*2**(k-22)
    t3 = (b*(b-1)*(b-2)//6+(b-1)*(b-2)//2 if b else 0)*2**max(0,k-33)
    return (2 if i==0 else 1)*max(0,2**k+t2*q*q-t1*q-t3*q**3)


def avoid(n,u):
    return up((u-1)**n<<200,u**n)


def price(q,u,h,e,j):
    b = 32-2*h-e
    n = q-h-e
    if n<0:
        return 0
    if not b:
        return avoid(n,u)
    t = tilts[q-16]>>(9*j)&511
    w = [weight(q,i) for i in range(12)]
    g = sum(w[7+k]*min(b,2**(k+1)) for k in range(5))
    m = b*(66*w[6]+sum((1<<(k+7))*w[7+k] for k in range(5)))
    lim = g+2*w[6]
    def exp(v):
        i = up(t*v,4*w[6])
        calls[i] += 1
        return up(hi**(i%256)*R*2**(i//256),R**(i%256))
    extra = sum((b*2**k-1)*(exp(2*w[k+1])-R) for k in range(3))
    fringe = b*16*(exp(2*w[5])-R)+b*8*(exp(2*w[4])-R)+sum(2*(exp(w[k+1])-R) for k in range(3))
    l = exp(lim)
    B = (u-1)*R//u+up((l-R)*m,2048*lim)+up(exp(g)*extra+l*fringe,2048*R)
    s = t*max(0,w[0]*b-g*(h+e)-e*2*w[6])//(4*w[6])
    x,y,r = B**n*2**200,40*n+s//256,s%256
    result = up(x*R**r,2**y*lo**r)
    prices.append((x,y,r,result))
    power_args.append((B,n,s))
    return result


rates = [[0]*3 for _ in range(16)]
for q in range(16,79):
    row = sum(comb(15,h)*comb(2,e)*perm(q,h+e)*price(q,64,h,e,2+3*h+e)*2048**(17-h-e)
              for h in range(16) for e in range(3))
    rates.append([price(q,16,0,0,0),price(q,32,0,0,1),up(row,2048**17)])
rates += [[avoid(q,u) for u in (16,32,64)] for q in range(79,99)]
body = f"def tilts : List ℕ := {tilts}\ndef rates : List (List ℕ) := {rates}\n"
certs = "".join(f"theorem cert{q} : computed {q} = rates.getD {q} [] := by decide +kernel\n" for q in range(16,79))
assert body in src and certs in src
print(len(encoded),len(body.encode()),len(certs.encode()),sum(calls.values()),len(calls),max(calls),sha256((body+certs).encode()).hexdigest())
