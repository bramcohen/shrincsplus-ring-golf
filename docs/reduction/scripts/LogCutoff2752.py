"""Cutoff arithmetic for the 26-payment log signer. Python 3, no dependencies."""
from functools import cache
from math import exp, log, ceil, comb, isqrt, factorial

# Upper bounds are multiples of 1/D. Floating-point values only suggest
# positive parameters or display the results.
D = 1 << 512
def div(a, b):
    return -(-a // b)

def mul(a, b):
    return div(a*b, D)

def power(a, n):
    v = D
    while n:
        if n & 1:
            v = mul(v, a)
        a = mul(a, a)
        n >>= 1
    return v

def exponential(x):
    # exp(x/D) <= (1-x/(D*2^50))^(-2^50)
    assert x < D << 50
    return power(div(D*D << 50, (D << 50)-x), 1 << 50)

def mixture(x, y, z):
    # x,y,z are integer numerators with denominator R.
    # Horner would also work. The fixed-point tail uses a geometric series.
    assert x > 0 and y > 0 and 0 < z < R
    p = w = D
    s = 0
    for i in range(div(2*x, R)+65):
        s += mul(p, exponential(div(y*w, R)))
        p = div(p*x, R*(i+1))
        w = div(w*z, R)
    return s + 2*mul(p, exponential(div(y*w, R)))

R = 1 << 32

def witness(m, n, r, z, x, y):
    # One exponential curve in the threshold k. Return its log-free
    # numerator and growth ratio, keeping the exponentials balanced.
    phi = mixture(x, y, z)
    # phi^m * (n R/(m x e))^n * (r R/(m y e))^r.
    # Keep the scale separate from the mantissa as we raise the powers.
    a = R * ((1 << 120) + m)
    e = sum(D//factor for factor in FACT)
    return product((phi, D, m), (n*a*D, m*x*e << 120, n),
                   (r*a*D, m*y*e << 120, r)), z

FACT = [1]
for i in range(1, 61):
    FACT.append(FACT[-1]*i)

def product(*terms):
    # Return (mantissa, shift) representing mantissa * 2^shift / D.
    p, t = D, 0
    for a, b, n in terms:
        assert a > 0 and b > 0
        shift = a.bit_length() - b.bit_length()
        v = div(a << max(0, 512-shift), b << max(0, shift-512))
        while n:
            if n & 1:
                p = mul(p, v)
                t += shift
                if p >= 2*D:
                    p = div(p, 2)
                    t += 1
            n >>= 1
            v = mul(v, v)
            j = v.bit_length() - 513
            v = div(v, 1 << j) if j >= 0 else v << -j
            shift = 2*shift + j
    return p, t

def at(curve, k):
    (p,t),z = curve
    u,h = product((R,z,k-1))
    d = t+h
    return min(D, div(mul(p,u), 1 << -d)) if d < 0 else min(D, mul(p,u) << d)

def hint(m, n, theta):
    a = n/m
    lo, hi = a, a*min(4,exp(theta*a))
    for _ in range(17):
        mu = (lo+hi)/2
        s = w = 0
        p = exp(-mu)
        for i in range(ceil(mu*2+36)):
            term = p*exp(mu*(exp(-theta*i)-1))
            s += term
            w += i*term
            p *= mu/(i+1)
        if w < a*s:
            lo = mu
        else:
            hi = mu
    return round(mu*R)

@cache
def curves(m, n):
    a = n/m
    for_theta = ([.1,.2,.32,.42,.5,.56,.61,.65,.72,.78,.85,.95]
                 if a > 20 else [.04,.09,.15,.22,.3,.39,.5,.64,.8,1,1.22,1.48,1.8,2.2,2.75,3.5])
    result = []
    for v in for_theta:
        theta = v/a
        if theta > 6:
            break
        x = hint(m,n,theta)
        result.append(witness(m,n,n,round(exp(-theta)*R),x,x))
    return result

@cache
def square(m,n,k):
    if n*n < m*k:
        return D
    return min([D]+[at(c,k) for c in curves(m,n)])
profiles=[
[(90,10988,1328199),(512,2482,10988),(512,1237,2482),(128,458,1237),(120,293,458),(32,135,293),(32,105,135),(8,64,105)],
[(78,9270,1090041),(512,2283,9270),(512,1185,2283),(256,627,1185),(131,344,627),(32,140,344),(17,81,140),(16,69,81)],
[(124,11800,1100000),(512,2540,11800),(512,1214,2540),(128,448,1214),(128,293,448),(32,129,293),(16,74,129),(16,64,74)],
[(128,12250,1150000),(512,2640,12250),(512,1250,2640),(256,616,1250)]]
profiles += [profiles[-1][:3]+x for x in [[(16,162,1250),(256,274,162)],[(16,162,1250),(16,77,162),(256,211,77)]]]

def supply(tail, m, n, k):
    q = s = square(m,n,k)
    for bound, lower in tail:
        if q >= D:
            break
        if bound < D >> 130:
            return min(D,s+bound)
        v = max(q,square(m,lower,k))
        s += mul(bound,v-q)
        q = v
    return min(D,s)

def law(rows):
    tail = []
    for m,n,t in rows[:0:-1]:
        grid = sorted({t-t*i//1000 for i in [
            0,2,4,5,6,7,8,10,12,15,18,21,25,30,35,40,45,50,55,60,70,80,90,
            100,110,120,130,140,150,165,180,195,210,225,240,260,280,300,
            320,340,360,380,400,425,450,475,500,525,550,575,600,650,700,800,900
        ]}, reverse=True)
        if t < 500:
            grid = sorted(set(grid) | set(range(t,0,-max(1,t//65))),reverse=True)
        old = tail
        tail = []
        v = D
        for k,lo in zip(grid,grid[1:]+[0]):
            v = min(v,2*supply(old,m,n,k))
            tail.append((v,lo))
            if v < D >> 130:
                break
    m,n,t = rows[0]
    return lambda k: supply(tail,m,n,k)


cuts = [1000,999,995,990,980,950,900,800,700,500,300,100,50,10,0]
bits = [
 [65,67,69,71,76,83,83,83,83,84,84,84,85,85],
 [59,60,63,65,69,72,72,72,72,73,73,73,73,74],
 [38,39,39,39,41,44,52,63,64,64,64,64,65,65],
 [44,44,45,45,45,45,46,48,51,53,55,58,58,63]]
P = [144058636,108655362,162441248,173287348]
C = [101064,101520,98224,63620]
M = 10**6
base = [56*M,97*M,56*M,81*M]
def lazy(j,h,check=False):
    p = P[j]
    a = h
    for i,(m,c,_) in enumerate(profiles[j][:3 if j==3 else 4]):
        n = min(c,isqrt(m*a)+1+[55,115,120,85][i])
        if check and n<c:
            theta = min(.78*m/n, -log(a*m/(n*n))*.8)
            x = hint(m,n,theta)
            bound = at(witness(m,n,n,round(exp(-theta)*R),x,x),a)
            assert bound <= D>>36, (j,h,i,n,a,-log(bound/D,2))
        p -= (c*c-n*n) << i
        a = n
    return base[j]+225*C[j]+9*p+160*h

def check_laws():
    for i,rows in enumerate(profiles):
        j=min(i,3)
        f = law(rows)
        m,n,t = rows[0]
        for u,b in zip(cuts,bits[j]):
            v=f(div(t*u,1000))
            assert v <= D>>b,(i,u,b,-log(v/D,2))
        print("verified",i,flush=True)

def check_prices():
    for j,rows in enumerate(profiles[:4]):
        m,n,t=rows[0]
        for a in range(0,t,7500):
            lazy(j,min(t,a+7500),True)
        print('lazy',j,flush=True)
# Independent rounded inputs for upper and lower offer rates.
screened = [3141662660077027915844630148661146,
            3124360516055023266339040816760370,
            3127270784207558939199338161207618,
            3199870010607987969621066592200204]
normal = [4790,3750,5350,5680]
worst = [7730,6000,8700,9300]
extra = [162,150,136,78]
alpha = 2**81 *39*135*255**15*16773*5713 * (D >> 256)
den = [1,384,384*512,193000000]

def series(r,n):
    if n == 0:
        return 0
    if n % 2:
        return D + mul(r,series(r,n-1))
    return mul(D+power(r,n//2),series(r,n//2))

def weighted(p,r,n):
    return mul(p,power(r,n))

@cache
def grid(j):
    t = profiles[j][0][2]
    x = 128070*screened[j]*(D >> 144)
    return [(lazy(j,min(t,a+7500)), mul(power(D-x,a),
            mul(x,series(D-x,min(7500,t-a))))) for a in range(0,t,7500)]

@cache
def row(j,r):
    m,n,t = profiles[j][0]
    x = 128070*screened[j]*(D >> 144)
    full = base[j]+225*C[j]+9*P[j]+160*t
    a = sum(weighted(p,r,c) for c,p in grid(j))+weighted(D>>23,r,full)
    f = weighted(power(D-x,t)+(D>>100),r,full)
    f += weighted(D>>78,r,full+2*P[j])
    # Arbitrary tables in the exceptional class. At HT2 split out
    # the possibility of six distinct high limbs at the same low limb.
    if j==0:
        b = weighted(D>>extra[j],r,7060*M) + weighted(D>>220,r,worst[j]*M)
    else:
        b = weighted(D>>extra[j],r,worst[j]*M)
    f += b
    a += b
    w = 8*m+160
    d = 4*m-15
    y = mul(D-x,power(r,w))
    for u,e in zip(cuts[1:],bits[j]):
        l = div(t*u,1000)
        p = weighted(D>>e,r,normal[j]*M-d*l)
        a += mul(p,mul(x,mul(power(r,w),mul(power(y,l),series(y,t-l)))))
        f += mul(p,max(power(y,l),power(y,t))+weighted(D>>100,r,w*t))
    return a,f

def times(*args):
    p=D
    for a in args:
        p=mul(p,a)
    return p

def counts(L):
    for a in range(1,L+1):
        for b in range(L-a+1):
            for c in range(L-a-b+1):
                yield a,b,c,L-a-b-c

def tilt(t):
    r = D + div(86643*t*D,10**15)
    U,V = [],[]
    for j in range(4):
        a,f = row(j,r)
        U.append(f)
        V.append(a)
    @cache
    def single(j,d):
        if d==0:
            return D
        return div(row(j,power(r,d+1))[0]*D,row(j,r)[0])
    @cache
    def moment(j,m,d):
        if m==1 or d==0:
            return single(j,d)
        return sum(comb(d,k)*mul(single(j,k),moment(j,m-1,d-k))
                   for k in range(d+1))
    for j in [2,1,0]:
        U[j]+=mul(V[j],U[j+1])
        V[j]=mul(V[j],V[j+1])
    for j in range(4):
        U[j]=div(U[j],den[j])
        V[j]=div(V[j],den[j])
    scan=power(r,430)
    h=D
    out={}
    # Upper bound on the reciprocal at the ordinary startup price.
    inv = power(div(D*D,r),2**36-1040*M)
    for L in range(1,16):
        skip = D-alpha+div((L-1)*alpha,384)
        h=mul(h,div(scan*alpha,D-mul(scan,skip)))
        for ns in counts(L):
            if L==1:
                value=V[0]
            else:
                value=0
                for k in range(4):
                    hts=[v-(i==k)-(i==0) for i,v in enumerate(ns)]
                    if min(hts)<0:
                        continue
                    mult=factorial(L-2)
                    for v in hts:
                        mult//=factorial(v)
                    value+=mult*times(V[k],*(power(U[i],v-(i==k))
                                               for i,v in enumerate(ns)))
            for j in range(3):
                d=sum(ns[j+1:])
                value=mul(value,moment(j,L-d,d))
            out[ns]=times(value,h,D+(D>>25),inv)
    return out

def check_tail():
    values=[tilt(t) for t in range(12,57)]
    best={k:min(v[k] for v in values) for k in values[0]}
    print('cutoff',-log(sum(best.values())/D,2))
    print(sorted([(-log(x/D,2),k) for k,x in best.items()])[:7])
    assert sum(best.values())<=D>>390

def check_frames():
    for j,rows in enumerate(profiles[:4]):
        m,n,t=rows[0]
        assert n<2**14
        # Match shortage by 2.6 percent of the full area.
        v=square(m,n,div(974*n*n,1000*m)+1)
        assert v <= D>>220
        # First-operand coincidences inside old_pair.
        for prof in (profiles[3:] if j==3 else [rows]):
            for mod,c,_ in prof[1:]:
                assert comb(c,121)*((1<<120)+mod)**121 * 2**210 <= (mod<<120)**121
        regular=base[j]+42*P[j]-12*n*n+660*C[j]+div(520*n*n,1000)+16*n
        assert regular <= normal[j]*M
        extensions=[[(1,8,64)],[(1,69,81),(1,9,69),(1,3,9)],[(1,8,64)],[]]
        lookup=max(sum(4*(1<<i)*a*b for i,(_,a,b) in enumerate((p+extensions[j])[1:]))
                   for p in (profiles[3:] if j==3 else [rows]))
        peak=base[j]+50*P[j]+175*t+420*C[j]+lookup
        assert peak <= worst[j]*M
        assert j or peak-56*P[j]//10 <= 7060*M
        x=128070*screened[j]*(D>>144)
        a=sum(mul(D>>b,power(D-x,div(u*t,1000))) for u,b in zip(cuts[1:],bits[j]))
        assert j==3 or mul(a,D>>86)+(D>>180) <= D>>extra[j]
    assert comb(24500,6)*2048*2**220 <= 2**320
    assert 11+250 <= 34*8
    assert 29*4992*2160 >= 384*813696
    assert 512*29*4992*2160 >= 193000000*828
    assert power(D+div(86643*56*D,10**15),3460*M) <= D<<25
    assert 11*59749949+225*59570+350*M < 1040*M
    assert 21809**14*2**100 < 10**98
    assert 2**403*98704**15 <= (123456*10**8)**15
    assert 2**8+1+1 < 15667

if __name__ == '__main__':
    check_frames()
    check_tail()
    check_prices()
    check_laws()
