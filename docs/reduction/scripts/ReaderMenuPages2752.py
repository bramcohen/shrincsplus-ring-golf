"""Round-trip the front's menu pages without changing profile or group order."""
from ast import literal_eval
from hashlib import sha256
import re,subprocess
s=subprocess.check_output(['git','cat-file','blob','848fbef6e7fed5a6ca9bf4b383705cf041512ede']).decode()
def parse(name):
    data=re.findall('noncomputable def '+name+r'(\d+) : .*? :=\n  (\[.*\])$',s,re.M)
    assert [int(i) for i,_ in data]==list(range(len(data)))
    pages=[literal_eval(t) for _,t in data]
    assert all(len(p)==64 for p in pages[:-1]) and 0<len(pages[-1])<=64
    return pages
ids=parse('kofC')
menus=parse('keyC')
groups=sum(ids,[])
rows=sum(menus,[])
terms=[t for l,x in rows for t in x]

def check(name,n):
    def tree(i,j):
        if j==i+1:
            return name+str(i)
        m=(i+j)//2
        return f'if n < {m} then '+tree(i,m)+' else '+tree(m,j)
    assert tree(0,n)==s.split('def '+name+' (n')[1].split(':=\n  ')[1].splitlines()[0]
    return sum(len(x) for x in re.findall('noncomputable def '+name+r'\d+ : .*? :=\n  (\[.*\])$',s,re.M))

def pack(w,xs):
    assert all(0<=x<(1<<w) for x in xs)
    return sum(x<<(w*j) for j,x in enumerate(xs))
def field(z,w,j):
    return z>>(w*j)&((1<<w)-1)
def triple(t):
    a,b,c=t
    assert 2<=a<6 and 0<=b<64 and -32<=c<96
    return a-2+(b<<2)+((c+32)<<8)
def restore(z):
    return 2+(z&3),(z>>2)&63,(z>>8)-32

def audit(name,pages,offset):
    before=check(name,len(pages))
    digest=sha256()
    after=0
    for i,p in enumerate(pages):
        n=len(p)
        if name=='kofC':
            z=pack(12,p)
            expr=f'idPage {n} {hex((z<<12)+offset+i)}'
            assert [field(z,12,j) for j in range(n)]==p
        else:
            entries=[]
            ends=[0]
            for h,ts in p:
                entries.extend(map(triple,ts))
                ends.append(len(entries))
            z=pack(9,ends)+(pack(15,entries)<<(65*9))
            expr=f'menuPage {64*i} {n} {hex((z<<12)+offset+i)}'
            for j in range(n):
                h=sum(64*i+j>=b for b in [231,1658,2731,2967])
                a,b=[field(z,9,k) for k in (j,j+1)]
                assert (h,[restore(field(z>>(65*9),15,k)) for k in range(a,b)])==p[j]
        assert int(expr.split()[-1],16)>>12==z
        after+=len(expr)
        digest.update((expr+'\n').encode())
    print(name,before,after,before-after,digest.hexdigest())
assert len(rows)==2991 and len(groups)==15582 and set(groups)==set(range(len(rows)))
audit('kofC',ids,246)
audit('keyC',menus,490)
print(len(terms),len(set(terms)),sum(len(rows[g][1]) for g in groups))
