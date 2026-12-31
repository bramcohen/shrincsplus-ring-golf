"""Recompute all packed pair histograms at cae8a714ff from the two input tables."""
from hashlib import sha256
import re
import subprocess

assert __debug__


def source(name):
    return subprocess.check_output(["git","show",f"cae8a714ff:src/{name}.lean"],text=True)


src = source("Alias29ContactsReplay")
hist = source("Uniform2752FinalPGuardHistReplay")
rectangles,mults = [int(v,16) for v in re.findall(r"\((0x[0-9a-f]+) >>>",src)]
counts = [(mults>>(8*i))%256 for i in range(165)]
assert sum(counts)==255


def rect(a,b,c):
    return (rectangles>>(8*(322*a+23*b+c)))%256


def triple(i):
    a,b = divmod(i+int(i>=153),14)
    return a,b,max(0,22-a-b)


def terms(i,j):
    a,b,c = triple(i)
    d,e,f = triple(j)
    A,B,C = max(a,d),max(b,e),max(c,f)
    g0 = (B==13)*rect(A,13,0)+rect(A,B,C)
    g1 = rect(A,13,f)+rect(A,13,c)
    g2 = ((b==13)+(e==13))*rect(11,13,0)+rect(11,e,f)+rect(11,b,c)
    g3 = (b==13)*rect(a,13,0)+rect(a,b,c)
    g5 = (b==13)*rect(a,13,0)+rect(a,b,C)
    g6 = (B==13)*rect(a,13,0)+rect(a,B,c)
    g7 = rect(a,13,c)+rect(a,13,f)
    g8 = (B==13)*rect(a,13,0)+rect(a,B,C)
    g10 = (b==13)*rect(A,13,0)+rect(A,b,c)
    return [(g0,4),(g1,4),(g2,8)],[(g3,48),(g5,8),(g6,8),(g7,12),(g8,4),(g10,8),(g2,8)]


values = []
visits = 0
for lo in range(0,165,16):
    block = 0
    for i in range(lo,min(lo+16,165)):
        for j in range(165):
            w = counts[i]*counts[j]
            if w:
                visits += 1
                block += w*sum(n<<(48*k+24*r) for r,row in enumerate(terms(i,j)) for k,n in row)
    values.append(block)
body = "".join(f"def histBatchVal{16*i} : Nat := {v:#x}\n" for i,v in enumerate(values))
body += f"def histPairPack : Nat := {sum(values):#x}\n"
assert body in hist
print(visits,len(body.encode()),sum(len(hex(x)) for x in values+[sum(values)]),sha256(body.encode()).hexdigest())
