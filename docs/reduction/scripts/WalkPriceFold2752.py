"""Check two factorial convolutions for clipped hot/cold Walk prices."""
from hashlib import sha256
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeRetainSat2752 as S


def conv(a,b):
    bits = (sum(a)*sum(b)).bit_length()+1
    def pack(row):
        return sum(x << (i*bits) for i,x in enumerate(row))
    z = pack(a)*pack(b)
    return [(z >> (bits*i)) % (1 << bits) for i in range(len(a))]


def mixed(values):
    n = len(values)-1
    f = [factorial(i) for i in range(n+1)]
    g = [f[-1]//x for x in f]
    def binomial(row):
        y = conv([x*h for x,h in zip(row,g)],g)
        return [z*a//(f[-1]**2) for z,a in zip(y,f)]
    a = binomial([x << (3*i) for i,x in enumerate(reversed(values))])
    return binomial([x*7**t for t,x in enumerate(reversed(a))])


def verify(table):
    digest = sha256()
    count = 0
    for c,row in enumerate(table):
        t = [S.up(x << 74,S.moments.DEN << (8*i)) for i,x in enumerate(row)]
        for cut in (7,8,9,10):
            prices = t[:cut]+[max(t[cut:],default=0)]*max(0,len(t)-cut)
            for offset in range(len(t)):
                for n in range(len(t)-offset):
                    values = prices[offset:offset+n+1]
                    for l,y in enumerate(mixed(values)):
                        direct = sum(comb(l,b)*comb(n-l,a)*8**(n-a)*values[a+b]
                                     for a in range(n-l+1) for b in range(l+1))
                        assert y == direct
                        count += 1
                        digest.update(f"{c} {cut} {offset} {n} {l} {y}\n".encode())
    print(count,digest.hexdigest())


if __name__ == "__main__":
    verify(S.terminal_inputs())
