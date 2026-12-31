"""Check normalized overlap by a triangular shift-and-add recurrence."""
from hashlib import sha256
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeGroupedPair2752 as G


def lanes(rows, limit, mode, precision):
    # mode 0 short, 1 early, 2 late
    front = rows[mode != 0]
    def data():
        for d in range(limit+1):
            for i in range(d+1):
                x = front.get((d,i),0)
                if mode == 0 and d > 12 or mode == 1 and d <= 12:
                    x = 0
                yield d,i,G.align(x*factorial(i),51*d-8*i-precision)
    base = list(data())
    width = max(x.bit_length() for d,i,x in base) + 45
    unit = 1 << width
    word = [0]*(limit+1)
    for d,i,x in base:
        word[d] += x << (i*width)
    for w in range(limit+1):
        for d,z in enumerate(word):
            yield d,w,[(z >> (i*width)) % unit for i in range(d+1)]
            assert z < unit**(d+1)
        word = [a+2*(b >> width) for a,b in zip(word,word[1:])]


def verify(q, books, bits=122):
    digest = sha256()
    terms = rows = 0
    for k in range(q+1):
        for m in range(16 if k<5 else 1):
            front = [f[k,m] for f,_ in books]
            tables = [dict(((d,w),v) for d,w,v in lanes(front,q-k,mode,bits+98))
                      for mode in range(3)]
            for p,d,big,marks,items in G.left_sums(q,k,front):
                mode = 0 if not big else 1 if 0 in marks else 2
                # For w>12 the late region starts at zero as well.
                w = p-d
                if w > 12:
                    mode = 2
                values = tables[mode][d,w]
                actual = dict(items)
                rows += 1
                for i,v in enumerate(values):
                    a = G.align(v*(factorial(d)//factorial(i)),98)
                    b = G.align(actual.get(i,0)*factorial(d),42*p+51*d-8*i-bits)
                    assert b <= a <= b+1
                    terms += 1
                    digest.update(f"{k} {m} {p} {d} {mode} {i} {a}\n".encode("ascii"))
    print(q,bits,rows,terms,digest.hexdigest())


if __name__ == "__main__":
    verify(22,[G.sat.prepare(22,big,nonempty=True) for big in range(2)])
