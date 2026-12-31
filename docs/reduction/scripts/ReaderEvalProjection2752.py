"""Project the signed Alias29 rows before the power products.

Uses the prefix and delayed-shift identities of ReaderCacheGenerate2752.
"""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import re
import subprocess
import sys

assert __debug__
base = 1 << 136
stats = Counter()


@cache
def source(module):
    return subprocess.check_output(["git","show",f"315d20a4c:src/Alias29{module}.lean"],text=True)


@cache
def grid(b):
    name, n, r = {0: ("top",8,255), 1: ("second",7,255),
                  2: ("middle",9,1445), 8: ("last",8,2025)}[b]
    bits = int(re.search(rf"def {name} : Nat := (0x[0-9a-f]+)",source("Alphabet"))[1],16)
    points = list(product(range(n+1),repeat=4))
    counts = Counter(tuple(1+((bits >> (16*i+4*j))%16) for j in range(4)) for i in range(r))
    for j in range(4):
        for t in points:
            if t[j]:
                counts[t] += counts[t[:j]+(t[j]-1,)+t[j+1:]]
    assert counts[(n,)*4] == r

    @cache
    def multi(f):
        x = f*2048
        return max(0,2*x-r*2048) + sum(
            max(0,min(2*x-(r*2048 >> i),(r*4096 >> i)-x)) << (136*i)
            for i in range(1,12))

    diff = {t:multi(counts[t]) for t in points}
    for j in range(4):
        diff = {t:diff[t]-diff.get(t[:j]+(t[j]+1,)+t[j+1:],0) for t in points}
    return n, counts, [(t,v) for t,v in diff.items() if v]


@cache
def formula(name):
    body = re.search(rf"^def {name} \(b v x y z w : Nat\) :=(.*?)(?=^def |^end )",
                     source("FastRows"), re.M|re.S)[1]
    terms = re.findall(r"(?:if n ≤ ([xyzw]) then )?cnt b ([xyzw n]+) \* \((\d+) \* v\^(\d+)\)",body)
    assert len(terms) == body.count("cnt b ")
    assert sum(int(c) for _,_,c,_ in terms) <= 128
    assert all(int(e)<=1 for _,_,_,e in terms)
    return terms


@cache
def triples(b,s,m):
    n, counts, entries = grid(b)
    names = ["central",f"front{s}{m}",f"back{s}{m}"]
    out = []
    for point, amount in entries:
        t = dict(zip("xyzwn",point+(n,),strict=True))
        key = tuple(sum(counts[tuple(t[x] for x in args.split())]*int(c)*base**int(e)
                        for test,args,c,e in formula(name) if not test or t[test]>=n) for name in names)
        out.append((amount,key))
    return out


def expand(x):
    return (x%base) + (x//base)*base**12


sizes = Path(sys.argv[1]).read_bytes()
assert sha256(sizes).hexdigest() == "430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13"
cache_values = {tuple(map(int,args.split(","))):int(z,16) for args,z in
                re.findall(r"\.entry ⟨false,([\d,]+)⟩ \((-?0x[0-9a-f]+):Int\)",source("CachedRows"))}
evals = {}
modules = {}
grouped = defaultdict(list)
for module in re.findall(r"^Alias29(Eval\d+)\t",sizes.decode(),re.M):
    for args,z in re.findall(r"\bcode ([\d ]+) = \((0x[0-9a-f]+):Int\)",source(module)):
        q = tuple(map(int,args.split()))
        assert q not in evals and sum(q[3:])<=6
        modules[q] = module
        evals[q] = int(z,16)
        grouped[q[:3],tuple(bool(e) for e in q[3:])].append(q)
assert len(evals) == 396 and evals == cache_values
if __name__ == "__main__":
    digest = sha256()
    for (params,active),queries in sorted(grouped.items()):
        table = Counter()
        terms = triples(*params)
        stats["input"] += len(terms)
        stats["visits"] += len(terms)*len(queries)
        for amount,values in terms:
            key = tuple(v if use else 1 for use,v in zip(active,values,strict=True))
            if all(key):
                table[key] += amount
                stats["before grouping"] += len(queries)
        live = [(key,h) for key,h in table.items() if h]
        stats["stored"] += len(live)
        stats["products"] += len(live)*len(queries)
        for q in sorted(queries):
            answer = sum(h*prod(expand(v)**e for v,e in zip(key,q[3:],strict=True))
                         for key,h in live)
            assert answer == evals[q]
            digest.update(f"{q} {answer:#x}\n".encode())
    print(len(evals),len(grouped),stats,digest.hexdigest())
