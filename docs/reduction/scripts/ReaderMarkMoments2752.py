"""Check all six marked elimination orders at both module and shared boundaries."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import runpy

assert __debug__
root = Path(__file__).parent
shared = runpy.run_path(str(root / "ReaderMarkSparse2752.py"))
excluded = runpy.run_path(str(root / "ReaderMarkSupport2752.py"))["excluded"]
values = shared["computed"]
assert len(values) == 582 and len(excluded) == 269 and excluded <= values.keys()


def fold(params, queries, order):
    powers = {tuple(q[3+i] for i in order): q for q in queries}
    table = {((),tuple(key[i] for i in order)): v for key,v in shared["all_terms"][params]}
    count = 0
    for j in range(3):
        next_exps = defaultdict(set)
        for p in powers:
            next_exps[p[:j]].add(p[j])
        new = Counter()
        for (prefix,key),v in table.items():
            if not v:
                continue
            needed = next_exps[prefix]
            for e in range(max(needed)+1):
                if e:
                    if not key[0]:
                        break
                    v *= key[0]
                    count += 1
                if e in needed:
                    new[prefix+(e,),key[1:]] += v
        table = new
    assert all(table[p,()] == values[q] for p,q in powers.items())
    return count


for separate in (False,True):
    for prune in (False,True):
        groups = defaultdict(list)
        for q in values:
            if prune and q in excluded:
                continue
            module = shared["modules"][q] if separate else ""
            groups[q[:3],module].append(q)
        total = 0
        digest = sha256()
        for (params,module),queries in sorted(groups.items()):
            cost,order = min((fold(params,queries,p),p) for p in permutations(range(3)))
            total += cost
            digest.update(f"{params} {module} {order} {cost}\n".encode())
            if not separate and not prune:
                print(params,order,cost)
        print(separate,prune,len(groups),total,digest.hexdigest(),flush=True)
