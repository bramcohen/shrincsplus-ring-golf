"""Check the signed moment recurrence against every Eval and CachedRows literal."""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import runpy

assert __debug__
shared = runpy.run_path(str(Path(__file__).with_name("ReaderEvalProjection2752.py")))
triples, expand, evals = (shared[k] for k in ("triples","expand","evals"))
groups = defaultdict(list)
for q in evals:
    groups[q[:3]].append(q)


spans = Counter()


def fold(params, queries, order):
    powers = {tuple(q[3+i] for i in order):q for q in queries}
    table = Counter()
    for d,values in triples(*params):
        table[(),tuple(values[i] for i in order)] += d
    costs = []
    for level in range(3):
        need = defaultdict(set)
        for key in powers:
            need[key[:level]].add(key[level])
        result = Counter()
        count = 0
        for (prefix,rest),weight in table.items():
            if not weight:
                continue
            exps = need[prefix]
            z = expand(rest[0])
            hi,lo = divmod(rest[0],1 << 136)
            assert lo+hi < 1 << 18
            for e in range(max(exps)+1):
                if e:
                    if not z:
                        break
                    direct = weight*z
                    if hi and lo:
                        spans["both"] += 1
                    elif hi:
                        spans["high"] += 1
                    else:
                        spans["low"] += 1
                    weight = weight*lo + ((weight*hi) << 1632)
                    assert weight == direct
                    count += 1
                if e in exps:
                    result[prefix+(e,),rest[1:]] += weight
        costs.append(count)
        table = result
    answers = {q:table[t,()] for t,q in powers.items()}
    assert all(evals[q] == ans for q,ans in answers.items())
    return costs,answers


orders = {(0,4,2):(1,2,0)}
for s in (2,3):
    for m in (0,2):
        orders[1,s,m] = (1,0,2)
digest = sha256()
total = 0
for params,queries in sorted(groups.items()):
    order = orders.get(params,(0,1,2))
    costs,answers = fold(params,queries,order)
    print(params,order,costs,sum(costs),flush=True)
    total += sum(costs)
    for q,v in sorted(answers.items()):
        digest.update(f"{q} {v:#x}\n".encode())
print(len(evals),total,digest.hexdigest())

print(spans)
spans.clear()
separate = defaultdict(list)
for q,module in shared["modules"].items():
    separate[module,q[:3]].append(q)
separate_total = 0
for (_,params),queries in sorted(separate.items()):
    costs,_ = fold(params,queries,orders.get(params,(0,1,2)))
    separate_total += sum(costs)
print(len(set(shared["modules"].values())),len(separate),separate_total)
print(spans)
