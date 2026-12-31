"""Rebuild unmarked Eval theorem bodies with no literals or keys as input."""
from hashlib import sha256
from math import prod
from pathlib import Path
import runpy

assert __debug__
pilot = runpy.run_path(str(Path(__file__).with_name("ReaderEvalProjection2752.py")))
digest = sha256()
seen = set()
literals = bodies = 0
for group,(b,s) in enumerate([(0,4),(1,3),(1,2),(1,1),(2,0),(8,0)]):
    for d in ([2] if b == 0 else [0,2]):
        terms = []
        data = pilot["triples"](b,s,d)
        for k in range(1,7):
            for a in ([0] if s >= 2 else range(7-k)):
                for c in ([0] if b == 0 else range(7-k-a)):
                    if d == 0 and a+c == 0:
                        continue
                    value = sum(h*prod(pilot["expand"](v)**e for v,e in zip(vs,(k,a,c),strict=True))
                                for h,vs in data)
                    z = f"{value:#x}"
                    literals += len(z)
                    terms.append(f"code {b} {s} {d} {k} {a} {c} = ({z}:Int)")
        for i in range(0,len(terms),7):
            suffix = f"{group}{d}{i//7:02}"
            module = f"Eval{suffix}"
            body = f"theorem eval{suffix} : " + " ∧\n  ".join(terms[i:i+7]) + " := by decide +kernel\n"
            source = pilot["source"](module)
            assert source[source.index("theorem "):source.index("#print")] == body, module
            bodies += len(body.encode())
            digest.update(body.encode())
            seen.add(module)
assert seen == set(pilot["modules"].values())
print(len(seen),bodies,literals,bodies-literals,digest.hexdigest())
