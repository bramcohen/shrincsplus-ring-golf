"""Rebuild MEval bodies using only key enumeration and computed values."""
from hashlib import sha256
from pathlib import Path
import re
import runpy

assert __debug__
pilot = runpy.run_path(str(Path(__file__).with_name("ReaderMarkSparse2752.py")))
computed = pilot["computed"]
assert len(computed) == 582
digest = sha256()
seen = set()
bodies = 0
visits = 0
for group,(b,s) in enumerate([(1,3),(1,2),(1,1),(2,0),(8,0)],1):
    for d in range(1,5 if s == 0 else 4):
        terms = []
        for k in ([0] if d == 4 else range(1,6)):
            for a in ([0] if s >= 2 else range(7-k)):
                for c in range(7-k-a):
                    if a+c == 0 or (d == 4 and a == 0):
                        continue
                    v = computed[b,s,d,k,a,c]
                    terms.append(f"markValue {b} {s} {d} {k} {a} {c} base = ({v:#x}:Int)")
                    visits += {1:1187,2:2338,8:1974}[b]
        for i in range(0,len(terms),8):
            suffix = f"{group}{d}{i//8:02}"
            module = f"MEval{suffix}"
            body = f"theorem meval{suffix} : " + " ∧\n  ".join(terms[i:i+8]) + " := by decide +kernel\n"
            source = pilot["read"](module)
            assert source[source.index("theorem "):source.index("#print")] == body
            bodies += len(body.encode())
            digest.update(body.encode())
            seen.add(f"Alias29{module}.lean")
assert seen == {f for f in pilot["files"] if re.fullmatch(r"Alias29MEval\d+\.lean",f)}
print(len(seen),bodies,visits,digest.hexdigest())
