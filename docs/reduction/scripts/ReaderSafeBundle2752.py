"""Regenerate only the safeNN declarations, leaving all diagnostics and load proofs out."""
from hashlib import sha256
import subprocess

assert __debug__
digest = sha256()
total = 0
keys = [(16,d) for d in range(1,11)]+[(32,10),(64,10)]
seen = set()
for lo,hi in [(1,4),(5,7),(8,10),(11,14),(15,17),(18,20),(21,23),(24,26),(27,28)]:
    name = f"Alias29Bundle{lo:02}to{hi:02}"
    src = subprocess.check_output(["git","show",f"315d20a4c:src/{name}.lean"],text=True)
    for q in range(lo,hi+1):
        body = f"theorem safe{q:02} : SizeBundle {q} := by\n  constructor\n"
        for u,d in keys:
            assert (q,u,d) not in seen
            seen.add((q,u,d))
            pre = (f"smallAt (q:={q}) (u:={u}) (d:={d}) (by decide) (by unfold Width;decide) (by decide) "
                   if q<=6 else "")
            body += f"  · exact {pre}Integer.Alias29Check{q:02}.size{d}u{u}\n"
        assert body+f"#print axioms safe{q:02}" in src,q
        total += len(body.encode())
        digest.update(body.encode())
assert len(seen)==336
print(total,digest.hexdigest())
