"""Regenerate the six redirected S SmallBuilt matches and SmallReplay proofs."""
from hashlib import sha256
import subprocess

assert __debug__
cases = [(16,0,9,8),(16,1,8,9),(32,1,8,9),(64,1,8,9),(16,2,10,12),(16,8,9,12)]
digest = sha256()
sizes = [0,0]
counts = []
for s,(u,b,L,t) in enumerate(cases):
    arms = [(x,y) for x in range(L) for y in range(L) if max(x,y)==L-1 or x+y<=t]
    d = 2*(L-2)-t
    assert len(arms)==L*L-d*(d+1)//2
    counts.append(len(arms))
    body = "def data : ℕ → ℕ → ℕ\n"
    for x,y in arms:
        body += f"  | {x}, {y} => eval% packedPlane {u} {b} {L} {x} {y}\n"
    body += "  | _, _ => 0\n"
    check = "".join(f"theorem row{k} : replay {s} {L} data {k} = true := by decide +kernel\n" for k in range(9))
    check += f"theorem passed (k : ℕ) (hk : k ≤ 8) : replay {s} {L} data k = true := by\n  interval_cases k\n"
    check += "".join(f"  · exact row{k}\n" for k in range(9))
    for i,(name,text,end) in enumerate([("Built",body,"end Uniform"),("Replay",check,"#print")]):
        source = subprocess.check_output(["git","show",f"315d20a4c:src/Uniform2754Small{name}{s}.lean"],text=True)
        assert source[source.index(text.split()[0]+" "):source.index(end)]==text
        digest.update(text.encode())
        sizes[i] += len(text.encode())
print(counts,sum(counts),sizes,sum(sizes),digest.hexdigest())
