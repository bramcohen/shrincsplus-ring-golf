"""Round-trip the executable Alias29 rows through a common atom dictionary."""
from hashlib import sha256
import re
import subprocess

assert __debug__
names = [["central"]+[f"{side}{s}{d}" for side in ("front","back")
         for s in range(5) for d in (0,2)],
         [f"markC_{d}" for d in range(1,5)]+[f"mark{side}_{s}{d}"
         for side in "AB" for s in range(5) for d in range(1,5)]]
atoms = []
spec = []
old = []
for family,group in zip(("FastRows","MarkRows"),names,strict=True):
    text = subprocess.check_output(["git","show",f"315d20a4c:src/Alias29{family}.lean"],text=True)
    for name in group:
        start = text.index(f"def {name} ")
        body = text[start:text.index("\n\n",start)+2]
        old.append(body)
        for line in body.splitlines()[2:-2]:
            match = re.search(r"cnt b ([xyzw n]+) \* \((\d+) \* v\^(\d+)\)",line)
            guard = re.search(r"if n ≤ (.) then",line)
            g = "nxyzw".index(guard[1]) if guard else 0
            mask = sum((a==b)<<i for i,(a,b) in enumerate(zip(match[1].split(),"xyzw",strict=True)))
            coeff = [0,1,2,4,8,16,32].index(int(match[2]))
            power = int(match[3])
            assert power in (0,1)
            atom = (((g*16+mask)*7+coeff)*2+power)
            if atom not in atoms:
                atoms.append(atom)
            spec.append(65+atoms.index(atom))
        spec.append(64)
assert len(atoms)==27 and len(spec)==296
payload = bytes(spec)
tokens = iter(payload)
new = []
for name in sum(names,[]):
    out = f"def {name} (b v x y z w : Nat) :=\n  let n := cap b+1\n"
    length = 0
    while (token:=next(tokens))!=64:
        a,e = divmod(atoms[token-65],2)
        a,c = divmod(a,7)
        g,m = divmod(a,16)
        args = " ".join(x if m&(1<<i) else "n" for i,x in enumerate("xyzw"))
        term = f"cnt b {args} * ({[0,1,2,4,8,16,32][c]} * v^{e})"
        if g:
            term = f"(if n ≤ {'nxyzw'[g]} then {term} else 0)"
        out += f"  {term} + (\n"
        length += 1
    new.append(out+"  0"+")"*length+"\n\n")
assert next(tokens,None) is None and old==new
print(len(old),len("".join(old).encode()),len(str(atoms)),len(payload),sha256("".join(new).encode()).hexdigest())
