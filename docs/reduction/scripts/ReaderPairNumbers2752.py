"""Recover both PairNumbers columns and the second moments from the 36 pair constants."""
from hashlib import sha256
import re
import subprocess

assert __debug__


def source(name):
    return subprocess.check_output(["git","show",f"315d20a4c:src/Pair{name}.lean"],text=True)


blocks = {}
for b in range(6):
    for i,j,v in re.findall(r"^def v(\d)(\d) : ℕ := (0x[0-9a-f]+)$",source(f"Batch{b}"),re.M):
        assert (int(i),int(j)) not in blocks
        blocks[int(i),int(j)] = int(v,16)
assert set(blocks)=={(i,j) for i in range(8) for j in range(i+1)}
B = 1<<28
assert max(blocks.values())<B**1021
columns = [[],[]]
for k in range(1021):
    coeff = sum((1 if i==j else 2)*(-1)**(i.bit_count()+j.bit_count())*((v>>(28*k))%B)
                for (i,j),v in blocks.items())
    if coeff:
        columns[coeff<0].append((abs(coeff),k))
body = ""
for name,rows in zip(("positive","negative"),columns,strict=True):
    body += f"def {name} : List (ℕ × ℕ) := [\n"
    body += ",\n".join("  "+", ".join(map(str,rows[j:j+8])) for j in range(0,len(rows),8))+"\n]\n"
body += "def secondNum : ℕ → ℕ\n"
for n in range(28):
    pos,neg = (sum(w*x**n for w,x in rows) for rows in columns)
    assert pos>=neg
    body += f"  | {n} => {pos-neg}\n"
body += "  | _ => 0\n"
old = source("Numbers")
assert old[old.index("def positive"):old.index("theorem numeric")]==body
print(list(map(len,columns)),len(body.encode()),sha256(body.encode()).hexdigest())
