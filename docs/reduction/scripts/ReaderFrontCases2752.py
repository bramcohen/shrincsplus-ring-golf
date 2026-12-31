"""Compare both branches of the retained front with all 612 recorded tariffs."""
from ast import literal_eval
from collections import Counter, defaultdict
from math import perm
import re
import subprocess

assert __debug__


def source(rev, name):
    return subprocess.check_output(["git", "show", f"{rev}:src/Uniform2752Retained{name}.lean"], text=True)


raw = source("ab44c1498", "Arithmetic")
dated = source("ab44c1498", "Dated")
ledger = source("3ebc95883", "FrontBound").split("def rowL :")[1]
rows = {int(r): literal_eval(v) for r, v in re.findall(r"^  \| (\d+) => (\[.*\])$", ledger, re.M)}
assert len(rows) == 20 and all(len(v) == 21 for v in rows.values())
fronts = {int(i): int(v, 16) for i, v in re.findall(r"^def front(\d+) : ℕ := (0x[0-9a-f]+)$", raw, re.M)}
prices = {(int(e), int(j), int(b)): int(i) for e, j, b, i in
          re.findall(r"^def a(\d+)_(\d+)_(\d) : Raw := .*?, front(\d+)⟩$", raw, re.M)}
dates = {}
for e, body in re.findall(r"def datedRow(\d+).*?\n(.*?)\n  0\n", dated, re.S):
    for j, x, y in re.findall(r"if j = (\d+) then \(if b then (0x\w+) else (0x\w+)\)", body):
        for b, v in enumerate((y, x)):
            dates[int(e), int(j), b] = int(v, 16)

endpoints = [1,2,3,4,5,8,13,20,33]
assert set(prices) == {(e,j,b) for e in endpoints for j in range(36) for b in range(2) if not b or j >= 4}
assert len(dates) == 648
for e in endpoints:
    arms = []
    for j in range(36):
        name = f"a{e}_{j}"
        value = name+"_0" if j < 4 else f"(if b then {name}_1 else {name}_0)"
        arms.append(f"if j = {j} then {value} else" if j < 35 else value)
    assert f"def rates{e} (j : ℕ) (b : Bool) : Raw :=\n  " + "\n  ".join(arms) in raw
    assert f"if e = {e} then datedRow{e} j b else" in dated
    assert (f"if e = {e} then rates{e} else" if e != 33 else "else\n  rates33\n") in raw

ids = defaultdict(set)
uses = Counter()
for key, i in prices.items():
    e, j, b = key
    window = range(j + 1, j + 1 + (2 if b else 9))
    r = (31 + max((dates[key] >> (16*s)) % 65536 for s in window)) // 32
    f = min(2, max(0, 5-j))
    if b:
        assert f <= 1
        x = perm(r, 3) << 191
        values = [0, x if f == 0 else 0, x*(2-f), 0, 0, 0, 0]
    else:
        values = rows[r][7*f:7*f+7]
    assert all(0 <= v < 2**225 for v in values)
    assert sum(v << (225*d) for d,v in enumerate(values)) == fronts[i]
    ids[b,r,f].add(i)
    uses[b,r,f] += 1

assert len(ids) == len(fronts) == 59
assert all(len(s) == 1 for s in ids.values()) and set.union(*ids.values()) == fronts.keys()
print("cases",len(prices),"fields",7*len(prices),"max bits",max(v.bit_length() for a in rows.values() for v in a))
for flag in (0,1):
    print("flag",flag,"keys",sum(b == flag for b,r,f in ids),
          "uses",sum(count for (b,r,f),count in uses.items() if b == flag))
print("rowL declaration bytes",len(("def rowL :"+ledger.split("\n\n")[0]+"\n").encode()))
missing = [sum(a[7*f+d] << (225*d) for d in range(7))
           for r,a in rows.items() for f in range(3) if (0,r,f) not in ids]
assert all(0 <= v < 2**225 for a in rows.values() for v in a)
print("additional rows",len(missing),"hex bytes",sum(len(hex(x)) for x in missing))
