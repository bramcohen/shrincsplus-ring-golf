"""Compare the least shared integer upper bounds to the three Alias29Pooled rows."""
from ast import literal_eval
from hashlib import sha256
from math import factorial
import re
import subprocess

assert __debug__


def src(name):
    return subprocess.check_output(["git","show",f"cae8a714ff:src/{name}.lean"],text=True)


z1 = 5*960+6*(992-960)
z3 = 5*312+6*(412-312)
z = (1<<18)*z1*z3
den = [29*z,29*(z-36*614407-512*36*82-512*z1*6*2)]
entries = [(int(cap),literal_eval(values)) for cap,values in
           re.findall(r"if w.cap = (\d+) then (\[.*?\])",src("Alias29Weights"))]
pooled = src("Alias29Pooled")
scales = list(map(int,re.findall(r"refine ⟨(\d+), by decide",pooled)))
assert len(entries)==len(scales)==9


def up(x,y):
    return (x+y-1)//y


def bound(k,j,ticket,cap,values,a):
    n = (1<<40)+cap
    upper = max(up((n*ticket)**j*values[2*k+y],factorial(j)*den[y]**j) for y in (0,1))
    return up((upper<<40)*1000000,a*(1000 if j<=28 else a))


banks = []
for k,ticket in enumerate((745,820,828)):
    row = [0]
    for j in range(1,99):
        row.append(max(bound(k,j,ticket,cap,values,a) for (cap,values),a in zip(entries,scales,strict=True)))
    row[1:29] = [up(x,1<<80)<<80 for x in row[1:29]]
    banks.append(row)
    old = literal_eval(re.search(rf"if k = {k} then (\[.*?\])",pooled)[1])
    assert row==old
body = "".join(f"  if k = {k} then {row} else\n" for k,row in enumerate(banks))
assert body in pooled
print(len(body.encode()),sha256(body.encode()).hexdigest())
