"""Recompute all root mask tables independently, then pack their columns."""
from hashlib import sha256
import re
import subprocess

assert __debug__


def read(m):
    return subprocess.check_output(["git","show","315d20a4c:src/"+m+".lean"],text=True)


weights = list(map(int,re.search(r"def wt14 : List Nat := \[([\d,]+)\]",read("Match_CodeWBase"))[1].split(",")))
words = [(x,y,19-x-y) for x in range(10) for y in range(13) if x+y<=19]
assert len(words)==len(weights)==127 and sum(weights)==255
source = read("RootGuardCertTables")
new = """def unpackCol (z : Nat) : List (ℕ × ℕ) :=
  (wt14.zip (List.range 127)).map fun p => (p.1,(z >>> (10*p.2))%1024)
"""
old = ""
for i in range(1,8):
    def choose(p,q,r):
        return ((not i&1 or p) and (not i&2 or q) and (not i&4 or r))

    vals = [sum(w*(choose(x>a,y>b,z>c)+choose(x>a,False,z!=0 or b!=12)+2*choose(False,True,True))
                for (a,b,c),w in zip(words,weights,strict=True)) for x,y,z in words]
    assert max(vals)<=1020
    packed = sum(v<<(10*j) for j,v in enumerate(vals))
    assert (packed==0)==(i==7)
    rows = [(w,(packed>>(10*j))%1024) for j,w in enumerate(weights)]
    line = f"def c{i} : List (ℕ × ℕ) := {rows}\n"
    assert line in source
    old += line
    new += f"def c{i} := unpackCol {packed:#x}\n"
print(len(old.encode()),len(new.encode()),sha256(new.encode()).hexdigest())
