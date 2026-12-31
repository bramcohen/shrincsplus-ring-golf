"""Check which MEval equalities follow by cancellation of a missing coordinate."""
from collections import Counter
from hashlib import sha256
import re
import subprocess

assert __debug__
rev = "315d20a4c"


def source(module):
    return subprocess.check_output(["git","show",f"{rev}:src/{module}.lean"],text=True)


def supports(defs):
    parts = {}
    for name,body in re.findall(r"def (mark[ABC]_\d+) .*?:=\n(.*?)\n\n",defs,re.S):
        masks = set()
        for line in body.splitlines():
            line = line.strip()
            if line == "let n := cap b+1" or re.fullmatch(r"0\)*",line):
                continue
            assert re.fullmatch(
                r"(?:\(if n ≤ [xyzw] then )?cnt b (?:[nxyzw] ){4}\* "
                r"\(\d+ \* v\^\d+\)(?: else 0\))? \+ \(",line),line
            masks.add(frozenset(re.findall(r"\b[xyzw]\b",line)))
        parts[name] = masks
    assert len(parts) == 44
    return parts


parts = supports(source("Alias29MarkRows"))
files = subprocess.check_output(["git","ls-tree","--name-only",rev+":src"],text=True)
excluded = set()
rows = Counter()
modules = Counter()
digest = sha256()
for module in re.findall(r"^(Alias29MEval\d+)\.lean$",files,re.M):
    text = source(module)
    cases = re.findall(r"markValue (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) base = \((0x[0-9a-f]+):Int\)",text)
    assert cases and len(cases) == text.count("markValue")
    eliminated = 0
    for b,s,d,k,a,c,literal in cases:
        masks = {frozenset()}
        used = set()
        for e,name in zip([k,a,c],["markC_"+d,"markA_"+s+d,"markB_"+s+d],strict=True):
            for _ in range(int(e)):
                masks = {u|v for u in masks for v in parts[name]}
                used.update(*parts[name])
        killed = frozenset("xyzw") not in masks
        assert killed == (int(literal,16) == 0)
        rows["absent" if len(used)<4 else "split" if killed else "keep"] += 1
        if killed:
            excluded.add(tuple(map(int,(b,s,d,k,a,c))))
            rows["terms"] += (8 if b=="1" else 10 if b=="2" else 9)**4
            assert b in {"1","2","8"}
            eliminated += 1
            digest.update(f"{module} {b} {s} {d} {k} {a} {c}\n".encode())
    modules["all" if eliminated==len(cases) else "some" if eliminated else "none"] += 1
print(rows,modules,digest.hexdigest())
