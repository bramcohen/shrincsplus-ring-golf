"""Measure four-character names after signer bypasses. No source edits."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from subprocess import Popen, PIPE
import sys
import re

manifest = Path(sys.argv[1]).read_bytes()
assert sha256(manifest).hexdigest() == "a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce"
files = {}
with Popen(["git", "cat-file", "--batch"], stdin=PIPE, stdout=PIPE) as p:
    for row in manifest.decode().splitlines():
        role, name, oid, n = row.split()
        if role == "extra":
            continue
        p.stdin.write((oid+"\n").encode())
        p.stdin.flush()
        assert p.stdout.readline().decode().split() == [oid, "blob", n]
        files[name] = p.stdout.read(int(n))
        assert p.stdout.read(1) == b"\n"
    p.stdin.close()
assert len(files) == 2077 and sum(map(len, files.values())) == 11583518

from itertools import product
from string import ascii_letters, digits

skip = set(Path(sys.argv[2]).read_text().split())
assert skip <= files.keys()
names = Counter()
sites = {}
scope = set()
used = set()
reject = set()
decl = re.compile(r"^(?:@\[[^\n]*?\]\s*)?(?:(?:private|noncomputable|protected) )*(?:theorem|lemma|def|abbrev) +(?:[\w']+\.)*([A-Za-z][A-Za-z_0-9]{5,})(?![\w'.])")
component = re.compile(r"[\w']+")
block = re.compile(r"^/-((?:(?!/-|-/).)*?)-/[ \t]*\n", re.S | re.M)
for m, src in files.items():
    s = block.sub("", src.decode())
    used.update(component.findall(s))
    if "/-" in s or "-/" in s:
        continue
    body = Counter()
    printed = set()
    for line in s.splitlines():
        if any(k in line for k in ('"', chr(96), "«")):
            continue
        line = line.split("--")[0].strip()
        if line.startswith("namespace "):
            scope.update(component.findall(line))
        if line.startswith("#print axioms "):
            printed.add(line.split()[-1].split(".")[-1])
        if line.startswith(("import ", "open ", "namespace ", "end ", "set_option ", "attribute ", "#")):
            continue
        hit = decl.match(line)
        if hit:
            name = hit[1]
            names[name] += 1
            sites[name] = m, body, printed
        body.update(component.findall(line))
        reject.update(re.findall(r"(?:[(\[{]|\b(?:fun|intro|let|have|obtain) +)([A-Za-z][\w']{5,})\b", line))

alphabet = ascii_letters + digits
labels = ("y"+"".join(t) for t in product(alphabet, repeat=3))
labels = (x for x in labels if x not in used)
trace = sha256()
cost = Counter()
by = Counter()
for name in sorted(names):
    if name in {"MachineState", "getMem", "getReg", "zeroExtend", "toNat_ofNat",
                "eq_of_toNat_eq", "mod_eq_of_lt", "add_comm", "add_assoc",
                "mem_univ", "sum_congr", "mem_cons", "length_cons", "append_assoc"}:
        continue
    m, body, printed = sites[name]
    if names[name] != 1 or name in scope or name in reject or m in skip:
        continue
    if name in ("submission", "certificate", "candidate", "images2752"):
        continue
    alias = next(labels)
    delta = len(name)-len(alias)
    hits = min(12, body[name])
    report = int(name in printed)
    assert hits >= 1
    cost["declarations"] += delta
    cost["references"] += (hits-1)*delta
    cost["reports"] += report*delta
    cost["names"] += 1
    by[m] += (hits+report)*delta
    trace.update(f"{m}\t{name}\t{alias}\t{hits}\t{report}\n".encode())
print(cost, len(by), sum(by.values()), sum(sorted(by.values(), reverse=True)[250:]))
print(trace.hexdigest())
