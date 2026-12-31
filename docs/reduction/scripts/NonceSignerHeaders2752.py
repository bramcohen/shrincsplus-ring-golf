"""Price documentation and scope edits on a frozen four-root manifest."""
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

# Source screen only. Never regenerate or modify the supplier files.
plain = re.compile(rb"open [A-Za-z][\w.]*([ ]+[A-Za-z][\w.]*)*\n")
opening = re.compile(rb"open ([A-Za-z][\w.]*) (.*\n)")
option = b"set_option autoImplicit false\n"
totals = Counter()
records = []
skip = set(Path(sys.argv[2]).read_text().split()) if len(sys.argv) > 2 else set()
assert skip <= files.keys()
for m, src in sorted(files.items()):
    if m in skip:
        continue
    tally = Counter()
    depth = 0
    ns = []
    last = False
    for line in src.splitlines(True):
        if depth or line.startswith((b"/-", b"--")):
            if depth == 0:
                group = b""
            group += line
            if depth or not line.startswith(b"--"):
                depth += line.count(b"/-") - line.count(b"-/")
            if depth < 0:
                break
            if depth == 0 and (group.startswith(b"--") or group.endswith(b"-/\n")):
                if not re.search(rb"copyright|license|author", group, re.I):
                    tag = "module" if group.startswith(b"/-!") else (
                        "doc" if group.startswith(b"/--") else "other")
                    tally[tag] += len(group)
            last = False
            continue
        if line.startswith(b"namespace "):
            ns.append(line.split()[1].split(b"."))
        elif line.startswith((b"section", b"noncomputable section")):
            ns.append([])
        elif line.startswith(b"end") and ns:
            ns.pop()
        if line == option:
            tally["auto"] += len(line)
        bare = bool(plain.fullmatch(line)) and not line.startswith(b"open scoped ")
        if last and bare:
            tally["join"] += 5
        last = bare
        hit = opening.fullmatch(line)
        if hit and hit[2].startswith(b"(") and hit[2].endswith(b")\n"):
            path = hit[1].split(b".")
            pre = []
            for x,y in zip(sum(ns, []), path[:-1]):
                if x != y:
                    break
                pre.append(x)
            tally["prefix"] += sum(len(x)+1 for x in pre)
    if depth:
        print("excluding", m)
        continue
    if src.count(option) != 1 or src.count(b"set_option autoImplicit") != 1:
        tally["auto"] = 0
    totals.update(tally)
    records.append((m,tally))
for k in sorted(totals):
    costs = sorted((r[k] for _,r in records), reverse=True)
    print(k, totals[k], sum(x > 0 for x in costs), sum(costs[100:]))
