"""Check the original-module controls against frozen bodies and process prices."""
import csv
import hashlib
import subprocess
import sys
from decimal import Decimal as D
from pathlib import Path

price, times = map(Path, sys.argv[1:])
if hashlib.sha256(price.read_bytes()).hexdigest() != "5a3c927db7191254ceca5b449a6549055080c64491bcdd484d8229f4eb97be46":
    raise ValueError("unexpected FullScope price file")
prices = {m: (blob, D(t)) for m, blob, _, t in map(str.split, price.read_text().splitlines())}
rows = list(csv.DictReader(times.open(), delimiter="\t"))

def git(*args):
    return subprocess.check_output(["git", *args])

seen = set()
for job, rev, suffix, count in (
    ("P-20261231T060136-primary-orig003", "e6ad88d472fca62d7e73fd7456cfba3821a1605c", b"-- probe orig003 1231\n", 17),
    ("P-20261231T052542-primary-untimed40b", "70f8e96eeb6d6542909067fb0aadc9d1126f0855", b"\n-- probe untimed40 1231\n", 40),
):
    paths = git("diff", "--name-only", rev+"^", rev, "--", "src").decode().splitlines()
    members = {Path(path).stem: path for path in paths}
    target = {r["module"]: r for r in rows if r["job"] == job and r["role"] == "target"}
    if len(members) != count or not target.keys() <= members.keys():
        raise ValueError(job)
    print(job, count, "repeated", sorted(seen.intersection(members)))
    seen.update(members)
    body = sum(prices[m][1] for m in members)
    print("predictedBody", body, "predictedCPU", body+D("9.4")*count)
    actual = []
    for m, path in members.items():
        blob, est = prices[m]
        data = git("show", rev+":"+path)
        expected = git("cat-file", "blob", blob)
        if expected + suffix != data:
            raise ValueError(m)
        if m not in target or target[m]["status"] != "timed":
            continue
        row = target[m]
        if row["sha256"] != hashlib.sha256(data).hexdigest():
            raise ValueError(m)
        u, s = D(row["user"]), D(row["sys"])
        clipped = max(u-3, 0)+max(s-D("6.4"), 0)
        actual.append((clipped, u+s))
        print(m, "estimatedBody", est, "clipped", clipped, "CPU", u+s, "deltaCPU", u+s-est-D("9.4"))
    print("timed", len(actual))
    if len(actual) == count:
        clipped, cpu = map(sum, zip(*actual))
        print("clipped", clipped, "CPU", cpu, "deltaBody", clipped-body, "deltaCPU", cpu-body-D("9.4")*count)
print("distinct", len(seen))
