"""Compare merged pilot targets to frozen FullScope process estimates."""
import csv
import hashlib
import sys
from decimal import Decimal as D
from pathlib import Path

plan, price, times = map(Path, sys.argv[1:])
for file, digest in (
    (plan, "2ee62543f95207bcb1afd7a3072aaba83ce05fc2d78730e775d334b31ff0ec24"),
    (price, "5a3c927db7191254ceca5b449a6549055080c64491bcdd484d8229f4eb97be46"),
):
    if hashlib.sha256(file.read_bytes()).hexdigest() != digest:
        raise ValueError(file.name)
prices = {}
for line in price.read_text().splitlines():
    name, blob, group, body = line.split()
    if name in prices:
        raise ValueError(name)
    prices[name] = D(body)
plans = {r[0]: r[6].split() for r in csv.reader(plan.open(), delimiter="\t") if r}
rows = list(csv.DictReader(times.open(), delimiter="\t"))
seen = set()
totals = [D(0)] * 6
print("bundle count predictedBody clippedBody bodyDelta predictedCPU CPU cpuDelta")
for key, n in (("B003", 17), ("B032", 40), ("B009", 72)):
    members = plans[key]
    if len(set(members)) != n or len(members) != n or seen.intersection(members):
        raise ValueError(key)
    seen.update(members)
    row, = [r for r in rows if r["job"] == "P-20261231T042812-primary-pilot" + key
            and r["module"] == "WholePilot" + key and r["status"] == "timed"]
    u, s = D(row["user"]), D(row["sys"])
    est = sum(prices[m] for m in members)
    clip = max(u - 3, 0) + max(s - D("6.4"), 0)
    gross = est + D("9.4")
    values = [est, clip, clip-est, gross, u+s, u+s-gross]
    totals = [a+b for a, b in zip(totals, values)]
    print(key, n, *(f"{v:.2f}" for v in values))
print("Total", len(seen), *(f"{v:.2f}" for v in totals))
