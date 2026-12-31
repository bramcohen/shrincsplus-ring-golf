"""Design ceilings for unwritten reduction rows, with no linked credit."""
from pathlib import Path
import re
ceilings = {1: 96000, 2: 24000, 4: 222000, 5: 145000, 9: 65000}
rows = {}
for line in (Path(__file__).parents[1] / "StepCensus2752.md").read_text().splitlines():
    r = line.strip("| ").split(" | ")
    if len(r) < 8 or r[3] != "4":
        continue
    m = re.search(r" · FS (\S+) (\d+) B /", r[7])
    if m and not m[1].startswith("Z") and int(r[0].split(".")[0]) in ceilings:
        assert r[0] not in rows
        rows[r[0]] = int(m[2])
for k, cap in ceilings.items():
    group = [b for i, b in rows.items() if i.split(".")[0] == str(k)]
    print(k, len(group), sum(group), cap, sum(group) - cap)
assert len(rows) == 1310 and sum(rows.values()) == 1246076
delta = sum(rows.values()) - sum(ceilings.values())
print("total", len(rows), sum(rows.values()), sum(ceilings.values()), delta)
print("scenario", 40107477 - delta, 40107477 - delta - 2**25)
