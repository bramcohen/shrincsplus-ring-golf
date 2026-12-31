"""Check the three planning allocations independently of the measurements."""
from collections import defaultdict
from pathlib import Path
import re


def read_rows(name, key, width):
    rows = {}
    data = Path(__file__).with_name(name + "2752.md").read_text()
    if name == "ResourceLedger":
        data = data.split("| Group | Family |", 1)[1].split("\n\n", 1)[0]
    for line in data.splitlines():
        line = line.strip()
        if not line.startswith("|"):
            continue
        fields = [x.strip() for x in re.split(r"(?<!\\)\|", line)[1:]]
        if re.fullmatch(key, fields[0]):
            require(fields[-1] == "" and len(fields) == width + 1,
                    f"wrong width for {fields[0]}")
            if fields[0] in rows:
                raise ValueError(f"duplicate row {fields[0]}")
            rows[fields[0]] = fields[:-1]
    return rows


def require(test, message):
    if not test:
        raise ValueError(message)


def check():
    ledger = read_rows("ResourceLedger", r"G\d+(?:\.\d+)*", 7)
    census = read_rows("StepCensus", r"(?:10\.7|11\.5|12\.5)(?:\.\d+)*", 18)
    allocated = {}
    children = defaultdict(list)
    roots = ("10.7", "11.5", "12.5")
    consumed = set()
    for group, row in ledger.items():
        amounts = tuple(int(x.split()[0]) for x in row[3:6])
        size, time, peak = amounts
        require(size > 0 and size % 1024 == 0 and time > 0 and peak == 10, group)
        allocated[group] = amounts
        suffix = "" if group == "G0" else "." + group[1:]
        if suffix:
            parent = group.rsplit(".", 1)[0] if "." in group else "G0"
            require(parent in ledger, f"unknown parent {parent}")
            children[parent].append(group)
        limits = (f"{size // 1024:,} KiB", f"{time:,} s",
                  "10 GiB per process" if suffix else "2 × 10 GiB")
        for root, limit in zip(roots, limits):
            key = root + suffix
            item = census[key]
            require(item[8] == limit, f"{key} needs {limit}, found {item[8]}")
            require(item[2] == key.rsplit(".", 1)[0], f"{key} wrong parent")
            require(item[14:17] == ["@" + group] * 3, f"{key} wrong charge")
            consumed.add(key)
    for root in roots:
        for sub in (1, 2):
            key = f"{root}.3.1.{sub}"
            require(census[key][8] == f"shared with sibling under {root}.3.1", key)
            require(census[key][14:17] == ["@G3.1"] * 3, f"{key} wrong shared charge")
            require(census[key][2] == root + ".3.1", key)
            consumed.add(key)
    require(consumed == set(census), "unassigned group rows")
    for parent, ids in children.items():
        for axis in (0, 1):
            require(sum(allocated[g][axis] for g in ids) == allocated[parent][axis],
                    f"allocation mismatch {parent} axis {axis}")
    leaves = set(ledger) - set(children)
    sums = tuple(sum(allocated[g][i] for g in leaves) for i in (0, 1))
    require(sums == allocated["G0"][:2] == (28520448, 30600), "root totals")
    require((len(ledger), len(children), len(leaves)) == (193, 14, 179), "tree changed")
    require(32 * 2**20 - sums[0] == 4916 * 1024, "source reserve")
    require(600 * 60 - sums[1] == 5400, "time reserve")
    require(24 - 2 * allocated["G0"][2] == 4, "memory reserve")
    print(f"Checked {len(consumed)} allocation rows in {len(ledger)} groups")
    print(f"{len(leaves)} leaves, {sums[0]} bytes, {sums[1]} seconds, two 10 GiB slots")
    print("Planning targets only. No measurements verified.")


if __name__ == "__main__":
    check()
