"""Check the audited module list against the green integration revision."""
from functools import cache
from pathlib import Path
import re
import subprocess
import tomllib

NOTE = Path(__file__).resolve().parents[1] / "ReaderCoordinatesBuild2752.md"
AUDIT = "e10d6bbd35f734f994aa23237de42f044e8fbfa6"
GREEN = "b6038e04b2c2a02635f14371ad4f46d2eba50730"


@cache
def read(rev, path):
    return subprocess.check_output(["git", "show", f"{rev}:{path}"], cwd=NOTE.parent,
                                   text=True)


def kind(rev, module, name):
    text = read(rev, f"src/{module}.lean")
    hits = re.findall(rf"^(theorem|def) {re.escape(name)}\b", text, re.MULTILINE)
    if len(hits) != 1:
        raise ValueError(f"{rev} {module}.{name} found {len(hits)} declarations")
    return hits[0]


units = set()
modules = set()
lake = tomllib.loads(read(GREEN, "lakefile.toml"))
lib, = (x for x in lake["lean_lib"] if x["name"] == "Uniform2754")
count = 0
for line in NOTE.read_text().splitlines():
    if not line.startswith("| R."):
        continue
    _, unit, entries, _ = line.split("|")
    unit = unit.strip()
    if unit in units or not entries.strip():
        raise ValueError(unit)
    units.add(unit)
    for entry in entries.split():
        module, name = entry.strip("`").split(".")
        if kind(AUDIT, module, name) != kind(GREEN, module, name):
            raise ValueError(entry)
        if lib["globs"].count(module) != 1:
            raise ValueError(module)
        modules.add(module)
        count += 1

expected = {f"R.13.2.2.u{i}" for i in range(1, 8)} | {f"R.14.1.u{i}" for i in range(1, 7)}
if units != expected:
    raise ValueError(units ^ expected)
print("units", len(units), "registered modules", len(modules), "declarations", count)
