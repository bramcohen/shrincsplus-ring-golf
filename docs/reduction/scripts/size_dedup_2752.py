"""Simulate removing the identical R4 wrapper, rewriting imports in memory."""
from pathlib import Path
import sys

stage = Path(sys.argv[1])
old = "Uniform2754FinalPostedLong"
new = "Uniform2754FinalFixedRow"
files = {str(p.relative_to(stage)): p.read_bytes() for p in stage.rglob("*.lean")}
before = sum(map(len, files.values()))
assert files[old + ".lean"] == files[new + ".lean"]
del files[old + ".lean"]
count = 0
for path, data in files.items():
    marker = ("import " + old + "\n").encode()
    count += data.count(marker)
    data = data.replace(marker, ("import " + new + "\n").encode())
    assert old.encode() not in data, path
    files[path] = data
print(before, len(files), count, before - sum(map(len, files.values())))
