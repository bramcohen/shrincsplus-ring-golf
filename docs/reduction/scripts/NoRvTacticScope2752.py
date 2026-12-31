"""Compare every S goal with the original command and regenerated Lean source."""
import csv
import hashlib
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

goals = Path(sys.argv[1])
if hashlib.sha256(goals.read_bytes()).hexdigest() != "561d16af11a8c236069a500ff7fa3620b1036e4111dfaf5546048671c96880d6":
    raise ValueError("unexpected alias-goals table")
base = "7eb47ddebe0ef098ff0499388ae765d7e6012c25"
new = sys.argv[2] if len(sys.argv)>2 else "17a7637b3f86ed378bbd97687202fb3b5bcf5a8f"
groups = defaultdict(list)
for m, cohort, blob, line, name, run, goal in csv.reader(goals.open(), delimiter="\t"):
    if cohort == "S":
        groups[m].append((blob, int(line), name, run, goal))

def read(rev):
    return subprocess.check_output(["git", "show", rev]).decode()

delta = 0
count = 0
for module, rows in sorted(groups.items()):
    path = ":src/" + module + ".lean"
    orig = read(base+path)
    result = read(new+path)
    frozen = read(rows[0][0])
    seen = set()
    before = result
    for blob, line, name, run, goal in rows:
        source = frozen.splitlines()[line-1]
        if (blob != rows[0][0] or line in seen or
            not re.fullmatch(r"shrincs_block +"+re.escape(name)+r" +:= +"+re.escape(run), source)
            or goal != f"({run}) = some {name}.res"):
            raise ValueError((module,line))
        seen.add(line)
        triple = (f"abbrev {name}.res : Result := eval% (({run}).getD ⟨.init, .c 0, .fuel, 0, 0⟩)\n"
                  f"theorem {name} : {goal} := Eq.refl (some {name}.res)\n#print axioms {name}\n")
        if before.count(triple) != 1:
            raise ValueError((module,name))
        before = before.replace(triple, source+"\n", 1)
    before = before.replace("import Alias29RvPath\nimport Mathlib.Tactic.Eval\n", "import Alias29RvTactic\n")
    if before != orig:
        raise ValueError("unexplained edit in "+module)
    size = len(result.encode())-len(orig.encode())
    delta += size
    count += len(rows)
    print(module, len(rows), size, "exact" if orig==frozen else "revision", hashlib.sha256(result.encode()).hexdigest())
if len(groups)!=125 or count!=540:
    raise ValueError("incomplete S coverage")
print("Total",len(groups),count,delta)
