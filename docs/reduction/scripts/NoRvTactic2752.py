"""Rewrite old execution commands in source files. See NoRvTactic2752.md."""
import re
import sys
from pathlib import Path

command = re.compile(r"(?m)^shrincs_block[ \t]+(\S+)[ \t]+:=[ \t]+((?:symRun|pathRun) [^\n]+)$")
old = "import Alias29RvTactic\n"

def replace(m):
    name, run = m.groups()
    if not re.search(r" (?:[0-9]+|SymState\.init)$", run) or "--" in run:
        raise ValueError(m.group())
    return (
        f"abbrev {name}.res : Result := eval% (({run}).getD ⟨.init, .c 0, .fuel, 0, 0⟩)\n"
        f"theorem {name} : ({run}) = some {name}.res := Eq.refl (some {name}.res)\n"
        f"#print axioms {name}"
    )

def rewrite(text):
    if old in text:
        imports = "".join(s for s in ("import Alias29RvPath\n", "import Mathlib.Tactic.Eval\n") if s not in text)
        text = text.replace(old, imports)
    result, n = command.subn(replace, text)
    if re.search(r"(?m)^namespace Alias29\.U2752\.Keygen(?:\.|$)", text):
        result = result.replace(".res : Result := eval% ",
            ".res : _root_.ShrincsGolfCandidate.M167_2832.Machine.Rv.Result := eval% ")
    if re.search(r"(?m)^\s*shrincs_block\b", result):
        raise ValueError("unhandled command")
    return result, n

if __name__ == "__main__":
    total = 0
    for arg in sys.argv[1:]:
        path = Path(arg)
        if path.name == "Alias29RvTactic.lean":
            raise ValueError("exclude the retired command module")
        text = path.read_text()
        result, n = rewrite(text)
        if result != text:
            path.write_text(result)
            print(path.stem, n)
        total += n
    print("total", total)
