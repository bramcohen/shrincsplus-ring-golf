"""Assemble both wider load-six stages, following the width-16 stage proofs."""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainWideStarts62752 import head


def combined(u, b):
    deps = [f"RetainWideBand{u}_{b}{c}62752" for c in range(7)]
    deps.append("RetainSevenBands2752")
    if b < 6:
        deps.append(f"RetainWideData{u}_{b+1}62752")
    expr = " ++ ".join(f"targets{b}_{c}" for c in range(7))
    s = head(u, deps) + f"def checked{b} : Batch Output :=\n  {expr}\n\n"
    if b < 6:
        n = b+1
        chain = f"encoded{n}_6"
        for c in reversed(range(6)):
            chain = f"(encoded{n}_{c}.append {chain})"
        s += f"theorem encoded{n} : Encodes {u} {n} 6 checked{b} inputs{n} :=\n  {chain}\n\n"
    return s + f"end RetainPacked2752.Width{u}Q6\n"


def stages(u):
    src = Path(__file__).resolve().parents[3] / 'src'
    def template(name):
        return (src / f'Retain{name}Proof62752.lean').read_text()
    s = ''.join(f"import RetainWideCombined{u}_{b}62752\n" for b in range(2, 7))
    s += "import RetainColumnBandsProof2752\nimport RetainCondenseProof2752\nimport RetainColumnPartsProof2752\n\n"
    intro = template("SecondJoin")
    s += intro[intro.index("namespace "):intro.index("theorem stage2")]
    for name in ("SecondJoin", "ThirdJoin", "FourthJoin", "FifthJoin", "SixthJoin", "FinalBatch"):
        t = template(name)
        s += t[t.index("theorem "):t.index("end Sweep")]
    s += intro[intro.index("end Sweep"):]
    s = s.replace("namespace Sweep", f"namespace Sweep.Wide{u}").replace("end Sweep", f"end Sweep.Wide{u}")
    s = s.replace("RetainPacked2752.Check6", f"RetainPacked2752.Width{u}Q6")
    s = re.sub(r'\bs6\b', 'config6', s).replace(' F 16 ', f' F {u} ')
    s = re.sub(r'targets(\d)_eq', r'targets2_\1_eq', s)
    return s.replace("secondInputs", "inputs2").replace("secondRest_eq", "rest2_eq")


if __name__ == "__main__":
    width, step = map(int, sys.argv[1:])
    assert width in (32, 64) and 2 <= step <= 7
    print(combined(width, step) if step <= 6 else stages(width), end="")
