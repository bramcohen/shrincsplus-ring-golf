"""Print the proposed source comparisons and conditional retain composition."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import RetainJointPort2752 as joint
import WalkPort2752 as walk

NS = walk.NS + ".Source2752"
U = walk.WIDTHS


def port(name):
    return subprocess.check_output(
        [sys.executable, "-I", "-B", str(HERE/(name+".py")), "--emit"], text=True)


def generated():
    joint.check(None)
    nums = joint.column("numerators")
    caps = joint.column("terminalTicks")
    widths, _ = walk.read_prices()
    ports = [port("WalkPort2752"), port("RetainJointPort2752")]
    imports = sorted(set(re.findall(r"^import \w+$","\n".join(ports),re.M)))
    yield "\n".join(imports)
    for code in ports:
        yield re.sub(r"^import \w+\n","",code,flags=re.M).strip()
    yield f"""namespace {NS}
open Finset
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open WarmCore.Intake.Light (Setup gross eligible)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000"""
    note = (HERE.parent/"RetainSource2752.md").read_text()
    yield note.split("```lean\n",1)[1].split("\n```",1)[0]
    for q in range(3,29):
        t = q-1
        fields = [f"structure Load{q} : Prop where",
                  f"  direct : zRow {t} ≤ (0x{nums[t]:x} : ℚ) / 2^71"]
        if q >= 6:
            assert sum(widths[q]) == caps[t]
            for i,u in enumerate(U):
                fields.append(f"  u{u} : bill cuts{q} {t} {i} ≤ {widths[q][i]}")
        if q >= 20:
            for i,u in enumerate(U):
                for j in range(6):
                    fields.append(f"  u{u}j{j} : guard (setup cuts{q} {t} {i}) {j}")
        yield "\n".join(fields)
    yield "structure Evidence : Prop where\n"+"\n".join(
        f"  q{q} : Load{q}" for q in range(3,29))
    for q in range(6,29):
        t = q-1
        if q >= 20:
            lines = [f"theorem flightInput{q} (h : Load{q}) :",
                     f"    Check grid cuts{q} {t} ∧ ready grid cuts{q} {t} := by",
                     "  apply assemble", "  intro i j", "  fin_cases i <;> fin_cases j"]
            lines += [f"  · exact stageOfGuard h.u{u}j{j}" for u in U for j in range(6)]
            yield "\n".join(lines)
        args = " ".join(f"(receipt h.u{u})" for u in U)
        if q >= 20:
            args += f" (flightInput{q} h)"
        yield (f"theorem paid{q} (h : Load{q}) : joined {t} ≤ tCap {t} :=\n"
               f"  (walk{q} {args}).trans (by decide +kernel)")
    yield ("theorem sourceJoint (h : Evidence) : JointRows :=\n  assembleJointRows\n"+
           "\n".join(f"    (h.q{q}.direct.trans (by decide +kernel))" for q in range(3,29)))
    yield ("theorem sourceWalk (h : Evidence) : WalkRows :=\n  assembleWalkRows\n"+
           "\n".join(f"    (paid{q} h.q{q})" for q in range(6,29)))
    yield f"""theorem retainFromSource (h : Evidence) :
    (∑ i : Fin 26, retainedAt i) ≤ 102328/100 + 123/1000 :=
  retainOfRows (sourceJoint h) (sourceWalk h)

end
end {NS}"""


def audit(code):
    head,body = code.split("namespace "+NS,1)
    assert len(re.findall(r"^import ",head,re.M)) == 6
    assert not re.search(r"^import ",head[head.index("namespace "):],re.M)
    assert "finalTicket grid gridUnit" in head and "binding grid (Event.width i)" in head
    assert "accountRate (lanes shelf (2^500))" in head
    assert "Temperature.joint sharedRaw.expand" in head
    widths, _ = walk.read_prices()
    numerators = joint.column("numerators")
    direct = re.findall(r"direct : zRow (\d+) ≤ \((0x\w+) : ℚ\) / 2\^71",body)
    assert [(int(t),int(n,16)) for t,n in direct] == list(enumerate(numerators))[2:]
    assert body.count(" : bill cuts") == 69 and body.count(" : guard (setup ") == 162
    assert body.count("stageOfGuard h.") == 162 and body.count("(receipt h.") == 69
    for q in range(3,29):
        assert body.count(f"h.q{q}.direct.trans ") == 1
        if q < 6:
            continue
        assert f"(paid{q} h.q{q})" in body
        assert f"def cuts{q} : Thresholds" in head
        for i,amount in enumerate(widths[q]):
            assert f"bill cuts{q} {q-1} {i} ≤ {amount}\n" in body
            if q >= 20:
                for j in range(6):
                    assert f"guard (setup cuts{q} {q-1} {i}) {j}\n" in body
    assert sum(18*(q+1) for q in range(20,29)) == 4050


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    module = "\n\n".join(generated())
    audit(module)
    if args.emit:
        print(module)
    else:
        print("26 direct, 69 width, 162 stage pairs (4050 storage comparisons)")
