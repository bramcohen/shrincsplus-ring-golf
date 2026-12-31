"""Read both tables out of the port and compare exact integers with the replay."""
import argparse
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeWalkSum import read_prices
from RetainJoint2752 import Z

NOTE = (HERE.parent/"RetainJointPort2752.md").read_text()
CODE = "\n\n".join(re.findall(r"```lean\n(.*?)\n```", NOTE, re.S))


def column(name):
    literal = CODE.split(f"def {name} : List ℕ :=", 1)[1].split("]", 1)[0].split("[", 1)[1]
    result = [int(x.strip(), 0) for x in literal.split(",")]
    assert len(result) == 28 and result[:2] == [0,0] and min(result[2:]) > 0
    return result


def scaled(text):
    # C++ hexfloat can drop trailing zero digits, or the whole fraction.
    match = re.fullmatch(r"0x1(?:\.([0-9a-f]{1,13}))?p([+-]\d+)", text)
    assert match, text
    frac = match[1] or ""
    shift = 71+int(match[2])-4*len(frac)
    assert shift >= 0
    return int("1"+frac, 16) << shift


def check(upper):
    a,b = column("numerators"),column("terminalTicks")
    assert sum(a) == 2167998244393443554838009
    assert sum(a)*10**6 <= 918182972*2**71
    assert [(v*10**9+2**71-1)//2**71 for v in a] == list(Z)
    if upper is not None:
        rows = upper.read_text().splitlines()
        assert len(rows) == 26
        for q,row in enumerate(rows,3):
            load, first, _, _, _ = row.split()
            assert int(load) == q and scaled(first) == a[q-1], q
    widths, _ = read_prices()
    assert b[2:5] == [350957700,54626071,976935797]
    assert b[5:] == [sum(widths[q]) for q in range(6,29)]
    assert sum(b) == 105096406426
    assert 918182972*1000 + sum(b) <= 102328*10**7
    for module in re.findall(r"^import (\w+)$", CODE, re.M):
        assert (HERE.parents[2]/"src"/(module+".lean")).is_file()


def dispatch(name, start, row, cap):
    print(f"theorem assemble{name}")
    for q in range(start,29):
        print(f"    (q{q} : {row} {q-1} ≤ {cap} {q-1})")
    print(f"    : {name} := by")
    print("  rintro ⟨n, hn⟩ lo")
    print(f"  change {start} ≤ n+1 at lo")
    print(f"  have low : {start-1} ≤ n := by omega")
    print("  interval_cases n")
    for q in range(start,29):
        print(f"  · exact q{q}")
    print()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--upper", type=Path)
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    check(args.upper)
    if args.emit:
        before, after = CODE.split("theorem directOfRows",1)
        print(before)
        dispatch("JointRows",3,"zRow","zCap")
        dispatch("WalkRows",6,"joined","tCap")
        print("theorem directOfRows"+after)
    else:
        print("Dyadic and terminal tables checked, 26 direct and 23 Walk inputs")
        if args.upper is not None:
            print("All 26 replay endpoints match exactly")
