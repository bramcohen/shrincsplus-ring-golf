"""Match the six weighted large-load sums to security_inputs_bands."""
import argparse
import re
import subprocess
import sys
from fractions import Fraction as Q
from math import ceil
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2] / "src"
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeDeepFull as full
import deep_final_tables

T = 2**20


def source(name):
    return (SRC / (name + ".lean")).read_text()


def rows(name, pattern):
    text = (HERE.parent / (name + ".md")).read_text()
    # Strip thousands separators but retain interval delimiters.
    return re.findall(pattern, re.sub(r"(?<=\d),(?=\d{3}\b)", "", text), re.M)


def weights():
    # Expand the factors of npos * common * unitCap separately.
    wave = source("Alias29ContactsWaveCases")
    cuts = tuple(map(int, re.search(
        r"def edgeCut .*?if k=0 then (\d+) else if k=1 then (\d+) else (\d+)", wave
    ).groups()))
    assert cuts == (69, 73, 74)
    bank = source("Alias29Pooled")
    params = source("Short2755")

    def scalar(key):
        return int(re.search(rf"^def {key} : Nat := (\d+)$", params, re.M)[1])

    def ends(key):
        m = re.search(rf"^def {key} : Nat → Nat .*?1 => (\d+).*?_ => (\d+)$", params, re.M)
        return tuple(map(int, m.groups()))

    a, b = ends("deep")
    c, d = ends("N")
    z1, z3 = 5*a + 6*(c-a), 5*b + 6*(d-b)
    zm = 2**18*z1*z3 - (36*614407 + 512*36*82 + 512*z1*6*2)
    base = scalar("O1") * scalar("O3") * 255**3
    q2 = 2**scalar("W2") // 255**6
    acc = Q(2**scalar("RAW") * base * 255**12 * q2 * scalar("K_MSG"), 2**256)
    nums = re.search(
        r"if t = 0 then (\d+) else if t = 1 then (\d+) else (\d+)\)/(\d+)",
        source("Alias29Distinct"),
    ).groups()
    result = {}
    for k, end in enumerate(cuts):
        npos = 2**18 * (a*b, a*(d-b) + b*(c-a), (c-a)*(d-b))[k]
        cap = acc * 2**127 * Q(int(nums[k]), int(nums[3])*zm)
        pool = list(map(int, re.search(rf"if k = {k} then \[([0-9, ]+)\]", bank)[1].split(",")))
        for i in range(98):
            n = i + 1
            if 28 < n < end:
                result[16 << k, n] = T * 10**6 * npos * Q(pool[n], 2**200) * cap
    assert result == full.early.weights() and min(result.values()) > 0
    return result


def limits(name):
    theorem = "hH1_of_inputs" if name.endswith("HeavyBillParts") else "security_inputs_bands"
    text = source(name).split("theorem " + theorem, 1)[1]
    gates = re.findall(r"\(h(?:16|32|64) : sweepSum Rp ([012]) ≤ (\d+)\)", text)
    assert [k for k, _ in gates] == ["0", "1", "2"]
    out = [int(n) for _, n in gates]
    for key, dates in zip(("rest", "hm", "hf"), ("range 26", "Ico 26 36", "Ico 36 44")):
        part = text.split(f"({key} : ∑ k : Fin 3,", 1)[1]
        body, n = re.match(r"(.*?)≤ (\d+)\)", part, re.S).groups()
        assert "∑ i ∈ range 98" in body and "live k i ∧ i + 1 < 46" in body
        assert "2^20 * 10^6 * weightW k (i+1)" in body and f"∑ j ∈ {dates}" in body
        assert ("∧ A k" in body) == (key != "hf")
        out.append(int(n))
    return out


def published(w):
    low = {key: v for key, v in w.items() if key[1] < 46}
    assert len(low) == 51
    sweep = []
    high = set()
    for fields in rows("DeepSweep", r"^\| (16|32|64) \| 46…(\d+) \| (\d+) \|$"):
        u, last, value = map(int, fields)
        assert u == 16 << len(sweep)
        high.update((u, n) for n in range(46, last+1))
        sweep.append(value)
    assert len(high) == 78 and high == w.keys() - low.keys()
    assert sum(sweep) == 5_284_316

    # Replace one bracket using the lower end of the old quote and
    # upper ends of the new quotes. All three are in ticks.
    brackets = rows("Uniform2754WorkerThreeDeepFull",
                    r"^\| \((\d,\d)\] \| \[([\d.]+), ([\d.]+)\] \| \[([\d.]+), ([\d.]+)\] \|$")
    assert [r[0] for r in brackets] == ["3,5", "3,4", "4,5"]
    gains = []
    for i in (1, 3):
        old, left, right = [(Q(r[i]), Q(r[i+1])) for r in brackets]
        assert all(0 <= b-a <= Q(1, 10**6) for a, b in (old, left, right))
        gains.append((old[0] - left[1] - right[1]) // 1)
    assert gains == [1_518_252, 29_459]
    full.check_contacts()
    spill = full.middle_spill(low)
    assert spill == 21_242
    originals = rows("Uniform2754WorkerThreeLarge",
                     r"^\| 29…45 \| (?:0…25|26…35) \| [^|]+ \| (\d+) \|$")
    assert tuple(map(int, originals)) == full.ORIGINAL
    rest, middle = (x-y for x, y in zip(full.ORIGINAL, gains, strict=True))
    middle += spill

    late = [tuple(map(int, row)) for row in rows(
        "DeepFinal", r"^\| (3[6-9]|4[0-3]) \| (\d+) \| (\d+) \|$"
    )]
    assert [j for j, _, _ in late] == list(range(36, 44))
    guard = sum(g for _, g, _ in late)
    extra = sum(x for _, _, x in late)
    assert (guard, extra) == (114_961_731, 205)
    return sweep + [rest, middle, guard + extra]


def check_sweep(output, ticks):
    terms = {}
    for u, q, value in re.findall(r"^(16|32|64) (\d+) (\d+)$", output, re.M):
        key = int(u), int(q)
        assert key not in terms
        terms[key] = int(value)
    assert terms.keys() == {(u, q) for u, q in weights() if q >= 46}
    for k in range(3):
        assert sum(v for (u, _), v in terms.items() if u == 16 << k) == ticks[k]
    assert "Brackets 624 equal tick ceilings 78" in output


def verify(ticks, logs):
    commands = (
        ("deep_sweep_forward", []),
        ("Uniform2754WorkerThreeDeepFull", ["--full"]),
        ("deep_final", []),
    )
    for i, (script, args) in enumerate(commands):
        if logs:
            print("Checking", logs[i])
            output = logs[i].read_text()
        else:
            print("Running", script, flush=True)
            output = subprocess.check_output(
                [sys.executable, "-IBu", str(HERE / (script + ".py")), *args], text=True
            )
        if script == "deep_sweep_forward":
            check_sweep(output, ticks)
        elif script == "Uniform2754WorkerThreeDeepFull":
            rows = re.findall(r"^through (\d+) (\d+) (\d+) (\d+)$", output, re.M)
            assert [(int(u), int(q)) for u, q, _, _ in rows] == sorted(
                pair for pair in weights() if pair[1] < 46
            )
            assert tuple(map(int, rows[-1][2:])) == full.ORIGINAL
            assert f"rest and hm {ticks[3]} {ticks[4]} room" in output
        else:
            assert output.strip().endswith(f"{ticks[5]} 816 205")
            assert [int(q) for q in re.findall(r"^(\d+) \d+$", output, re.M)] == list(range(29, 46))
        print(output.strip().splitlines()[-1], flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--full", action="store_true")
    mode.add_argument("--logs", nargs=3, type=Path, metavar=("SWEEP", "BASELINE", "FINAL"))
    args = parser.parse_args()
    bounds = limits("Uniform2752SecurityInputsBands")
    assert bounds == limits("Uniform2752HeavyBillParts")
    w = weights()
    ticks = published(w)
    deep_final_tables.check()
    if args.full or args.logs:
        verify(ticks, args.logs)
    else:
        print("Using published sweep, baseline, bracket and final rows")
    for name, x, y in zip(("h16", "h32", "h64", "rest", "hm", "hf"), ticks, bounds, strict=True):
        print(name, x, y, y-x)
        assert 0 <= x <= y
    assert sum(bounds) + 303_597 == 520_025_277
    assert sum(ticks) == 518_498_808
    h1 = Q(109*4002, 4379) + Q(sum(ticks), T)
    assert h1 <= Q(594_094_891, 10**6) <= Q(71358, 100)
    print("direct ticks", sum(ticks), "H1 millionths of a micro-unit", ceil(10**6*h1))


if __name__ == "__main__":
    main()
