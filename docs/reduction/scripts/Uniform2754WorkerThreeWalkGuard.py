"""Check the 29 seed and 116 cube inequalities for the light walk."""
from math import comb
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeSixPrefix as prefix
from Uniform2754WorkerThreeSixInputs import SRC, T, read
from Uniform2754WorkerThreeSixRank import book

P = 2**500
D = 2**192
N = 28


def seed():
    matches = re.findall(
        r"^  \| (\d+), (true|false) => (0x[0-9a-f]+)$", read(T + "Light"), re.M
    )
    arms = {(int(l), f): int(x, 16) for l, f, x in matches}
    assert len(arms) == len(matches) == 2 * (N + 1)
    for l in range(N + 1):
        assert arms[l, "true"] == 0
        mass = 0
        for flag in ("false", "true"):
            x = arms[l, flag]
            for _ in range(l + 1):
                mass += x % 2**560
                x >>= 560
            assert not x
        assert 16 * mass <= 15 * P
        yield mass


def table(values, zero):
    for i, v in enumerate(values):
        zero = f"(put {i} {v} {zero})"
    return zero


def definitions(name):
    lines = (SRC / (T + name + ".lean")).read_text().splitlines()
    return [s for s in lines if s.startswith("def ")]


def check_rows(u, b):
    """Match the four cube definitions down through their row expressions."""
    key = f"{u}B{b}"
    sheets = [f"Slice{key}Q{l}" for l in range(N + 1)]
    data = table([s + ".sheet" for s in sheets], "(fun _ _ _ => 0)")
    assert definitions("Cube" + key) == ["def data : Cube := " + data]
    flat = b == 1 and u <= 32
    if flat:
        for phase in (0, 2):
            for rows in book(u, b, phase):
                assert all(a == h for _, _, a, h in rows)
    family = "init" if b == 1 else "check"
    for l, name in enumerate(sheets):
        expected = [f"def family := {family} book{u}_{b}_0 book{u}_{b}_2"]
        for n in range(l + 1):
            arg = f"{u} {b} {l} {n}"
            if flat:
                expected.append(f"def v{n} := warmRate {arg} 0")
                expected.append(f"def r{n} : Row := fun _ => v{n}")
            else:
                expected.append(f"def r{n} : Row := warmRow {arg}")
        sheet = table([f"r{n}" for n in range(l + 1)], "(fun _ _ => 0)")
        expected.append("def sheet : Sheet := " + sheet)
        assert definitions(name) == expected, name


def totals(u, b):
    check_rows(u, b)
    for k in range(N + 1):
        total = 0
        for n in range(min(25, N - k) + 1):
            l = k + n
            bound = 0
            for t in range(n + 1):
                slots = prefix.dense(u, b, N, l, n, t)
                if l <= 4:
                    assert slots == prefix.cube(u, b, l, n, t)
                assert slots[l, 1] == 0
                bound += sum(slots.values())
            total += comb(N - k, n) * 4**n * bound
        assert total <= P, (u, b, k)
        yield total


def report(label, values):
    data = list(values)
    assert len(data) == N + 1
    v = max(data)
    upper = (10**9 * v + P - 1) // P
    print(
        f"{label}  {len(data)} cases  max at {data.index(v)}  <= {upper}/10^9",
        flush=True,
    )


def margins():
    assert 2 * 29**2 + 29 < 2**80
    assert 4 * 29**3 < 2**17 and 2 * sum(range(1, 11)) < 2**7
    assert 56**9 < 2**54 and 20 * 2**17 < 2**22
    assert 2**78 + 2**22 + 2 * 29 < 2**80
    assert 15 * (D // 16) + 7 * 2**80 < D
    assert D * (5 * 2016) ** N < 2**1024
    assert (D + 2**78 + 1) * P < 2**1024


if __name__ == "__main__":
    margins()
    report("seed", seed())
    for width, block in ((16, 1), (32, 1), (64, 1), (16, 7)):
        report(f"{width} b{block}", totals(width, block))
