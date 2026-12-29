"""Bound the lower-path control flow until each reveal entry."""
import runpy
from pathlib import Path


def check(src):
    here = Path(__file__).resolve().parent
    read = runpy.run_path(str(here / "SignLogBootTop2752.py"))["code"]
    direct = runpy.run_path(str(here / "SignLogReveal2752.py"))["direct"]
    old, new = (read((src / name).read_text())
                for name in ("SignImage2752.lean", "SignLogImage2752.lean"))
    paths = [(0x1c9c, 0x1d68), (0x1e24, 0x1f0c), (0x1f88, 0x2054)]
    body = {p for a,b in paths for p in range(a,b,4)}
    exits = {b for a,b in paths}
    divide = set(range(0x151c, 0x1564, 4))
    returns = []
    for p in body | divide:
        j = (p - 0x1000)//4
        x = old[j]
        assert new[j] == x
        op, rd = x & 127, x >> 7 & 31
        if op == 0x67:
            assert p in divide and x == 0x8067
        elif op == 0x6f and rd == 1:
            assert direct(p,x) == [0x151c] and p+4 in body
            returns.append(p+4)
        else:
            assert (rd != 1 or op in [0x23,0x63]) and op != 0x73
            for q in direct(p,x):
                assert q in body or q in exits or (p in divide and q in divide)
    assert len(returns) == 6
    for a,b in paths:
        for delta in (20,16,8):
            j = (a - delta - 4096)//4
            assert old[j] == new[j]
        assert direct(a-16,old[(a-16-4096)//4])[0] == a-8
        assert direct(a-8,old[(a-8-4096)//4])[0] == a
    print(len(body), "path words,", len(divide), "divider words, returns", sorted(map(hex,returns)))


if __name__ == "__main__":
    check(Path(__file__).resolve().parents[3] / "src")
