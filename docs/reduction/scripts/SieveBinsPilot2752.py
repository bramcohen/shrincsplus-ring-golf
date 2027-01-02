"""Replay the RL-25 source and coverage checks described in InteriorBandSievePilot2752."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[3]
PREFIX = "Uniform2752InteriorBandSieveBins"
PAIRS = list(product(range(3), range(3)))


def source(suffix, revision=None):
    path = f"src/{PREFIX}{suffix}.lean"
    if revision is None and (ROOT / path).is_file():
        return (ROOT / path).read_text()
    return subprocess.check_output(
        ["git", "show", f"{revision or 'HEAD'}:{path}"], cwd=ROOT, text=True
    )


def statement(i, text):
    header, = re.findall(r"^theorem rows_good .*?(?= :=)", text, re.M)
    assert header == f"theorem rows_good : good {i} rows"
    assert f"namespace {PREFIX}Data{i}\n" in text
    return header


def check_main():
    tab = source("Tab")
    assert "(List.range 34).all fun M => (M / 12 != part) || (List.range 21).all" in tab
    for i in range(34):
        text = source(f"Data{i}")
        statement(i, text)
        checks = re.findall(r"^theorem good(\d)(\d) : goodE (\d+) rows (\d) (\d)"
                            r" = true := by decide \+kernel$", text, re.M)
        assert [tuple(map(int, row)) for row in checks] == [
            (eta, part, i, eta, part) for eta, part in PAIRS
        ]
    print("main: 34 exports, 306 checked goodE statements")


def check_rectangles():
    # Count each cell independently, including the partial final size block.
    blocks = list(product(range(3), range(12), range(3)))
    covered = Counter((eta, 3 * m + j, 7 * c + k)
                      for eta, m, c in blocks
                      for j in range(3) if 3 * m + j < 34
                      for k in range(7))
    reference = Counter((eta, size, col) for eta, part in PAIRS
                        for size in range(34) if size // 12 == part
                        for col in range(21))
    assert covered == reference == Counter(product(range(3), range(34), range(21)))
    print(f"Data5: {len(blocks)} rectangles cover {len(covered)} cells once")
    return blocks


def check_revision(revision, blocks):
    for i in range(34):
        text = source(f"Data{i}", revision)
        statement(i, text)
    assembly = source("Data5", revision)
    found = []
    for eta, start in product(range(3), range(0, 12, 3)):
        suffix = f"Data5Eta{eta}Block{start}"
        assert f"import {PREFIX}{suffix}\n" in assembly
        for a, m, c, b, n, d in re.findall(
                r"^theorem rect(\d+)_(\d+)_(\d+) : goodRect 5 rows (\d+) (\d+) (\d+) = true",
                source(suffix, revision), re.M):
            assert (a, m, c) == (b, n, d)
            assert int(a) == eta and start <= int(m) < start + 3
            found.append((int(a), int(m), int(c)))
    assert sorted(found) == blocks
    uses = re.findall(r"^  · exact rect(\d+)_(\d+)_(\d+)$", assembly, re.M)
    assert [tuple(map(int, row)) for row in uses] == blocks
    for eta, part in PAIRS:
        assert f"goodE_of_rects 5 rows {eta} {part} rects{eta}" in assembly
    print(f"{revision}: 34 identical exports and 108 Data5 rectangle statements and uses")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revisions", nargs="*", help="additional sharded Git revisions")
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_main()
    rectangles = check_rectangles()
    for rev in parser.parse_args().revisions:
        check_revision(rev, rectangles)
