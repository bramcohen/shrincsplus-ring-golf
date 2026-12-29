"""Reconcile leaf cycle, stopped fuel and lower report allowances."""
from pathlib import Path
import re


def check():
    root = Path(__file__).resolve().parents[3] / "src"
    prices = (root / "LowerLeafBridge.lean").read_text().split("theorem prices")[1]
    heap, rows = (root / "SignLogCapBuilder2752.lean").read_text().split("def rowCost")
    for name, m, total in (("ht2", 1328199, 16703961306),
                           ("ht1", 1090041, 13814362328),
                           ("ht0", 1100000, 13910541023)):
        pattern = r"\| \." + name + r" => \((\d+),\s*(\d+)\)"
        b, c = map(int, re.search(pattern, prices).groups())
        calls, residual = map(int, re.search(pattern, heap).groups())
        row = tuple(map(int, re.search(pattern, rows).groups()))
        assert c >= 130*b
        assert (b+calls, 4+c-130*b+residual+3082492) == row
        search = calls - m + residual - 206*m - 14*65536 + 12244*m
        assert 4+c-129*b+search == total < 2**36
        print(name, row, total)


if __name__ == "__main__":
    check()
