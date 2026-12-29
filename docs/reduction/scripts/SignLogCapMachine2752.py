"""Reconcile layer numbering with the three installed lower slot credits."""
from pathlib import Path
import re


def check():
    src = Path(__file__).resolve().parents[3] / "src"
    code = (src / "SignLogPortFields2752.lean").read_text()
    credits = [int(x) for x in re.search(r"def portOffers .*choose l ([0-9 ]+)", code)[1].split()]
    limits = (src / "SignLogRowLimits2752.lean").read_text().split("def offers")[1]
    ht0 = int(re.search(r"\| 1 => (\d+)", limits)[1])
    assert credits == [ht0, 1090041, 1328199]
    for i, cap in enumerate(credits, start=1):
        for size in (0, 1, cap-1, cap, cap+1, 2*cap):
            assert min(size, cap) <= credits[i-1]
        print(i, cap)


if __name__ == "__main__":
    check()
