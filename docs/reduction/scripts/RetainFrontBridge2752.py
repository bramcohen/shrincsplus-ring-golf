"""Check the endpoint and interior formulas for the first and early menu slots."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeMenuGuide import menu
from RetainRearBridge2752 import fields


def first(far):
    data = {}
    for j in range(1, 8):
        v = (512 >> j) - 2
        interior = (1 << (j-int(far))) - 1
        endpoints = 1 if j == 1 and far else 2
        a = 1024 * (endpoints + interior)
        b = (1 << (j+1-int(far))) + (1 << (j+1) if interior else 0)
        data[v] = a, b, 0, 0
    return data


def early():
    return {v: (a, b, 0, 0) for v, (a, b, _, _) in fields(0, 2).items()}


def run():
    comparisons = 0
    total = 0
    for d in range(4):
        for far in (False, True):
            data = first(far)
            assert menu(d, far, 2) == data
            comparisons += len(data)
            total += sum(a for a, b, _, _ in data.values())
    for i in range(1, 4):
        assert menu(4+i, False, 2) == early()
        comparisons += len(early())
    print(comparisons, "height checks,", total // 1024, "first-slot positions with positive credit")
    print("distinct pairs", len(set(first(False).values()) | set(first(True).values()) | set(early().values())))


if __name__ == "__main__":
    run()
