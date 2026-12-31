"""Check the three small Walk loads using both existing exact evaluators."""
from hashlib import sha256
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeWalkExact2752 as w


def main():
    digest = sha256()
    total = 0
    for q, cap in enumerate((350957700, 54626071, 976935797), 3):
        end = w.charges(q)
        minimum, collect = w.fees.terminal_fees(q)
        ticks = []
        for u in w.WIDTHS:
            assert w.pre.settings(u, q) == (1, 1)
            mass, _ = w.forward(q, u, end)
            price = mass * w.weight(u, q) / (w.pre.D * w.deck(u, 1, q))
            assert price == sum(w.backward(q, u, minimum, collect))
            ticks.append(ceil(10**9 * price))
            digest.update(f'{q} {u} {mass}\n'.encode())
        assert sum(ticks) <= cap
        total += sum(ticks)
        print(q, ticks, sum(ticks), cap - sum(ticks))
    print(total, 1382519568 - total, digest.hexdigest())


if __name__ == '__main__':
    main()
