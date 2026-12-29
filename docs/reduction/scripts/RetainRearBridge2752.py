"""Check the two-depth rear formula against the full menu generator."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeMenuGuide import menu, invoice


def fields(d, radius):
    assert radius in (2, 4) and d in range(4)
    top = 8 if d < 2 else 7
    loss = 1 << (9-top)
    age = 9 if radius == 2 else 8
    result = {}
    for j in range(top):
        v = (512 >> j) - loss
        entries = [(j, 1 if j == 0 else 2, 9)]
        if j:
            entries.append((j+1, (1 << j)-1, 10))
        a = b = c = e = 0
        for depth, count, delay in entries:
            k = count << 10
            t = 1 << (10+depth-min(delay, 11-d))
            w = 0 if 4+d+depth < age else 1 << max(0, 11-max(age, 1+d+depth))
            a += k
            b += t
            c += k*w
            e += t*w
        result[v] = (a, b, c, e)
    return result


def run():
    total = modes = roots = 0
    for d in range(4):
        for radius in (2, 4):
            table = fields(d, radius)
            assert table == menu(8+d, False, radius)
            total += len(table)
            for a, b, c, e in table.values():
                for pad in {12, 104} | {max(104, 32+6*(q-1)) for q in range(6, 29)}:
                    assert max(a, pad*b)+b+max(c, pad*e)+e < (1 << 21)
                    modes += 1
        for q in range(6, 29):
            due = [invoice(q, 33+d, n) for n in range(q+1)]
            assert all(0 <= b <= a <= 512 for a, b in zip(due, due[1:]))
            roots += len(due)
    print(total, "height/radius entries,", modes, "padding checks,", roots, "invoices")


if __name__ == "__main__":
    run()
