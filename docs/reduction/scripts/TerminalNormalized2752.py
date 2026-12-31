"""Compare the shared triangular recurrence to direct tagged arrival products."""
from pathlib import Path
from runpy import run_path

raw = run_path(str(Path(__file__).with_name('TerminalThree2752.py')))


def extend(row, a, b):
    return {(e, n-e): row.get((e, n-e), 0) + a*row.get((e-1, n-e), 0)
            + b*row.get((e, n-e-1), 0)
            for n in range(1+max(sum(k) for k in row)+1) for e in range(n+1)}


def main():
    rows = {(0, 0): {(0, 0): 1}}
    rows[1, 1] = extend(rows[0, 0], 8, 8)
    for s in range(2, 7):
        prev = rows[s-1, 1]
        rows[s, 1] = extend(prev, {2: 8, 3: 4}.get(s, 2), 2)
        rows[s, 2] = extend(prev, 0, 4)
    print('rows entries max', len(rows), sum(map(len, rows.values())),
          max(max(row.values()) for row in rows.values()))
    for q in range(3, 7):
        checks = 0
        for (s, y), row in rows.items():
            if s > q:
                continue
            for u in (16, 32, 64):
                for b in range(8):
                    num, d = raw['spare'](u, b)
                    direct = raw['arrival'](num, d, s, 0, y, s-y, 2 if y else 0, 2 if s-y else 0)
                    assert row.keys() == direct.keys()
                    for k, v in row.items():
                        power = q-sum(k)
                        assert (4096*d)**power * direct[k] == d**q * 4096**power * v
                        checks += 1
        print('q comparisons', q, checks)


if __name__ == '__main__':
    main()
