"""Reconstruct Front starts from the two supplied Lean numeral tables."""
from hashlib import sha256
from pathlib import Path
import re
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlySieve as S

ENDS = (1, 2, 3, 4, 5, 8, 13, 20, 33)


def rows(src):
    dated, raw, fronts = {}, {}, {}
    for line in (src/'Uniform2752RetainedDated.lean').read_text().splitlines():
        if m := re.match(r'def datedRow([0-9]+) ', line):
            e = int(m[1])
        if m := re.match(r'  if j = (\d+) then \(if b then (0x\w+) else (0x\w+)\) else', line):
            j = int(m[1])
            for b in range(2):
                dated[e, j, b] = int(m[3-b], 16)
    for line in (src/'Uniform2752RetainedArithmetic.lean').read_text().splitlines():
        if m := re.match(r'def (front[0-9]+) : ℕ := (0x[0-9a-f]+)', line):
            fronts[m[1]] = int(m[2], 16)
        if m := re.match(r'def a(\d+)_(\d+)_(\d+) : Raw := ⟨(.*)⟩', line):
            raw[tuple(map(int, m.groups()[:3]))] = tuple(
                fronts[x] if x in fronts else int(x, 0) for x in m[4].split(', '))
    assert len(dated) == 648 and len(raw) == 612
    for e in ENDS:
        for j in range(36):
            for b in range(1+(j >= 4)):
                word = dated[e, j, b]
                r = (31 + max((word >> (16*t)) & 65535 for t in range(j+1, j+(3 if b else 10))))//32
                yield e, j, b, r, word, raw[e, j, b]


def compare(src):
    cases = list(rows(src))
    rates = sorted({r for _, _, b, r, _, _ in cases if not b})
    print('rates', len(rates), *rates, flush=True)
    digest = sha256()
    for e, j, b, r, _, (_, _, _, packed) in cases:
        front = S.upper(29, r, max(0, 5-j), bool(b))
        target = tuple((packed >> (225*i)) & ((1 << 225)-1) for i in range(7))
        assert tuple(front) + (0,)*(7-len(front)) == target, (e, j, b, r)
        digest.update((' '.join(map(str, (e, j, b, r, *target)))+'\n').encode())
    print('cases', len(cases), 'entries', 7*len(cases), digest.hexdigest())
    print('groups', len(S.completions()), 'menus', len(S.menus(29)))


if __name__ == '__main__':
    compare(Path(sys.argv[1]))
