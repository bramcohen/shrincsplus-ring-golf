"""Produce the metadata-only replacement texts in a fresh directory."""
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
import re
import sys

SITE = re.compile(
    r'^(private theorem cMeta_ok_(\d+) : checkRange 0 (\d+) '
    r'\(checkContractMeta (\d+) (\d+) (\d+) (\d+) stateBankCell sharedEBank\)'
    r' = true :=) by decide \+kernel$', re.M)


def generate(src, dest):
    dest.mkdir()
    visits = Counter()
    positions = Counter()
    manifest = []
    for path in sorted(src.glob('Uniform2752FinalPProductCell*Step*.lean')):
        if path.stem.endswith('Closed2752'):
            continue
        text = path.read_text()
        if 'private theorem cMeta_ok_' not in text:
            continue

        def replace(m):
            name, hi, q, u, cap, j = map(int, m.groups()[1:])
            assert name == j <= 10 and min(q, 9) == cap
            assert hi == 3 * comb(cap+5, 5)
            assert f'Cell{q}_{u}Step' in path.name
            visits[q, u, j] += 1
            positions[cap] += hi
            return f'{m[1]}\n  shared_metadata {q} {u} {j} stateBankCell 0 {hi} (by decide)'

        out, n = SITE.subn(replace, text)
        assert n == text.count('private theorem cMeta_ok_')
        data = ('import ShrinkMetaBank2752\n' + out).encode()
        with (dest / path.name).open('xb') as f:
            f.write(data)
        manifest.append(f'{sha256(data).hexdigest()}  {path.name}\n')
    assert len(visits) == 429 and set(visits.values()) == {1}
    assert len({(q,u) for q,u,_ in visits}) == 39
    digest = ''.join(manifest).encode()
    (dest / 'SHA256SUMS').write_bytes(digest)
    print(len(visits), 'checks in', len(manifest), 'modules')
    print(sorted(positions.items()), sum(positions.values()), 'positions')
    print(sha256(digest).hexdigest(), ' SHA256SUMS')


if __name__ == '__main__':
    generate(Path('src'), Path(sys.argv[1]))
