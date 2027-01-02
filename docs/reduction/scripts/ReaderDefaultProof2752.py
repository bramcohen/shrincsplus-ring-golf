"""Short explicit applications via default proofs. Lexical candidates only."""
import csv
import re
import sys
from pathlib import Path
from hashlib import sha1, sha256
sys.path.insert(0, str(Path(__file__).resolve().parent))
from ReaderLoadCut2752 import source


def tally(rows):
    records = []
    for m, s in rows:
        s = re.sub('/-.*?-/', '', s, flags=re.S)
        s = '\n'.join((l.split('--')[0] for l in s.splitlines() if '"' not in l and (not l.lstrip().startswith(('#', 'import ', 'open ')))))
        o = s.count('(by omega)')
        d = s.count('(by decide)')
        records.append((4 * o + 5 * d, o, d, m))
    records.sort(reverse=True)
    for n in [0, 100, 250]:
        rs = records[n:]
        print(n, sum((r[0] > 0 for r in rs)), *(sum((r[i] for r in rs)) for i in range(3)))
    print(records[:4])


def signer(overlay, blobs, bypass):
    skip = set(Path(bypass).read_text().split())
    assert len(skip) == 58 and sha256(Path(bypass).read_bytes()).hexdigest() == 'bf92a6154f692ac2b734ef1837b478ba2ad20928ccd06ea884ac9198e0c07c13'
    n = 0
    count = 0
    for l in Path(overlay).read_text().splitlines():
        if l.startswith(('four\t', 'owner\t')):
            _, m, h, b = l.split()
            n += int(b)
            count += 1
            if m in skip:
                continue
            raw = (Path(blobs) / h).read_bytes()
            assert len(raw) == int(b) and sha1(b'blob ' + b.encode() + b'\x00' + raw).hexdigest() == h
            yield (m, raw.decode())
    assert n == 11583518 and count == 2077


def security(sizes):
    raw = Path(sizes).read_bytes()
    assert sha256(raw).hexdigest() == '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
    vs = {r['module']: int(r['bytes']) for r in csv.DictReader(raw.decode().splitlines(), delimiter='\t') if r['origin'] == 'src'}
    for m, s in source(vs):
        if not m.startswith(('Uniform2752FinalPProduct', 'Uniform2754Load', 'Uniform2754PairedLow', 'RimArithmetic', 'Alias29Diff')):
            yield (m, s)

if __name__ == '__main__':
    tally(signer(*sys.argv[2:]))
    tally(security(sys.argv[1]))
