"""Compare decimal tuple lists with exact arithmetic runs at the signer ledger pin."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[3]
BASE = '7861ba0a8'


def runs(rows):
    i = 0
    while i < len(rows):
        start, a, ix = rows[i]
        j = i+1
        delta = rows[j][1]-a if j < len(rows) else 0
        if delta < 0:
            raise ValueError('negative slope')
        while j < len(rows) and rows[j] == (start+j-i, a+(j-i)*delta, ix):
            j += 1
        yield (j-i, start, a, delta if j > i+1 else 0, ix)
        i = j


def check(source, name, pieces):
    """Check the affine endpoints and boundary comparisons in rowsOKd."""
    node = name.removeprefix('rows')
    cert = re.search(r'def c'+node+r' : Cert := \.linear (\d+) \d+ (\d+) \d+ (\d+) (\d+) '
                     r'\[\] ls'+node+r' \(List.replicate ls'+node+r'\.length (\d+)\) '+name+r' ', source)
    m, last, extra, base, overhead = map(int, cert.groups())
    if base != overhead:
        raise ValueError('unexpected overhead')
    literal = re.search(r'def ls'+node+r' : List Line := (.*)', source)[1]
    lines = [tuple(map(int, x)) for x in re.findall(r'⟨(\d+), (\d+), (\d+)⟩', literal)]
    S = 2**64
    prev, amount = 0, S
    for n, s, a, d, i in pieces:
        intercept, slope, scale = lines[i]
        if not (0 < n and prev < s and amount <= a and extra <= a and d >= 0):
            raise ValueError('invalid run boundary')
        for t in {0, n-1}:
            y = a+d*t
            if y > 2**96 or intercept*S+slope*m*((s+t)*S+overhead) > (y-extra)*scale*S:
                raise ValueError('endpoint check failed')
        prev, amount = s+n-1, a+d*(n-1)
    if prev != last:
        raise ValueError('wrong final index')


def inventory(stage, parts):
    total = old = new = lines = entries = blocks = 0
    for part in range(1, parts+1):
        path = f'src/Uniform2752LowTables{stage}P{part}.lean'
        source = subprocess.check_output(['git', 'show', BASE+':'+path], cwd=ROOT)
        total += len(source)
        for line in source.decode().splitlines():
            if ' : List Row := ' not in line:
                continue
            literal = line.split(' : List Row := ')[1]
            rows = [tuple(map(int, x)) for x in re.findall(r'⟨(\d+), (\d+), (\d+)⟩', literal)]
            if literal != '[' + ', '.join(f'⟨{k}, {y}, {i}⟩' for k,y,i in rows) + ']':
                raise ValueError(path)
            pieces = list(runs(rows))
            check(source.decode(), line.split()[2], pieces)
            restored = [(s+t, a+d*t, i) for n,s,a,d,i in pieces for t in range(n)]
            if restored != rows:
                raise ValueError('expansion changed the table')
            short = 'unroll [' + ', '.join(f'⟨{n}, {s}, {a}, {d}, {i}⟩'
                                            for n,s,a,d,i in pieces) + ']'
            old += len(literal.encode())
            new += len(short.encode())
            lines += 1
            entries += len(rows)
            blocks += len(pieces)
    return total, lines, entries, blocks, old, new, old-new


if __name__ == '__main__':
    print('HT source lists rows runs old new saving')
    all_rows = [inventory(k, n) for k,n in enumerate((3,6,3))]
    for k, row in enumerate(all_rows):
        print(k, *row)
    print('sum', *map(sum, zip(*all_rows)))
