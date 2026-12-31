"""Print the return tables from the step census and the ten post-bundling estimates."""
from decimal import Decimal
from pathlib import Path
import re

D = Decimal
root = Path(__file__).resolve().parents[1]
estimates = [
    ("G1.1/2", "Share step proof combinators", 1803139),
    ("G1.1", "Indexed rawRad", 1406363),
    ("G0", "Trim standalone narrative in submission copy", 1200000),
    ("G9.8", "Share Eval and CachedRows constants", 1192231),
    ("G1.6", "Rebuild FullLow", 653039),
    ("G9.3", "Compact EndExact78", 640097),
    ("G0", "Shorten repeated bundle scopes", 500000),
    ("G9.3", "Compact FusionEarly34Data", 409411),
    ("G9.3", "Compact EndIntervalFresh28", 218553),
    ("G1.6", "Rebuild EBank edges", 180239),
]


def read():
    entries = {}
    for line in (root / 'StepCensus2752.md').read_text().splitlines():
        if not re.match(r'^\| \d', line):
            continue
        cells = [x.strip() for x in re.split(r'(?<!\\)\|', line)[1:-1]]
        if len(cells) < 14 or cells[-1] == '—':
            continue
        key, flag = cells[0], cells[-1]
        if key in {'6.1.3.1', '10.7.1.1', '10.7.1.4'}:
            continue
        raw, note = flag.replace('−', '-').split(' · ', 1)
        p, t, b = (x.split()[0] for x in raw.split(' / '))
        if key in entries or D(p) < 0:
            raise ValueError(key)
        entries[key] = (note, D(p), None if t == '?' else -D(t), -D(b))
    if sum(n for _, _, n in estimates) != 8203072:
        raise ValueError('size assumption changed')
    for i, (group, desc, n) in enumerate(estimates, 1):
        entries[f'S{i} {group}'] = desc, D(0), None, D(n)
    for n, price, saving in [(565, '0', 123), (435, '0.000990', 394),
                             (345, '0.009853', 582), (265, '0.097353', 748),
                             (221, '0.493100', 840), (194, '1.786750', 896)]:
        entries[f'H{n}'] = f'{n} sweep brackets', D(price), D(saving), -D(4096)
    entries['H13'] = 'Drop endpoint 13', D(36688) / 2**20, D(1170), D(265119)
    entries['W7'] = ('Joint rank, hot cap and panel 7', D('0.924123373'),
                     D('63244') + D('443.34255'), -D(120000))
    for n, saved in [(1, '460.8'), (3, '449.28'), (9, '414.72'), (27, '311.04')]:
        entries[f'V{n}'] = f'81 files in {n} batches', D(0), D(saved), D(0)
    entries['Vcopy'] = 'Narrow CopyHigh', D(0), D('120.11'), D(0)
    entries['Vrow'] = 'Closed form for Forward.unpack_row', D(0), D('3.61'), D(0)
    return entries


def display(x):
    if x is None:
        return '—'
    return f'{x:,}' if x else '0'


def tables():
    entries = read()
    free = {k: v for k, v in entries.items() if not v[1]}
    paid = {k: v for k, v in entries.items() if v[1]}
    for axis, unit in [(2, 's'), (3, 'B')]:
        def ratio(key):
            row = paid[key]
            return row[axis] / row[1] if row[axis] is not None else D("-Infinity")
        yield f'### Savings in {unit} per μG\n'
        yield '| Row | Candidate | μG | Saved s | Saved B | ' + unit + '/μG |'
        yield '|---|---|---:|---:|---:|---:|'
        for key in sorted(paid, key=ratio, reverse=True):
            note, p, t, b = paid[key]
            r = ratio(key)
            value = f'{r:,.2f}' if r.is_finite() else '—'
            yield f'| {key} | {note} | {p} | {display(t)} | {display(b)} | {value} |'
        yield ''
    yield '### Zero additional μG, ordered by saved bytes\n'
    yield '| Row | Candidate | Saved B | Saved s |'
    yield '|---|---|---:|---:|'
    for key in sorted(free, key=lambda k: free[k][3] if free[k][3] is not None else -1, reverse=True):
        note, _, t, b = free[key]
        yield f'| {key} | {note} | {display(b)} | {display(t)} |'
    yield ''
    yield 'By positive time estimate, the zero-cost order is ' + ', '.join(
        f'{k} ({display(v[2])} s)' for k, v in sorted(
            [(k, v) for k, v in free.items() if v[2] is not None and v[2] > 0],
            key=lambda item: item[1][2], reverse=True)) + '.'


if __name__ == '__main__':
    print('\n'.join(tables()))
