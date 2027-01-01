"""Print the return tables from the resource register and the ten post-bundling estimates."""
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
    entries, buys = {}, {}
    ledger = (root / 'ResourceLedger2752.md').read_text()
    for line in ledger.splitlines():
        cells = [x.strip() for x in re.split(r'(?<!\\)\|', line)[1:-1]]
        if len(cells) != 7 or not cells[-1].startswith(('spend · ', 'buy · ')):
            continue
        key, flag = cells[0], cells[-1]
        if key.startswith('G'):
            key = '10.7' + ('' if key == 'G0' else '.' + key[1:])
        if not re.fullmatch(r'\d+(?:\.\d+)*',key):
            continue
        if key in {'6.1.3.1', '10.7.1.1', '10.7.1.4'}:
            continue
        spend, *offers = flag.split(' ↔ ')
        if spend.startswith('buy · '):
            offers.append(spend)
            spend = ''
        for offer in offers:
            direction, delta, desc = offer.split(' · ')
            amount, sec, size = (D(x.split()[0].replace('−', '-')) for x in delta.split(' / '))
            ticks = amount if ' ticks / ' in delta else amount * 2**20
            if direction != 'buy' or ticks >= 0 or key in buys:
                raise ValueError(offer)
            buys[key] = desc, -ticks, sec, size
        if not spend:
            continue
        if not spend.startswith('spend · '):
            raise ValueError(spend)
        raw, note = spend.removeprefix('spend · ').replace('−', '-').split(' · ', 1)
        p, t, b = (x.split()[0] for x in raw.split(' / '))
        if key in entries or D(p) < 0:
            raise ValueError(key)
        entries[key] = (note, D(p), None if t == '?' else -D(t), -D(b))
    if sum(n for _, _, n in estimates) != 8203072:
        raise ValueError('size assumption changed')
    for i, (group, desc, n) in enumerate(estimates, 1):
        entries[f'S{i} {group}'] = desc, D(0), None, D(n)
    entries['S11'] = 'Prune seven unused Product cases after S', D(0), None, D(569136)
    for n, price, saving in [(565, '0', 123), (435, '0.000990', 394),
                             (345, '0.009853', 582), (265, '0.097353', 748),
                             (221, '0.493100', 840), (194, '1.786750', 896)]:
        entries[f'H{n}'] = f'{n} sweep brackets', D(price), D(saving), -D(4096)
    entries['H13'] = 'Drop endpoint 13', D(36688) / 2**20, D(1170), D(265119)
    entries['W7'] = ('Joint rank, hot cap and panel 7', D('0.924123373'),
                     entries['6.1.3'][2] + D('443.34255'), -D(120000))
    for n, saved in [(1, '460.8'), (3, '449.28'), (9, '414.72'), (27, '311.04')]:
        entries[f'V{n}'] = f'81 files in {n} batches', D(0), D(saved), D(0)
    entries['Vcopy'] = 'Narrow CopyHigh', D(0), D('120.11'), D(0)
    entries['Vwide'] = 'Wider CopyHigh cut', D(0), D('258.01'), D(0)
    entries['Vrow'] = 'Closed form for Forward.unpack_row', D(0), D('3.61'), D(0)
    for n, cap in [(345, 5294647), (565, 5284316)]:
        buys[f'H{n}'] = (f'refine 287 to {n}', 5335126 - cap,
                         entries['3.1.3'][2] - entries[f'H{n}'][2], 0)
    if entries['6.1.3'][1] + entries['6.1.3.2'][1] != entries['W7'][1]:
        raise ValueError('Walk increment mismatch')
    for k, gain, time, cost in [
            ('B4one', 141788, 3, 1024), ('B4all', 271522, 26, 1024),
            ('B6all', 90133, 26, 1024), ('B10all', 6777, 26, 1024),
            ('B4610', 368436, 76, 2048)]:
        buys[k] = ('extra cuts on 624, interpreter shared', gain, time, cost)
    buys['I239'] = 'tight 624 to implicit 239', 5284316 - 5273422, 417 - 1220, 4096
    buys['I235'] = 'old 287 to implicit 235', 5335126 - 5324731, 409 - 517, 0
    buys['Ledger'] = 'tighten existing split', 1526469, 0, 0
    buys['H624'] = 'restore 624 from 287', 50810, 703, -4096
    buys['Cuts'] = 'restore four cuts from raised', 742482, 48, 0
    return entries, buys


def display(x):
    if x is None:
        return '—'
    return f'{x:,}' if x else '0'


def combinations(entries, buys):
    # Exact heavy-account charges and explicit independence from each buy.
    sweep = {'H435': 5285354, 'H345': 5294647, '3.1.3': 5335126,
             'H265': 5386398, 'H221': 5801368, 'H194': 7157859}
    ticks = {k: v - 5284316 for k, v in sweep.items()}
    ticks.update({'3.2.3.1': 3, 'H13': 36688, '3.4.4': 742482, '3.2.4': 1547711})
    if buys['3.2.4'][1:] != (390492639 + 9286386 + 21242 - 388974387 - 9278169, 60, 0):
        raise ValueError('split baseline changed')
    if buys['3.1.3'][1:] != (ticks['3.1.3'] - ticks['H435'], 703 - 394, 0):
        raise ValueError('sweep baseline changed')
    common = {'3.2.3.1', 'H13', '3.4.4'}
    compatible = {'3.2.4': common | sweep.keys(), '3.1.3': common | {'3.2.4'}}
    for k in ('I239', 'I235'):
        compatible[k] = {'3.2.3.1'}
    compatible['Ledger'] = compatible['3.2.4']
    compatible['Cuts'] = {'H221 after H287'}
    ticks['H221 after H287'] = ticks['H221'] - ticks['3.1.3']
    for k in ('H345', 'H565', 'H624'):
        compatible[k] = compatible['3.1.3']
    low = {'6.1.2', 'W7', '6.2', '6.1.3'}
    compatible['6.1'] = low | {'6.2.3'}
    compatible['6.2.3.1'] = low - {'6.2'}
    extras = {'B4one', '3.1.3.1', 'B4all', 'B6all', 'B10all', 'B4610'}
    for k in extras:
        compatible[k] = {'3.2.3.1', 'H13'}
    for k in low | {'6.2.3'}:
        ticks[k] = entries[k][1] * 2**20
    fees = {'6.1.3': D('783.47969'), 'W7': D('783.47969')}
    for buy, (_, gain, time, size) in buys.items():
        for spend in sorted(compatible[buy]):
            if spend == 'H221 after H287':
                saved = entries['H221'][2] - entries['3.1.3'][2]
                removed = 0
            else:
                _, _, saved, removed = entries[spend]
            balance, seconds, space = gain - ticks[spend], saved - time - fees.get(spend, 0), removed - size
            if buy in extras:
                space -= 4096  # install interpreter once from bare 624
            if min(balance, seconds, space) >= 0 and (seconds or space):
                yield buy, spend, balance, seconds, space


def mixed(entries, buys):
    # Exactly the masks for which the neighboring endpoints are certified.
    for buy, rows in [('B4one', 1), ('3.1.3.1', 8)]:
        _, gain, time, size = buys[buy]
        _, _, sweep_time, sweep_space = entries['3.1.3']
        for endpoint, charge in [('3.2.3.1', 3), ('H13', 36688)]:
            _, _, saved, removed = entries[endpoint]
            net = gain - rows - (5335126 - 5284316) - charge
            seconds, space = sweep_time + saved - time, sweep_space + removed - size
            if min(net, seconds, space) >= 0 and (seconds or space):
                yield buy, endpoint, net, seconds, space


def tables():
    entries, buys = read()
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

    yield ''
    yield '### Purchases by margin per added second\n'
    yield '| Buy | Alternative | μG bought | Added s | Added B | μG/s | μG/B |'
    yield '|---|---|---:|---:|---:|---:|---:|'
    for key in sorted(buys, key=lambda k: D(buys[k][1]) / buys[k][2] if buys[k][2] > 0 else D('Infinity'), reverse=True):
        desc, gain, time, cost = buys[key]
        price = D(gain) / 2**20
        per_byte = f'{price / cost:.9f}' if cost > 0 else '—'
        per_second = f'{price / time:.9f}' if time > 0 else '—'
        yield f'| {key} | {desc} | {price} | {time} | {cost} | {per_second} | {per_byte} |'
    yield ''
    yield '### Compatible pairs with a net saving\n'
    yield '| Buy | Spend | Ticks left | Net saved s | Net saved B |'
    yield '|---|---|---:|---:|---:|'
    for buy, spend, gain, time, size in sorted(combinations(entries, buys),
                                               key=lambda v: (v[4], v[3]), reverse=True):
        yield f'| {buy} | {spend} | {gain:,} | {time:,} | {size:,} |'

    yield ''
    yield '### Tight 624 to 287 with extra cuts and one deletion\n'
    yield '| Buy | Endpoint spend | Minimum ticks left | Net saved s | Net saved B |'
    yield '|---|---|---:|---:|---:|'
    for buy, endpoint, net, time, space in mixed(entries, buys):
        yield f'| {buy} | {endpoint} | {net:,} | {time:,} | {space:,} |'


if __name__ == '__main__':
    print('\n'.join(tables()))
