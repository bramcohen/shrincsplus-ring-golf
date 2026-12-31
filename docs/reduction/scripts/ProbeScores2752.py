"""Compare one complete fresh timing batch with the frozen forecasts."""
import csv
from decimal import Decimal as D
from hashlib import sha256
from pathlib import Path
import re
import sys

HEADER = 'module source wall user system peak status'.split()
PILOTS = {
    'WholePilotB003': ('4a65b1722e4a1f91347a6411c8183ec3c89987c769fcd2dbff76c519f951d028', '19.26', '42.10'),
    'WholePilotB032': ('54b451354791e85f23209a556b811dcd4b614d345777cee8c86996d8c7ddb488', '32.60', '86.34'),
    'WholePilotB009': ('29df4532d0b23c52d9709f09adfbc0860dafbeb9bb6e819bc9fa12967198f7eb', '51.16', '147.88'),
}


def forecasts(mode):
    if mode == 'pilot':
        return {name: (h, D(a)-D('9.4'), D(b)-D('9.4')) for name, (h,a,b) in PILOTS.items()}
    if mode not in ('forty','fortyb'):
        raise ValueError('use forty, fortyb or pilot')
    note = Path(__file__).resolve().parents[1] / 'Untimed2752.md'
    block = note.read_text().split('## Choosing forty probes')[1].split('## Replay')[0]
    lines = [s for s in block.splitlines() if re.match(r'^\| \d+ \|', s)]
    if sha256('\n'.join(lines).encode()).hexdigest() != '13b2b259f06d8055a6c5da7ba219e00f9d249c5d86390e7264dc9d0ea9e8bd62':
        raise ValueError('forecast table changed')
    result = {}
    for line in lines:
        _, rank, name, h, price, *_ = map(str.strip, line.split('|'))
        result[name.strip(chr(96))] = (h, D(price), D('0.58'))
    return result


def read_batch(path, plan, mode=None):
    rows = {}
    with path.open() as src:
        reader = csv.reader(src, delimiter='\t')
        if next(reader, None) != HEADER:
            raise ValueError('unexpected fields')
        for name, h, wall, user, system, peak, status in reader:
            if name in rows or name not in plan or status != 'fresh-pass':
                raise ValueError(f'duplicate, unknown or unscored module {name}')
            prefix = plan[name][0]
            size = 64 if len(prefix) == 64 else 40
            if len(h) != size or (mode != 'fortyb' and not h.startswith(prefix)) or not re.fullmatch('[0-9a-f]+', h):
                raise ValueError(f'wrong source for {name}')
            w,u,s = map(D, (wall,user,system))
            if not all(v.is_finite() and v >= 0 for v in (w,u,s)) or not w or not u+s or int(peak) <= 0:
                raise ValueError(f'invalid timing for {name}')
            rows[name] = (h,w,u,s,int(peak),max(0,u-3)+max(0,s-D('6.4')))
    if rows.keys() != plan.keys():
        raise ValueError(f'missing {sorted(plan.keys()-rows.keys())}')
    if mode in ('forty','fortyb'):
        ids = ''.join(f'{n} {rows[n][0]}\n' for n in sorted(rows))
        expected = {'forty':'392a78bfba3e3859ce57f27e33ea233f4694914a0f851973721b9e94224f68bc',
                    'fortyb':'22b51a700c2e9d1a2e5ace989abaddb06b06a33da0ed17e6c5e6e507af1dc73c'}
        if sha256(ids.encode()).hexdigest() != expected[mode]:
            raise ValueError('wrong source batch')
    return rows


def report(mode, path, plan, rows):
    a,b = ('TR6','TR7') if mode == 'pilot' else ('Fit','Flat')
    print(path.name)
    print(f'| Module | Wall s | User s | System s | Peak B | Body s | {a} s | {b} s | {a} − body | {b} − body |')
    print('|---|' + '---:|'*9)
    for name, (_,p,q) in plan.items():
        _,w,u,s,r,t = rows[name]
        print(f'| {name} | {w} | {u} | {s} | {r} | {t} | {p} | {q} | {p-t} | {q-t} |')
    total = sum(row[-1] for row in rows.values())
    print('body', total, 'raw CPU', sum(row[2]+row[3] for row in rows.values()),
          'max process RSS', max(row[4] for row in rows.values()))
    for j,label in enumerate((a,b), 1):
        e = [plan[n][j]-rows[n][-1] for n in plan]
        print(label,'predicted',total+sum(e),'bias sum',sum(e),'absolute total error',abs(sum(e)),
              'MAE',round(sum(map(abs,e))/len(e),4),'RMSE',round((sum(x*x for x in e)/len(e)).sqrt(),4))


if __name__ == '__main__':
    if len(sys.argv) not in (3,4):
        raise SystemExit('usage: ProbeScores2752.py forty|fortyb|pilot baseline.tsv [rerun.tsv]')
    mode = sys.argv[1]
    plan = forecasts(mode)
    paths = list(map(Path,sys.argv[2:]))
    batches = [read_batch(path,plan,mode) for path in paths]
    if len(batches)==2:
        x,y = batches
        if any(x[n][0] != y[n][0] for n in plan):
            raise ValueError('different sources in paired batches')
    for path,rows in zip(paths,batches):
        report(mode,path,plan,rows)
    if len(batches)==2:
        print('| Module | Δ wall s | Δ CPU s | Δ body s | Δ peak B |')
        print('|---|---:|---:|---:|---:|')
        for n in plan:
            _,w,u,s,r,t = x[n]
            _,v,i,j,p,q = y[n]
            print(f'| {n} | {v-w} | {i+j-u-s} | {q-t} | {p-r} |')
