"""Read S sizes.tsv and observed.tsv. Report costs and lexical theorem mentions."""
import csv
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys


def source(sizes):
    choices = {}
    for ref in ['cae8a714ff', '6263f64d0', '315d20a4c', 'd4b7c89d3', '7c68225eb', 'c62a59a2c', '445934e31']:
        tree = subprocess.check_output(['git', 'ls-tree', '-rl', ref, 'src/'])
        for line in tree.splitlines():
            _, _, oid, n, path = line.split(maxsplit=4)
            m = path.decode()[4:-5]
            if m in sizes and (m not in choices or int(n) == sizes[m] != choices[m][1]):
                choices[m] = oid, int(n)
    print('matched', len(choices), 'same size', sum(sizes[m] == n for m, (_, n) in choices.items()))
    with subprocess.Popen(['git', 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as git:
        for m, (oid, n) in sorted(choices.items()):
            git.stdin.write(oid + b'\n')
            git.stdin.flush()
            assert git.stdout.readline().split() == [oid, b'blob', str(n).encode()]
            body = git.stdout.read(n).decode()
            assert git.stdout.read(1) == b'\n'
            yield m, '\n'.join(l for l in body.splitlines() if not l.startswith('import '))
        git.stdin.close()


def main(path, timing):
    raw = Path(path).read_bytes()
    assert sha256(raw).hexdigest() == '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
    sizes = {r['module']: int(r['bytes']) for r in csv.DictReader(raw.decode().splitlines(), delimiter='\t')
             if r['origin'] == 'src'}
    rows = [l.split() for l in Path(timing).read_text().splitlines() if l.startswith('Uniform2754Load')]
    cost = {r[0]: Decimal(r[1]) for r in rows}
    assert len(rows) == len(cost) == 106 and set(cost) == {m for m in sizes if m.startswith('Uniform2754Load')}
    print('timing rows', sha256(''.join(' '.join(r)+'\n' for r in sorted(rows)).encode()).hexdigest())
    for q in range(15, 22):
        group = [m for m in cost if m.startswith(f'Uniform2754Load{q}')]
        print(q, len(group), sum(sizes[m] for m in group), sum(cost[m] for m in group))
    for keep in ((), (17, 18)):
        chosen = [m for m in cost if int(m[15:17]) not in keep]
        print('keep', keep, len(chosen), sum(sizes[m] for m in chosen),
              sum(cost[m] for m in chosen) - Decimal('5.76')*len(chosen))
    watch = re.compile(r'\b(?:(?:Load|checked(?:Sizes|Values)|route)(?:1[5-9]|2[01])|funded(?:Occurrence|Rows|Slips|Net|Calibrated|Dispatch|PhysicalNet|Reviewed|Program)?21|checkedMixed|checkedPrices|protectedHalf|(?:three|four|five)OK|threePooled|threeThreshold|three_loads|forecastRoom|fundedAverage|postedFundedGame|forestBound|funded_execution|Ledger2754\.(?:joint|flexible|half|fallback|forecast))\b')
    for m, text in source(sizes):
        if m in cost:
            continue
        names = sorted(set(watch.findall(text)))
        if names:
            print(m, *names)


if __name__ == '__main__':
    main(*sys.argv[1:])
