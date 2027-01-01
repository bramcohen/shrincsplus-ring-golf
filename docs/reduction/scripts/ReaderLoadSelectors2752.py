"""Print module, inclusive omissions (* for whole file), base git blob id and omitted bytes."""
from hashlib import sha256
import subprocess
import sys


BASE = 'cae8a714ff'
PARTS = {
    'FinalNetBudget21': '54-95,97',
    'FinalPhysicalNet21': '92-117,119',
    'FinalProgram21': '54-99',
    'FinalRows21': '25-90',
    'Ledger': '29-81',
    'HeaderLedger': '58-62,65',
    'PairedLowSix': '39-48,50',
    'ReplayThree': '11-22,29',
    'ReplayFour': '11-18,25',
    'ReplayFive': '11-19,26',
    'FinalBudget': '36-54',
    'FinalRoutes': '28-59',
    'FinalAll': '26-48,62',
    'FinalPostedMixed': '47-62',
    'RaisedLedger': '32-76',
    'Remaining': '34-87',
    'Limited': '49-66',
    'RetainedLedger': '26-45',
    'ChainBinsLedger': '25-49,51',
    'ChainBinsBlend': '97-103,106',
}


def selectors():
    suffixes = 'A Defs Join Sizes'.split() + [f'Stage{k}' for k in range(1, 11)]
    full = [f'Load{q}{s}' for q in range(15, 22) for s in suffixes]
    full += [f'Load{q}Stage1{s}' for q in (15, 21) for s in ('LL', 'LR', 'RL', 'RR')]
    full += ['Certified', 'ReplayForecast', 'TightLedger', 'ReplayLedger', 'FinalPooled', 'FinalExact']
    full += [f'ReplayVerified{q}' for q in (15, 16, 19, 20, 21)]
    full += ['Final'+s for s in 'Joined21 Direct21 Slips21 Calibrated21 Dispatch21 Reviewed21 Forest'.split()]
    assert len(set(full)) == 124 and len(PARTS) == 20 and not set(full).intersection(PARTS)
    return {'Uniform2754'+m: PARTS.get(m, '*') for m in sorted(full+list(PARTS))}


def selected(lines, spec):
    if spec == '*':
        return set(range(1, len(lines)+1))
    keep_out = set()
    for part in spec.split(','):
        ends = list(map(int, part.split('-')))
        assert 1 <= ends[0] <= ends[-1] <= len(lines)
        keep_out.update(range(ends[0], ends[-1]+1))
    return keep_out


def main():
    digest = sha256()
    counts = [0, 0, 0]
    with subprocess.Popen(['git', 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as git:
        for m, spec in selectors().items():
            git.stdin.write(f'{BASE}:src/{m}.lean\n'.encode())
            git.stdin.flush()
            oid, kind, n = git.stdout.readline().split()
            assert kind == b'blob'
            lines = git.stdout.read(int(n)).splitlines(keepends=True)
            assert git.stdout.read(1) == b'\n'
            omitted = selected(lines, spec)
            size = sum(len(lines[i-1]) for i in omitted)
            counts[2 if spec != '*' else int(not m.startswith('Uniform2754Load'))] += size
            row = f'{m}\t{spec}\t{oid.decode()}\t{size}\n'.encode()
            digest.update(row)
            sys.stdout.buffer.write(row)
        git.stdin.close()
    print('Load, other whole, mixed', *counts, digest.hexdigest(), file=sys.stderr)


if __name__ == '__main__':
    main()
