"""Partition S tasks by target, then compare with historical declaration reach."""
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

root = Path(sys.argv[1])


def read(name, digest):
    data = (root / name).read_bytes()
    assert sha256(data).hexdigest() == digest
    return data.decode().splitlines()


head, *tasks = read('provenance/tasks.tsv', '12b3e5e2b2604671ea71c62872173c51a76cea00a6291b48ca436e6f3eb49af2')
public = read('sd', 'c90cbbfaf72a6f205ba8385587645aad4085b4e8213b761ecdf1504e932d3edf')
private = read('xd', 'bd56ba83c3873cb2c63a9dae719ecb425bd247dc19d700b128c84cf1626e013a')
imports = read('di', '4977995db2aa0960b27059a8de3037274ccd0dfa60ef8822410c2c2e7280cfcf')
report = read('dead3-0618.json', '96960b74958c11762397813307287bce39482737771453a7bcc9ce65f073eb67')
empty = set(json.loads('\n'.join(report))['empty_modules'])
live = {Path(n).stem: int(z[-1]) for n, *z in map(str.split, public[1:] + private[1:])}
assert not empty.intersection(live)
prefixes = {
    'profile': ('PairedLowProfile', 'ShrinkProfile', 'ShrinkExactRows', 'PairedLowCompact',
                'PairedLowDigitCore', 'PairedLowSixRow'),
    'width': ('PairedLowWidth', 'ShrinkMask'),
    'high': ('PairedHigh', 'ChainCompactHigh', 'ShrinkHighWords', 'Uniform2752HeavyBillParts'),
    'small': ('Small', 'ShrinkSmall', 'ChainBinsPlane'),
    'q6': ('PairedLowQ6', 'PairedLowSeven'),
    'fusion': ('RimArithmeticFusion', 'ShrinkTrim', 'ShrinkDepot', 'ChainRimAccepted'),
    'rim': ('RimArithmetic', 'HighSource', 'ShrinkRolling', 'ShrinkRank', 'ShrinkEndpoints',
            'ChainRimBridge'),
    'alias': ('Alias', 'Search', 'V4', 'V5', 'V6', 'ShrinkCost', 'ShrinkGather'),
    'outside': ('Outside', 'ShrinkField'),
    'chain': ('ChainRim', 'ChainRadius', 'ChainWarm', 'ShrinkHist'),
}
owner = {}
for line in tasks:
    n, action, _, _, ref, *_ = line.split()
    m = n.removeprefix('Uniform2754')
    if action == 'WIDTH':
        owner[n] = 'width'
    elif ref.startswith('6263f64'):
        owner[n] = 'product'
    else:
        owner.setdefault(n, next((k for k, parts in prefixes.items() if m.startswith(parts)), 'review'))
assert len(owner) == 1686
if len(sys.argv) > 2:
    group = sys.argv[2]
    assert group in owner.values()
    print(head)
    for line in tasks:
        if owner[line.split()[0]] == group:
            print(line)
    sys.exit(0)
for group in sorted(set(owner.values())):
    lines = [line for line in tasks if owner[line.split()[0]] == group]
    targets = {n for n in owner if owner[n] == group}
    keys = targets.union(line.split()[-2] for line in lines) - {'-'}
    digest = sha256(('\n'.join([head, *lines]) + '\n').encode()).hexdigest()
    print(group, len(targets), len(keys & live.keys()), len(keys & empty),
          len(keys - empty - live.keys()), digest[:10])
    if group in ('rim', 'outside'):
        print(sorted((n, live[n]) for n in keys & live.keys()))
    if group in ('chain', 'fusion'):
        assert not keys.intersection(live)
for n, *ds in map(str.split, imports):
    low = [int(m[1]) for d in ds if (m := re.fullmatch(r'Uniform2754PairedLowRun(\d+)Done', d))]
    high = 'Uniform2754PairedHighDuoSchedule' in ds
    if low or high:
        print(n, sorted(low), high)
