"""Run like ShortPrice2752.py to check the projected cache price and direct imports."""
from pathlib import Path
import re
import runpy
import subprocess

state = runpy.run_path(str(Path(__file__).with_name('ShortPrice2752.py')))
baseline = '80eebe9a3b5f0e231689970d78d2438123545143'
control = '6d697075584129125c34cf517c19634b0e3bc106'
shared = '679b0edb638e832881fac597407f538ada45a526'
powers = '2d59c8c6ef3d419fbc3a041acfd11c82ca49b62f'
main = 'Alias29CachedRows'
batch = 'CacheBatch2752'
weight = 'CacheSliceWeights2752'
tables = {'CacheSliceTab' + str(i) for i in range(0, 978, 24)}
common = {main, 'CacheSlices2752', 'CacheSliceSource2752'} | tables


def sources(ref, names):
    data = subprocess.check_output(['git', 'cat-file', '--batch'],
                                   input=''.join(f'{ref}:src/{n}.lean\n' for n in names).encode())
    result = {}
    pos = 0
    for n in names:
        end = data.index(b'\n', pos)
        size = int(data[pos:end].split()[-1])
        result[n] = data[end+1:end+1+size].decode()
        pos = end+size+2
    assert pos == len(data)
    return result


def declared(text):
    return set(re.findall(r'^import (\w+)$', text, re.M))


old = declared(sources(baseline, [main])[main])
grid = {n for n in old if re.fullmatch(r'Alias29Eval\d+', n)}
mark = {n for n in old if re.fullmatch(r'Alias29MEval\d+', n)}
assert (len(grid), len(mark)) == (61, 81)
if state['state']['inventory']:
    d = state['state']['inventory']
    assert sum(d['cost'][n] for n in mark) == 48210
    assert {n for n in d['before'] if (grid | mark) & d['g'][n]} == {main}
    assert not ((grid | mark) & d['roots'])


def cost(ref, expected):
    files = sources(ref, sorted(expected))
    seen = set()
    boundary = set()
    todo = [main]
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        imports = declared(files[n])
        boundary |= imports - expected
        todo.extend(imports & expected)
    assert seen == expected
    if ref != baseline:
        assert boundary.isdisjoint(grid | mark)
        assert declared(files[main]) == tables
        if ref in (shared, powers):
            assert batch not in boundary
    if ref == powers:
        assert 'ImageStreamCodec2752' not in boundary
    size = sum(len(t.encode()) for t in files.values())
    print(ref[:9], len(seen), size, sorted(boundary - mark))
    return size


raw = cost(baseline, grid | {main, batch})
assert raw == 99045
for ref, helper in [(control, batch), (shared, weight), (powers, weight)]:
    size = cost(ref, common | {helper})
    gap = state['gap'] - (213624 + 48210) + size
    print('difference from overlay, route, gap', raw + 48210 - size, 2**25+gap, gap)
