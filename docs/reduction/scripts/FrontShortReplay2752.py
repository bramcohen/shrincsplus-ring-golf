"""Replay the original short paths and column profiles in their original order."""
from ast import literal_eval
import re
import subprocess

BASE = 'cee444f0abf4f09f2509f38dac20fcf8d441ef0a'


def source(name):
    path = 'src/Uniform2752InteriorBandSieve' + name + '.lean'
    return subprocess.check_output(['git', 'show', BASE + ':' + path]).decode()


arcs = literal_eval(source('Chains').split('def arcsL : List Arc :=')[1].split('theorem arcs_eq')[0].strip())
assert len(arcs) == 69


def paths(path, prior, hi, zero, gap):
    if gap + 128 - hi <= 36:
        yield path
    if len(path) == 5:
        return
    last = path[-1]
    for j in range(last + 1, 69):
        lo, end, age, _ = arcs[j]
        if lo > hi + 36 - gap:
            break
        if lo <= arcs[last][0] or lo <= prior or end <= hi or (zero and age == 0):
            continue
        yield from paths(path + [j], hi, end, zero or age == 0, gap + max(0, lo-hi))


def profile(path):
    intervals = []
    v = 0
    for j in path:
        left, right, _, _ = arcs[j]
        if left > v:
            intervals.append((v, left))
        v = right
    if v < 128:
        intervals.append((v, 128))
    mask = (1 << 2049) - 1
    images = []
    for shift in range(4, 9):
        bits = 0
        for lo, hi in intervals:
            length = (hi - lo) << shift
            start = (lo << shift) % 2049
            block = ((1 << min(length, 2049)) - 1) << start
            bits |= (block & mask) | (block >> 2049)
        images.append(bits.bit_count())
    column = 7 * min([2] + [arcs[j][2] for j in path])
    if v == 128:
        column += arcs[path[-1]][2] + 1
    eta = int(arcs[path[0]][0] != 0) + int(v != 128)
    return column, (len(path), sum(b-a for a, b in intervals), eta, images)


short = source('ShortData')
chunks = []
for j in range(24):
    lo, end, age, _ = arcs[j]
    chunk = list(paths([j], -1, end, age == 0, lo))
    data = short.split(f'def sl{j} : List (List Nat) :=')[1].split('theorem')[0].strip()
    assert chunk == literal_eval(data), j
    chunks.append(chunk)
pieces = {}
for number in range(6):
    text = source('SetsData' + str(number))
    for key, j, start, count in re.findall(r'def pc(\d+) : .*?slOf (\d+)\).drop (\d+)\).take (\d+)', text):
        j, start, count = map(int, (j, start, count))
        pc = chunks[j][start:start+count]
        assert len(pc) == count
        queues = [[] for _ in range(21)]
        for path in pc:
            col, value = profile(path)
            queues[col].append((path, value))
        data = text.split(f'def L{key} :')[1].split(':=')[1].strip().split('\n\n')[0]
        assert queues == literal_eval(data), key
        pieces[int(key)] = pc
assert len(pieces) == 44
assert [p for i in range(44) for p in pieces[i]] == [p for chunk in chunks for p in chunk]
print(len(chunks), len(pieces), sum(map(len, chunks)))
