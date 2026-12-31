"""Check the entire sparse bin layout against the packed aggregate recurrence."""
from ast import literal_eval
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import re
import runpy
import subprocess

root = Path(__file__).resolve().parents[3]
codec = runpy.run_path(str(root / 'generators/image_streams_2752.py'))
base = '027fe2d8420f1a2b85bbc220dced730450510188'


def original(name):
    return subprocess.check_output(
        ['git', 'show', base + ':src/Uniform2752InteriorBandSieve' + name + '.lean'],
        cwd=root).decode()


def positions(rows):
    out = bytearray()
    for m, e, lows in rows:
        assert 0 <= m < 34 and 0 <= e < 3
        out.append(150 + 3*m + e)
        prev = 129
        for low, pairs in lows:
            assert 0 <= low < prev
            out.append(21 + prev - 1 - low)
            prev = low
            for col, _ in pairs:
                assert 0 <= col < 21
                out.append(col)
    return bytes(out)


def restore(data, words):
    rows = []
    for t in data:
        if t >= 150:
            m, e = divmod(t - 150, 3)
            low = 129
            rows.append((m, e, []))
        elif t >= 21:
            low -= t - 20
            rows[-1][2].append((low, []))
        else:
            v = (words[m, e, t] >> (288*low)) % (1 << 288)
            rows[-1][2][-1][1].append((t, v))
    return rows


def check():
    agg = defaultdict(list)
    gaps = defaultdict(set)
    for z in range(7):
        text = original('AggData' + str(z))
        fields = re.findall(r'^def d(\d)(\d) .* := (.*)', text, re.M)
        assert len(fields) == 9
        for b, e, entries in fields:
            e = int(e)
            for pos, value in literal_eval(entries):
                m, g = divmod(pos, 129)
                agg[m, e, z + 7*int(b)].append((g, value))
                if value and (m, g) != (3, 0):
                    gaps[m, e].add(g)
    erasure = [1] + [0]*128
    total = chosen = entries = 0
    digest = sha256()
    for i in range(34):
        text = original('BinsData' + str(i))
        rows = literal_eval(text.split('rows : Rows :=')[1].split('theorem')[0].strip())
        weights = [sum(value << (288*max(g-d, 0)) for d, value in enumerate(erasure))
                   for g in range(129)]
        words = defaultdict(int)
        for (m, e, c), pairs in agg.items():
            M = m+i
            if M < 34 and gaps[M, e]:
                words[M, e, c] = sum(v*weights[g] for g, v in pairs if i <= g) % (
                    1 << (288*(max(gaps[M, e])+1)))
        data = positions(rows)
        text = codec['encode'](data)
        digest.update((text + '\n').encode())
        out = codec['decode'](text)
        assert out == data and restore(out, words) == rows
        ref = defaultdict(int)
        for m, e, lows in rows:
            for low, pairs in lows:
                for col, value in pairs:
                    entries += 1
                    ref[m, e, col] += value << (288*low)
        assert all(ref[k] == words[k] for k in set(ref) | set(words))
        total += len(text)
        if i in (4, 5, 3, 6, 2):
            chosen += len(text)
            print(i, len(data), len(text))
        new = [0]*129
        for d, v in enumerate(erasure):
            for step, factor in [(16, 15), (8, 31), (4, 63)]:
                new[min(d+step, 128)] += factor*v
        erasure = new
    print(total, chosen, entries, digest.hexdigest())


if __name__ == '__main__':
    check()
