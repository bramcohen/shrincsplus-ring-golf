"""Compare independently regenerated profile sets to full column keys."""
from ast import literal_eval
from collections import Counter, defaultdict
from math import factorial, prod
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from FrontPathCheck2752 import source, enumerate_paths, classify


def read_book(name):
    text = source('ColGroups').split(f'def {name} (')[1].split('noncomputable def')[0]
    parts = iter(re.findall(r'if n < (\d+) then|(\[\(.*?\)\])(?= else|\s*$)', text))
    out = []

    def visit():
        threshold, leaf = next(parts)
        if threshold:
            visit()
            assert len(out) == 64 * int(threshold)
            visit()
        else:
            out.extend(literal_eval(leaf))

    visit()
    assert not list(parts)
    return out


def subsets(xs):
    if not xs:
        return [()]
    tail = subsets(xs[1:])
    return tail + [(xs[0],) + t for t in tail]


def main():
    arcs = literal_eval(source("Chains").split("def arcsL : List Arc :=")[1].split("theorem")[0].strip())
    profiles = {repr(p): i for i, p in enumerate(read_book('profC'))}
    groups = read_book('grpC')
    assert len(profiles) == 3100 and len(groups) == 15582
    expected = defaultdict(Counter)
    calls = Counter()
    for path in enumerate_paths(arcs):
        c, profile = classify(arcs, path)
        if profile[:2] == (3, 0):
            continue
        index = profiles[repr(profile)]
        a = arcs[path[0]][2]+1 if arcs[path[0]][0] == 0 else 0
        z = arcs[path[-1]][2]+1 if arcs[path[-1]][1] == 128 else 0
        fee = max(13, 2**(a+1)-1)*max(7, 2**z-1)
        eligible = [j for j in path if arcs[j][0] and arcs[j][1] < 128 and arcs[j][2] >= 3]
        for removed in subsets(eligible):
            rest = tuple(j for j in path if j not in removed)
            ages = tuple(sorted(arcs[j][2] for j in removed))
            mult = factorial(len(ages)) // prod(factorial(n) for n in Counter(ages).values())
            mult *= prod(2**(a+1)-1 for a in ages)
            key = c, rest, ages, mult, fee
            calls[key] += 1
            expected[key][index] += 1
    counts = Counter()
    comparisons = Counter()
    extra = duplicates = 0
    used = set()
    for file in range(17):
        text = source(f'ColData{file}')
        for col, body in re.findall(r'def K(\d+)c\w+ : KT CKey Profile :=\s*([^\n]+)', text):
            leaves = re.findall(r'kl (\[[\d, ]*\]) (\[[\d, ]*\]) (\d+) (\d+) (\d+)', body)
            assert len(leaves) == body.count('kl ')
            for p, t, m, f, g in leaves:
                ages = tuple(literal_eval(t))
                key = int(col), tuple(literal_eval(p)), ages, int(m), int(f)
                wanted = expected.pop(key)
                used.add(int(g))
                length, actual = groups[int(g)]
                assert length == len(ages) and set(wanted) <= set(actual)
                extra += len(set(actual)-set(wanted))
                duplicates += len(actual)-len(set(actual))
                counts[int(col)] += 1
                comparisons[int(col)] += sum(n*(1+actual.index(idx)) for idx, n in wanted.items())
    assert not expected
    print('requests, keys, groups, extra, duplicates', sum(calls.values()), len(calls), len(used), extra, duplicates)
    print('max requests per key', max(calls.values()))
    print('linear membership visits', sum(comparisons.values()))
    print('column, keys, calls, visits')
    volume = Counter()
    for key, n in calls.items():
        volume[key[0]] += n
    for c in sorted(counts):
        print(c, counts[c], volume[c], comparisons[c])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    main()
