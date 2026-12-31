"""Run alone for source costs or add DIR REPORT path/to/IssuedRoots2752.py."""
from contextlib import redirect_stdout
from functools import cache
from io import StringIO
from pathlib import Path
import re
import runpy
import subprocess
import sys

base = '027fe2d8420f1a2b85bbc220dced730450510188'
tip = '92cc77e0c6a61b92312aa6ad0321090a3cb8de71'
dictionary = 'c1bcd2d8137b7d35120cc30e9c69c79dd86bf7bf'
cache_refs = ['4154bdc7908684cec784815e6ff61b2a8e670e0d',
              '2e65da081bdc9617c777514706c11aac20b969ec',
              'd1d43930d9e1b86af68c696c4b049604eab3ebcf']
prefix = 'Uniform2752InteriorBand'
sieve = prefix + 'Sieve'
codec = 'ImageStreamCodec2752'
transport = [prefix + 'TransportCheck' + k for k in ['', 'G']]
families = [('BinsData', 34, 'BinDifferences2752', 270961),
            ('MinimalTable', 7, 'MinimalReplay2752', 299585),
            ('AggData', 7, 'AggregateReplay2752', 167832)]


@cache
def source(ref, name):
    return subprocess.check_output(['git', 'show', f'{ref}:src/{name}.lean'])


def size(ref, names):
    return sum(len(source(ref, n)) for n in names)


def edge(a, b):
    assert ('import ' + b).encode() in source(tip, a).splitlines(), (a, b)


def proofs(ref, name):
    return re.findall(rb'(?ms)^theorem .*?(?=^(?:def |theorem |end |#print )|\Z)', source(ref, name))


inventory = None
if len(sys.argv) > 1:
    script = sys.argv.pop()
    with redirect_stdout(StringIO()):
        inventory = runpy.run_path(script)
    old = inventory['cost']
    front = {s.split()[0] for s in (Path(sys.argv[1]) / 'front.tsv').read_text().splitlines()}
    assert sum(old[n] for n in front) == 5284293
    menus = [n for n in front if re.fullmatch(r'Uniform2752RetainedFront(Agg|Menus(All|Check)?)\d*', n)]
    assert sum(old[n] for n in menus) == 330515

edge('Uniform2752RetainedFrontWalk', 'Uniform2752RetainedFrontGaps')
edge('Uniform2752RetainedFrontGaps', sieve + 'BinsLookup')
edge('BinDifferences2752', sieve + 'BinsTab')
edge(sieve + 'BinsTab', sieve + 'BinsPack')
edge(sieve + 'BinsPack', sieve + 'AggLookup')
edge('AggregateReplay2752', sieve + 'MinimalLookup')
edge(prefix + 'RatesCheck', transport[1])
edge(transport[1], transport[0])
for n in transport + ['BinDifferences2752']:
    edge(n, codec)
spent = size(tip, [codec])
credit = 0
tables = []
for (stem, count, helper, planned), lookup in zip(families, ['Bins', 'Minimal', 'Agg']):
    names = [sieve + stem + str(i) for i in range(count)]
    if inventory:
        assert set(names) <= front and set(names).isdisjoint(menus)
        assert sum(old[n] for n in names) == planned
    for n in names:
        edge(sieve + lookup + 'Lookup', n)
        edge(n, helper)
    price = size(tip, names + [helper])
    print(stem, size(base, names), planned, price, planned-price)
    spent += price
    credit += planned
    tables.extend(names)
for n in tables + transport:
    a, b = proofs(base, n), proofs(tip, n)
    assert a and [t.strip() for t in a] == [t.strip() for t in b], n
    assert len(a) == source(tip, n).count(b'#print axioms ')
print('unchanged proofs', sum(len(proofs(base, n)) for n in tables + transport))
print('Front', 989498-credit+spent)
credit += size(dictionary, transport)
spent += size(tip, transport)
print('charged, replacement, net', credit, spent, credit-spent)
assert (credit, spent) == (803664, 182401)
cache_prices = [size(ref, ['Alias29CachedRows']) for ref in cache_refs]
for p in cache_prices:
    gap = 1803537-credit+spent+p-cache_prices[0]
    print('cache, route, gap', p, 2**25+gap, gap)
