"""Check the projected proof references against both cache producer revisions."""
from collections import Counter
import re
import subprocess

batches = '4154bdc7908684cec784815e6ff61b2a8e670e0d'
halves = 'd1d43930d9e1b86af68c696c4b049604eab3ebcf'
consumer = '50e11beb72069d3c7454204fe23b4a314ee07e95'


def files(rev, names):
    data = subprocess.check_output(['git', 'cat-file', '--batch'],
                                   input=''.join(f'{rev}:src/{n}.lean\n' for n in names).encode())
    for name in names:
        info, data = data.split(b'\n', 1)
        size = int(info.split()[-1])
        yield name, data[:size].decode()
        data = data[size+1:]
    assert not data


def rows(rev):
    return dict(files(rev, ['Alias29CachedRows']))['Alias29CachedRows']


literal, projected = rows(batches), rows(halves)
imports = re.findall(r'^import (Alias29M?Eval\d+)$', projected, re.M)
assert imports == re.findall(r'^import (Alias29M?Eval\d+)$', literal, re.M)
assert len(set(imports)) == len(imports) == 142
common = imports + ['Alias29Cache', 'Alias29FastRows']
versions = [dict(files(r, common)) for r in (batches, halves, consumer)]
targets = {}
for name in common:
    a, b, c = [m[name] for m in versions]
    assert b == c
    if not name.startswith('Alias29Eval'):
        assert a == b
    if name not in imports:
        continue
    th = name[7:].lower()

    def terms(s):
        body = s.split('theorem '+th+' : ')[1].split(' :=')[0]
        return [x.strip().split(' = ')[0] for x in body.split(' ∧')]
    qs = terms(a)
    assert qs == terms(b)
    for i, q in enumerate(qs):
        targets[th+'.2'*i+('.1' if i+1 < len(qs) else '')] = q

refs = re.findall(r'\(of(Grid|Mark) (m?eval[.0-9]+)\)', projected)
assert Counter(k for _, k in refs) == Counter(targets.keys())
expected = []
for kind, args, ref in re.findall(r'\(from(Grid|Mark) ([0-9 ]+) (m?eval[.0-9]+)\)', literal):
    expected.append((kind, ref))
    assert targets[ref] == ('code '+args if kind == 'Grid' else 'markValue '+args+' base')
assert expected == refs
print('ordered leaves', len(refs), Counter(kind for kind, _ in refs))
for prefix in ('Alias29Eval', 'Alias29MEval'):
    names = [n for n in imports if n.startswith(prefix)]
    print(prefix, len(names), sum(len(versions[0][n].encode()) for n in names))
