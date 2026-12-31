"""Rebuild the checked cache inputs from the original batch and mark proofs."""
from hashlib import sha256
from pathlib import Path
import re
import runpy
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
ref = '4154bdc7908684cec784815e6ff61b2a8e670e0d'
source = subprocess.check_output(['git', 'show', ref + ':src/Alias29CachedRows.lean'], cwd=root).decode()
hits = re.findall(r'\.entry ⟨(true|false),([0-9,]+)⟩ \(([^\n]+?)\)\)', source)
indices, marked, groups = [], [], []
for mark, fields, val in hits:
    b, s, m, k, a, c = map(int, fields.split(','))
    i = 94325*(mark == 'true') + 8575*b + 1715*s + 343*m + 49*k + 7*a + c
    assert (i >= 94325, i//8575 % 11, i//1715 % 5, i//343 % 5, i//49 % 7, i//7 % 7, i % 7) == (
        mark == 'true', b, s, m, k, a, c)
    indices.append(i)
    if mark == 'true':
        marked.append(int(val.split(':')[0], 16))
    elif (b, s, m) not in groups:
        groups.append((b, s, m))
assert len(indices) == 978 and indices == sorted(set(indices))
assert len(marked) == 582 and len(groups) == 11
assert [i for b, s, m in groups for i in indices if i//343 == 25*b+5*s+m] == indices[:396]


def pivots(xs):
    if len(xs) < 2:
        return []
    n = len(xs)//2
    return [xs[n]] + pivots(xs[:n]) + pivots(xs[n:])


for j in range(0, 978, 24):
    body = source.split(f'def tab{j} : Cache := ')[1].split('theorem')[0]
    assert list(map(int, re.findall(r'\.fork (\d+)', body))) == pivots(indices[j:j+24])


def emit(name, text):
    path = 'src/' + name + '.lean'
    data = text.encode()
    print(sha256(data).hexdigest(), path, sep='  ')
    if sys.argv[1:] == ['--write']:
        (root / path).write_bytes(data)
    else:
        assert (root / path).read_bytes() == data


formula = runpy.run_path(str(root / 'docs/reduction/scripts/CacheWeights2752.py'))['formula']
params = []
for tag in sorted({i//343 for i in indices}):
    s, m = tag//5 % 5, tag % 5
    names = ([f'markC_{m}', f'markA_{s}{m}', f'markB_{s}{m}'] if tag >= 275 else
             ['central', f'front{s}{m}', f'back{s}{m}'])
    assert all(formula[n] < 2**132 for n in names)
    params.append('(' + str(tag) + ',' + ','.join(hex(formula[n]) for n in names) + ')')
assert len(params) == 28
ordered = []
for tag in sorted({i//343 for i in indices}):
    s, m = tag//5 % 5, tag % 5
    for k in range(7):
        for a in range(7-k):
            for c in range(7-k-a):
                if (k == 0 and a > 0 if m == 4 else k > 0) and (s < 2 or not a) and (s < 4 or not c):
                    if a+c or (tag < 275 and m != 0):
                        ordered.append(tag*343 + k*49 + a*7 + c)
assert ordered == indices
emit('CacheSliceSource2752', f'''import CacheSlices2752
import CacheSliceWeights2752

namespace Alias29.FastRows.Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 1300000

private def groups : List (Nat × Nat × Nat × Nat) := [{','.join(params)}]

private def proposals : List Row :=
  groups.flatMap fun (p, forms) => CacheSliceWeights2752.evaluate p forms

def rows : List Row := (eval% proposals)
theorem rows_count : rows.length = 978 := by rfl
#print axioms rows_count
end Alias29.FastRows.Slices
''')

imports = ''
for j in range(0, 978, 24):
    name = f'CacheSliceTab{j}'
    imports += 'import ' + name + '\n'
    emit(name, f'''import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part{j} : List Row := (eval% (Slices.rows.drop {j}).take 24)
def tab{j} : Cache := build 5 part{j}
theorem tab{j}ok : tab{j}.valid :=
  build_valid 5 part{j} (three part{j} (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab{j}ok
end Alias29.FastRows
''')
head = source[source.index('namespace Alias29.FastRows'):source.index('def tab0 :')]
tail = source[source.index('def known :'):]
tail = re.sub(r'^#print axioms tab[0-9]+ok\n', '', tail, flags=re.M)
emit('Alias29CachedRows', imports + head + tail)
