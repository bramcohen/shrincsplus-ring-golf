"""Rebuild the checked cache inputs from the original batch and mark proofs."""
from hashlib import sha256
from itertools import accumulate
from pathlib import Path
import re
import runpy
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
codec = runpy.run_path(str(root / 'generators/image_streams_2752.py'))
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


def streams(xs):
    sizes = bytes((x.bit_length()+7)//8 for x in xs)
    data = b''.join(x.to_bytes(n, 'little') for x, n in zip(xs, sizes))
    lengths, body = map(codec['encode'], (sizes, data))
    restored = codec['decode'](body)
    pos = 0
    values = []
    for n in codec['decode'](lengths):
        values.append(int.from_bytes(restored[pos:pos+n], 'little'))
        pos += n
    assert values == xs and pos == len(restored)
    return f'Alias29.Streams.decode "{body}" (Alias29.Streams.decode "{lengths}" (List.replicate {len(xs)} 1))'


def emit(name, text):
    path = 'src/' + name + '.lean'
    data = text.encode()
    print(sha256(data).hexdigest(), path, sep='  ')
    if sys.argv[1:] == ['--write']:
        (root / path).write_bytes(data)
    else:
        assert (root / path).read_bytes() == data


steps = [x-y for x, y in zip(indices, [0]+indices)]
assert list(accumulate(steps)) == indices
formula = runpy.run_path(str(root / 'docs/reduction/scripts/CacheWeights2752.py'))['formula']
params = []
for tag in sorted({i//343 for i in indices}):
    s, m = tag//5 % 5, tag % 5
    names = ([f'markC_{m}', f'markA_{s}{m}', f'markB_{s}{m}'] if tag >= 275 else
             ['central', f'front{s}{m}', f'back{s}{m}'])
    assert all(formula[n] < 2**132 for n in names)
    params.append('(' + str(tag) + ',' + ','.join(hex(formula[n]) for n in names) + ')')
assert len(params) == 28
emit('CacheSliceSource2752', f'''import CacheSlices2752
import CacheSliceWeights2752
import ImageStreamCodec2752

namespace Alias29.FastRows.Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 1300000

private def indices (ds : List Nat) : List Nat := Id.run do
  let mut i := 0
  let mut ks := []
  for d in ds do
    i := i + d
    ks := i :: ks
  return ks.reverse

private def groups : List (Nat × Nat × Nat × Nat) := [{','.join(params)}]

private def gridValues (ks : List Nat) : List Nat :=
  groups.flatMap fun (p, forms) =>
    let args := (ks.filter fun i => i/343 == p).map fun i =>
      let q := key i
      (q.k, q.a, q.c)
    CacheSliceWeights2752.batch p forms args

private def proposals : List Row :=
  let ks := indices ({streams(steps)})
  ks.zip (gridValues ks)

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
