"""Rebuild both compact transport modules from its pinned Lean reference."""
import ast
import hashlib
from pathlib import Path
import re
import runpy
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
codec = runpy.run_path(str(root / 'generators/image_streams_2752.py'))
base = '027fe2d8420f1a2b85bbc220dced730450510188'
support = """set_option maxHeartbeats 120000000
set_option maxRecDepth 100000

private def reshape (w : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | h + 1, xs => xs.take w :: reshape w h (xs.drop w)

private def matrix (h w k : Nat) (s : String) : List (List Nat) :=
  reshape w h (Alias29.Streams.decode s (List.replicate (h * w) k))

"""


def matrix(match):
    name, literal = match.groups()
    rows = ast.literal_eval(literal)
    if name[1] == 'N':
        h, w, k = (48, 32, 2) if name == 'JN' else (1 if name == 'WN8' else 64, 16, 1)
    else:
        h, w, k = (130, 40, 2) if name == 'JG' else (1 if name == 'WG24' else 64, 32, 1)
    assert len(rows) == h and all(len(row) == w for row in rows)
    data = b''.join(x.to_bytes(k, 'little') for row in rows for x in row)
    stream = codec['encode'](data)
    assert codec['decode'](stream) == data
    return f'def {name} : List (List Nat) := (eval% matrix {h} {w} {k} "{stream}")'


for letter, suffix, matrices, theorems in [('G', 'G', 26, 28), ('N', '', 10, 18)]:
    path = 'src/Uniform2752InteriorBandTransportCheck' + suffix + '.lean'
    source = subprocess.check_output(['git', 'show', base + ':' + path], cwd=root).decode()
    result, count = re.subn(r'def (\w+) : List \(List Nat\) := (.*)', matrix, source)
    assert count == matrices
    result = 'import ImageStreamCodec2752\n' + result.replace('def J' + letter, support + 'def J' + letter)
    names = re.findall(r'^theorem (\w+)', result, re.M)
    assert len(names) == theorems
    result = result.replace('\nend Uniform', '\n' + ''.join('#print axioms ' + n + '\n' for n in names)
                            + '\nend Uniform')
    output = result.encode()
    print(hashlib.sha256(output).hexdigest(), path, sep='  ')
    if sys.argv[1:] == ['--write']:
        (root / path).write_bytes(output)
    else:
        assert (root / path).read_bytes() == output
