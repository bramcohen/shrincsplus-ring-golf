"""Check sharing after image zero trimming without writing either Lean module."""
import hashlib
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
PIN = '5f12e83796'


def code(name, expected):
    src = subprocess.check_output(['git', 'show', f'{PIN}:src/{name}.lean'], cwd=ROOT).decode()
    parts = re.findall(r'blocks 32 (\d+) \[([^\]]+)\]', src)
    assert len(parts) == 2
    words = []
    blocks = []
    for width, text in parts:
        n = int(width)
        for value in text.split(','):
            x = int(value.strip(), 16)
            assert 0 <= x < 1 << (32*n)
            if n == 64:
                blocks.append(x)
            words.extend((x >> (32*i)) % 2**32 for i in range(n))
    assert len(words) == expected
    digest = hashlib.sha256(b''.join(w.to_bytes(4, 'little') for w in words)).hexdigest()
    assert 'Instruction SHA-256: ' + digest in src
    print(name, len(words), len(blocks), digest)
    return src, blocks, words


_, old, a = code('SignImage2752', 7964)
src, new, b = code('SignLogCode2752', 8006)
changes = [i for i, (x, y) in enumerate(zip(a, b)) if x != y]
record = re.search(r'def changed : List Nat := \[([^\]]+)\]', src)
assert changes == [int(i) for i in record[1].split(',')]
print('changed words', len(changes), 'appended', len(b)-len(a))
assert (len(old), len(new)) == (124, 125)
saving = count = 0
for i, (x, y) in enumerate(zip(old, new)):
    if x != y:
        continue
    name = f'sharedWord{i}'
    declaration = f'def {name} : Nat := {hex(x)}\n'
    delta = len(hex(x)) + len(hex(y)) - len(declaration) - len(name) - len('Signer.' + name)
    if delta > 0:
        saving += delta
        count += 1
print('identical blocks shared', count, 'gross after declarations', saving, 'net', saving - 2048)
