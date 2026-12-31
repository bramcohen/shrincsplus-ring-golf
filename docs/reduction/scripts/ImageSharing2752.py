"""Count repeated Nat literal bytes, retaining fixed-length unpacking."""
import re
import subprocess


def source(name):
    path = f'src/{name}.lean'
    return subprocess.check_output(['git', 'show', '6263f64d0:' + path], text=True)


images = source('Alias29Images')
sections = source('Alias29Sections')
blocks = source('Alias29Blocks')
sign = source('SignImage2752')
words = dict(re.findall(r'^def packed(\w+) : Nat := (0x\w+)$', sections, re.M))
assert set(words) == {'Sign', 'Verify', 'Keygen'}
shared = 0
for k, w in words.items():
    n = {'Sign': 3322, 'Verify': 1843, 'Keygen': 1357}[k]
    assert f'def code := unpack 32 {n} {w}\n' in images
    assert len(w) == 8*n + 2
    shared += len(w) - len('Alias29.Images.word' + k)
    if k == 'Sign':
        assert f'def packed := {w}\n' in blocks
        shared += len(w) - len('Alias29.Images.wordSign')
    shared -= len(f'def word{k} : Nat := \n') + len('word' + k)

pieces = dict(re.findall(r'^def (CODE_\w+) : Nat := (0x\w+)$', sections, re.M))
slices = 0
for name, value in pieces.items():
    options = []
    for k, w in words.items():
        start = w[2:].find(value[2:])
        if start < 0 or start % 8 or len(value[2:]) % 8:
            continue
        shift = 4 * (len(w) - start - len(value))
        size = 4 * (len(value) - 2)
        assert (int(w, 16) >> shift) % (1 << size) == int(value, 16)
        options.append(f'(Alias29.Images.word{k} >>> {shift}) % 2^{size}')
    if options:
        slices += max(0, len(value) - min(map(len, options)))
raw = re.findall(r'^  (0x[0-9a-f]+)', sign, re.M)
trim = sum(len(x) - len(hex(int(x, 16))) for x in raw)
print('share', shared, 'pieces', len(pieces), 'slice', slices, 'blocks', len(raw),
      'trim', trim, 'total', shared + slices + trim)
