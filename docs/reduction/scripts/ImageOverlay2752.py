"""Compare the packaged fields, instruction chunks and entire payload with reference bytes."""
from ast import literal_eval
from hashlib import sha256
from itertools import product
from pathlib import Path
import re
import runpy

root = Path(__file__).resolve().parents[3]
codec = runpy.run_path(str(root / 'generators/image_streams_2752.py'))
reference = codec['reference']


def source(name):
    return (root / 'src' / (name + '.lean')).read_text()


def pack(width, values):
    data = bytearray()
    for x in values:
        data.extend(x.to_bytes(width, 'little'))
    return data


for name, original in codec['originals']():
    text = source('ImageStream' + name.title() + '2752')
    stream, = re.findall(r'eval% decode "([^"]+)"', text)
    raw = codec['decode'](stream)
    assert raw == original
    assert sha256(raw).hexdigest() == codec['PINS'][name][0]
    print(name, len(raw), sha256(raw).hexdigest())

alpha = bytearray()
for name, c, s, length in [('top', 7, 8, 255), ('second', 6, 9, 255), ('middle', 8, 12, 1445),
                           ('last', 7, 12, 2025), ('guard', 11, 22, 255)]:
    line = next(t for t in source('AlphabetRuns2752').splitlines() if t.startswith('def '+name+' :'))
    bits = int(re.search('0x[0-9a-f]+', line)[0], 16)
    if name == 'guard':
        keys = [i+16*j+256*(22-i-j) for i in range(12) for j in range(14) if i+j <= 22]
    else:
        keys = [i+16*j+256*k+4096*(s-i-j-k) for i, j, k in product(range(c+1), repeat=3)
                if 0 <= s-i-j-k <= c]
    coded = pack(2, (x for j, x in enumerate(keys) for _ in range((bits >> (3*j)) % 8)))
    literal = re.search('def '+name+' : Nat := (0x[0-9a-f]+)', reference('Alias29Alphabet.lean'))[1]
    assert coded == int(literal, 16).to_bytes(2*length, 'little')
    alpha.extend(coded)

payload = bytearray(40960)
occupied = set()


def put(offset, data):
    indices = range(offset, offset+len(data))
    assert occupied.isdisjoint(indices) and indices.stop <= len(payload)
    occupied.update(indices)
    payload[offset:indices.stop] = data


put(0, pack(4, (128*(i % 39)+79872*(i//39) for i in range(5265))))
rows = literal_eval(source('SignerPayloadBlocks2752').split('let rows : List (List Nat) :=')[1]
                    .split('pack 256')[0].strip())
put(0x5300, b''.join(pack(2, reversed(r)).ljust(32, b'\0') for r in rows))
pairs = []
for i in range(25):
    pairs.extend(i+256*j for j in range(i))
    pairs.extend(j+256*i for j in range(i+1))
put(0x5400, pack(2, pairs[:616]))
put(0x6000, alpha)
b, p = 87300939375, 255**6
put(0x9c70, pack(8, [b*12896, p*16773, b, p, 33546, 5713*75723, 75723, p*33546]))
put(0x9d38, bytes([7]*4 + [6]*4 + [8]*24 + [7]*12 + [11, 13]))
data = reference('SignImage2752.lean').split('def payload :')[1].split('def image :')[0]
assert payload == pack(256, (int(x, 16) for x in re.findall('0x[0-9a-f]+', data)))
digest = sha256(payload).hexdigest()
assert 'Data SHA-256: ' + digest in source('SignImage2752')
print('payload', len(payload), digest)
