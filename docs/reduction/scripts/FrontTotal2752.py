"""Check one post-rounding word per rate against literal main tables."""
import ast
from hashlib import sha256
from pathlib import Path
import re
import sys


def collapse(src):
    files = sorted(src.glob('Uniform2752RetainedFrontMainR[0-9]*.lean'))
    assert len(files) == 20
    h = sha256()
    size = maxbits = total = 0
    for f in files:
        text = f.read_text()
        arms = re.findall(r'^  \| (\d+) => (\[.*\])$', text, re.M)
        assert len(arms) == 30
        word = 0
        for i, (index, body) in enumerate(arms):
            assert int(index) == i
            pairs = ast.literal_eval(body)
            assert len(dict(pairs)) == len(pairs)
            assert all(0 <= t < 168 and 0 <= x < 2**314 for t, x in pairs)
            word += sum(x << (320*t) for t, x in pairs)
        tab = ast.literal_eval(text.split('def mainTab : List Nat := ', 1)[1].split('\n\ntheorem', 1)[0])
        assert len(tab) == 168
        assert tab == [(word >> (320*t)) % (1 << 320) for t in range(168)]
        maxbits = max(maxbits, max(map(int.bit_length, tab)))
        size += len(hex(word))
        total += f.stat().st_size
        h.update((hex(word)+'\n').encode())
    print('files', len(files), 'raw bytes', total, 'hex bytes', size, 'max bits', maxbits)
    print('sha256', h.hexdigest())


if __name__ == '__main__':
    collapse(Path(sys.argv[1]))
