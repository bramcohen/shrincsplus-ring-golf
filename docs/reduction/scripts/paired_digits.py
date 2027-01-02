"""Pack and replay the paired masks and starting values."""
import argparse
from hashlib import sha256
from pathlib import Path
import re

SRC = Path(__file__).resolve().parents[3] / "src"
FILES = ("HighBoundary", "HighMass", "HighStarts", "HighCaps", "HighBudget", "HighMenu", "LowStarts")
ABC = ''.join(chr(c) for c in range(33, 127) if c not in (34, 45, 92, 96))
HEADER = 'import PairedDigits2752\n'
OPEN = 'open _root_.Alias29.PairedDigits\n'
TOKEN = re.compile(r'\(eval% (pairList|pairNat (?:208|72)) "([^"]+)"\)')


def word(n):
    out = ''
    while n:
        n, i = divmod(n, 90)
        out = ABC[i] + out
    return ABC[len(out)] + out


def pack(text, width):
    def integer(m):
        z = int(m[0], 16)
        words = []
        while z:
            words.append(word(z & ((1 << width) - 1)))
            z >>= width
        return f'(eval% pairNat {width} "{"".join(words)}")'

    def row(m):
        digits = ''.join(word(int(x)) for x in m[1].split(', '))
        return f'=> (eval% pairList "{digits}")'

    text = HEADER + text.replace('\nopen ', '\n' + OPEN + 'open ', 1)
    if width:
        return re.sub(r'0x[0-9a-f]{10,}', integer, text)
    return re.sub(r'=> \[([0-9, ]+)\]', row, text)


def restore(m):
    it = iter(m[2])
    words = []
    for tag in it:
        x = 0
        for _ in range(ABC.index(tag)):
            x = 90*x + ABC.index(next(it))
        words.append(x)
    if m[1] == 'pairList':
        return str(words)
    w = int(m[1].split()[1])
    assert all(x < 1 << w for x in words)
    return hex(sum(x << (w*i) for i, x in enumerate(words)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='emit Lean checks against the recovered literals')
    args = parser.parse_args()
    digest = sha256()
    count = before = after = 0
    if args.lean:
        print('import PairedDigits2752\nopen Alias29.PairedDigits\nset_option Elab.async false')
    for name in FILES:
        p = SRC / f'Uniform2754Paired{name}.lean'
        text = p.read_text()
        source = TOKEN.sub(restore, text.removeprefix(HEADER).replace(OPEN, '', 1))
        digest.update(source.encode())
        assert pack(source, {'HighMass': 72, 'HighBoundary': 208}.get(name)) == text
        before += len(source.encode())
        after += len(text.encode())
        for m in TOKEN.finditer(text):
            count += 1
            if args.lean:
                print(f'example : {m[0]} = {restore(m)} := rfl')
    assert digest.hexdigest() == '57d18cf84858bb9513c74597513de15d1d254936534c97d1a70b249f818b0e8e'
    if not args.lean:
        print(digest.hexdigest())
        print(f'{count} literals, {before} -> {after} bytes excluding decoder')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
