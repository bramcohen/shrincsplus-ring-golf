"""Pack direct-rate literals and replay the original file digests."""
import argparse
import hashlib
from pathlib import Path
import re

ABC = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+-;<=>?@^_`{|}~'
IMPORT = 'import LateDirectCodec\n'
TOKEN = re.compile(r'\(eval% directWord (19|21|28) "([^"]+)"\)')


def encode(x, w):
    words = [(x >> i) & ((1 << w)-1) for i in range(0, x.bit_length(), w)]
    fields = [(len(words), 10)]
    for i in range(0, len(words), 64):
        row = words[i:i+64]
        base = min((v-2 for v in row if v >= 2), default=0)
        codes = [v if v < 2 else v-base for v in row]
        width = max(codes).bit_length()
        sparse = codes.count(0)*width > len(row)
        fields.extend([(base, w), (width, 5), (int(sparse), 1)])
        for v in codes:
            if sparse:
                fields.append((int(v != 0), 1))
            if v or not sparse:
                fields.append((v, width))
    z = 0
    for v, n in reversed(fields):
        assert 0 <= v < 1 << n
        z = (z << n) + v
    digits = []
    while z:
        z, r = divmod(z, 85)
        digits.append(ABC[r])
    return ''.join(reversed(digits))


def decode(s, w):
    z = 0
    for c in s:
        z = 85*z + ABC.index(c)

    def take(n):
        nonlocal z
        z, v = divmod(z, 1 << n)
        return v

    out = 0
    for j in range(take(10)):
        if j % 64 == 0:
            base, width, sparse = take(w), take(5), take(1)
        v = take(width) if not sparse or take(1) else 0
        v = v if v < 2 else v+base
        assert v < 1 << w
        out |= v << (j*w)
    assert not z
    return out


def compact(source):
    lines = []
    w = None
    for line in source.splitlines(keepends=True):
        if 'heads j :=' in line:
            w = 28
        if 'body j :=' in line:
            w = 21
        frame = ' : Frame := ' in line
        if w or frame or ' : Charges := ' in line:
            def repl(m):
                if frame and m.start() == line.index('0x'):
                    return m[0]
                x = int(m[0], 16)
                if x.bit_length() < 160:
                    return m[0]
                bits = w or 19
                s = encode(x, bits)
                token = f'(eval% directWord {bits} "{s}")'
                # Keep the ordinary literal when the package's base85 pass wins.
                return token if len(token)*32 < x.bit_length()*5 else m[0]
            line = re.sub('0x[0-9a-f]+', repl, line)
        lines.append(line)
    return IMPORT + ''.join(lines)


def restore(source):
    assert source.startswith(IMPORT)
    return TOKEN.sub(lambda m: hex(decode(m[2], int(m[1]))), source[len(IMPORT):])


def replay(folder, lean):
    if lean:
        print('import LateDirectCodec\nopen Uniform2754.LateProduct.Fast.Bank')
        print('set_option Elab.async false')
    old = hashlib.sha256()
    before = after = count = 0
    for suffix in ['Tables', *(f'Frames{n}' for n in range(7, 29))]:
        text = (folder/f'LateDirect{suffix}.lean').read_text()
        raw = restore(text)
        assert compact(raw) == text
        if lean:
            for m in TOKEN.finditer(text):
                print(f'example : {m[0]} = {hex(decode(m[2], int(m[1])))} := rfl')
        old.update(raw.encode())
        before += len(raw.encode())
        after += len(text.encode())
        count += len(TOKEN.findall(text))
    assert old.hexdigest() == '8ed85294c5aacdb32af4c4536d12d880c6260cffd75e6d6b2f94240ed6310221'
    if lean:
        return
    print(old.hexdigest())
    print(f'{count} packed literals, {before} -> {after} source bytes excluding decoder')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='emit Lean equality checks')
    replay(Path(__file__).resolve().parents[3]/'src', parser.parse_args().lean)
