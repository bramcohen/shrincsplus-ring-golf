"""Replay the width dictionary and recover the original mask digest."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re

ABC = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+:;<=>?@^_`{|}~'
SRC = Path(__file__).resolve().parents[3] / 'src'


def read(text):
    n = 0
    for c in text:
        n = n * 85 + ABC.index(c)
    return n


def chunks(n):
    while n:
        n, word = divmod(n, 1 << 54)
        yield word


def replay(lean):
    source = (SRC / 'ShrinkMaskCut2752.lean').read_text()
    text = re.search(r'private def widthBook := "([^"]+)"', source)[1]
    assert len(text) == 511 * 9
    book = [read(text[i:i+9]) for i in range(0, len(text), 9)]
    assert max(book) < 1 << 54
    counts = Counter()
    digest = hashlib.sha256()
    if lean:
        print('import ShrinkMaskCut2752\nopen Alias29.PairLite.Tape.P1')
    masks = size = 0
    for path in sorted(SRC.glob('Uniform2754PairedLowWidthRun*.lean')):
        for token in re.findall(r'def mask : Nat := \(eval% MaskColumns.widthMask "([^"]+)"\)', path.read_text()):
            z = read(token)
            words = []
            while z > 1:
                z, k = divmod(z, 512)
                if k == 511:
                    z, word = divmod(z, 1 << 54)
                    assert word not in book
                else:
                    word = book[k]
                words.append(word)
            assert z == 1 and len(words) <= len(token)
            n = sum(word << (54*i) for i, word in enumerate(words))
            assert words == list(chunks(n))
            counts.update(words)
            masks += 1
            size += len(token)
            digest.update(f'{path.name} {hex(n)}\n'.encode())
            if lean:
                print(f'example : (eval% MaskColumns.widthMask "{token}") = {hex(n)} := rfl')
    assert book == sorted(counts, key=lambda x: (-counts[x], x))[:511]
    assert digest.hexdigest() == '5178e343a7ca6ce05c490b12b3474011f7553b07b5ae6ccede30119a4978cadc'
    if not lean:
        print(digest.hexdigest())
        print(f'{masks} masks, {size} payload bytes, {len(text)} dictionary bytes')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='emit numeral equality checks')
    replay(parser.parse_args().lean)
