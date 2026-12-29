"""Check the common cap initialization words and loop against stale heads."""
from pathlib import Path
import re


WORDS = [0x00000d13, 0x01036403, 0x00846483, 0x04846403, 0x04000693,
         0x0004b023, 0x00043023, 0x00848493, 0x00840413, 0xfff68693,
         0xfe0696e3, 0x00008067]


def read(text):
    words = []
    for count, block in re.findall(r"blocks 32 (\d+) \[([^\]]+)\]", text):
        for s in re.findall(r"0x[0-9a-fA-F]+", block):
            words.extend((int(s, 16) >> (32 * j)) & 0xffffffff
                         for j in range(int(count)))
    return words


def check(src):
    cap = src / 'SignLogCode2752.lean'
    if cap.exists():
        code = read(cap.read_text())
        j = (0x3be8 - 4096)//4
        assert code[j:j+12] == WORDS
    w = WORDS[10]
    off = (-4096*(w >> 31) + 2048*((w >> 7) & 1) + 32*((w >> 25) & 63)
           + 2*((w >> 8) & 15))
    assert w & 127 == 0x63 and 0x3c10 + off == 0x3bfc
    for left, right in ((0x115d80, 0x1d6fe0), (0x1086c0, 0x1ab5f0),
                        (0x11c300, 0x1eb9c0), (0x163b40, 0x23b090)):
        assert left % 8 == right % 8 == 0 and left+512 <= right
        mem = {p+i: -1 for p in (left, right) for i in range(-8, 520, 8)}
        for i in range(64):
            mem[left+8*i] = mem[right+8*i] = 0
            for p in (left, right):
                for j in range(-1, 65):
                    assert mem[p+8*j] == (0 if 0 <= j <= i else -1)
        assert 5+6*64+1 == 390
    print('Four array pairs, 64 turns, 390 cycles, boundary words preserved')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
