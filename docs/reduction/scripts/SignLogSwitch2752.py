"""Check the packed sign image sizes, change list and two HT3 code windows."""
import re
from pathlib import Path


SRC = Path(__file__).resolve().parents[3] / 'src'


def unpack(text):
    body = text.split('def code :', 1)[1].split('def ', 1)[0]
    result = []
    for count, values in re.findall(r'blocks 32 (\d+) \[([^\]]*)\]', body):
        for value in re.findall(r'0x[0-9a-fA-F]+', values):
            n = int(value, 16)
            for _ in range(int(count)):
                result.append(n & 0xffffffff)
                n >>= 32
            assert n == 0
    return result


def check():
    old = unpack((SRC / 'SignImage2752.lean').read_text())
    text = (SRC / 'SignLogCode2752.lean').read_text()
    new = unpack(text)
    assert (len(old), len(new)) == (7964, 8006)
    changed = [i for i, (a, b) in enumerate(zip(old, new)) if a != b]
    actual = text.split('def changed : List Nat := [', 1)[1].split(']', 1)[0]
    assert changed == [int(i) for i in actual.split(',')] and len(changed) == 134
    for pc, count in [(0x5b40, 77), (0x5c74, 17)]:
        start = (pc - 0x1000) // 4
        assert old[start:start + count] == new[start:start + count]
    assert '⟨code, Signer.payload⟩' in text
    total = 2856 + 4 * len(new) + 40960 + 114992
    assert total == 190832 < 32 * 2**20
    print(f'{len(changed)} changed words, 94 shared HT3 words, {total} bytes')


if __name__ == '__main__':
    check()
