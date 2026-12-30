"""Check closure and the first-stop suffix from the HT3 return."""
from pathlib import Path
import runpy


def check(src):
    scripts = src.parent / 'docs/reduction/scripts'
    direct = runpy.run_path(str(scripts / 'SignLogReveal2752.py'))['direct']
    read = runpy.run_path(str(scripts / 'SignLogBootTop2752.py'))['code']
    new = read((src / 'SignLogImage2752.lean').read_text())
    old = read((src / 'SignImage2752.lean').read_text())
    body = set(range(0x1018, 0x11a4, 4))
    helper = set(range(0x1460, 0x1564, 4))
    assert max(0x58000, 163440, 0x18f0, 4160) <= 0x70010 == 0x70000 + 2*8
    assert 0x70000 + 69*24 == 0x70678
    assert 0x70678 + (144-69)*24 == 0x70d80 < 0x710e0
    calls = []
    for p in sorted(body | helper):
        j = (p-4096)//4
        word = new[j]
        assert word == old[j]
        op = word & 127
        if op == 103:
            assert p in helper and word == 0x8067
            continue
        if op not in (35, 99) and (word >> 7) & 31 == 1:
            assert op == 111 and p+4 in body
            calls.append(p)
        elif p in body:
            assert set(direct(p, word)) <= body
        assert set(direct(p, word)) <= body | helper
        assert (word == 0x73) == (p == 0x11a0)
    assert calls == [0x109c, 0x10d4, 0x10fc, 0x1110]
    for p in range(0x11a4, 0x11cc, 4):
        assert direct(p, new[(p-4096)//4]) == [p+4]
    print('164 words, four helper calls, one hash, ten steps to 0x11cc')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
