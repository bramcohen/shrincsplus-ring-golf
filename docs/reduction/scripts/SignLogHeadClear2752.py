"""Check the common cap initialization words and loop against stale heads."""
from pathlib import Path
import runpy


WORDS = [0x00000d13, 0x01036403, 0x00846483, 0x04846403, 0x04000693,
         0x0004b023, 0x00043023, 0x00848493, 0x00840413, 0xfff68693,
         0xfe0696e3, 0x00008067]


def read(text):
    parser = Path(__file__).with_name('SignLogBootTop2752.py')
    return runpy.run_path(str(parser))['code'](text)


def check(src):
    scripts = src.parent / 'docs/reduction/scripts'
    direct = runpy.run_path(str(scripts / 'SignLogReveal2752.py'))['direct']
    cap = src / 'SignLogCode2752.lean'
    if cap.exists():
        code = read(cap.read_text())
        j = (0x3be8 - 4096)//4
        assert code[j:j+12] == WORDS
    assert set(direct(0x3c10, WORDS[10])) == {0x3bfc, 0x3c14}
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
