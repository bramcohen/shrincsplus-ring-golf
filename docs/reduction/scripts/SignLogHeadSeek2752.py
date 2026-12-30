"""Check the 65-word capped seek windows and simulate first descent."""
from pathlib import Path
import re
import runpy


def check(src):
    read = runpy.run_path(str(Path(__file__).with_name('SignLogHeadClear2752.py')))['read']
    words = read((src/'SignLogCode2752.lean').read_text())
    body = (src/'TopSeekCode.lean').read_text().split('def code :')[1].split(']')[0]
    orig = [int(x, 16) for x in re.findall('0x[0-9a-f]+', body)]
    assert len(orig) == 65
    for i, (pc, label, cut) in enumerate(((0x3954, 0x22c000ef, 512),
                                           (0x4428, 0xf58ff0ef, 1024),
                                           (0x4f2c, 0xc55fe0ef, 512))):
        code = orig.copy()
        if i:
            code[3], code[47], code[50], code[63] = 0x2a947863, 0x1100006f, 0x1040006f, 0x1d46f063
        code[38] = label
        assert words[pc//4-1024:pc//4-1024+65] == code
        r = [0]*32
        r[4] = r[6] = 0x92040
        k = j = 0
        while j != 65:
            assert 0 <= j < 18 and k < 200
            w = code[j]
            f, op = (w >> 12) & 7, w & 127
            dst, a, b = (w >> 7) & 31, r[(w >> 15) & 31], r[(w >> 20) & 31]
            k += 1
            if op == 99:
                if {0: a == b, 1: a != b, 7: a >= b}[f]:
                    j += ((w >> 25)*32 + dst)//4
                    continue
            elif op == 3:
                ix = (a - 0x92000)//64
                assert 1 <= ix <= cut and f == 6
                r[dst] = {4: 0, 8: 32, 16: (0x92000 + 128*ix if ix < cut else 0),
                          24: 0, 28: 0}[w >> 20]
            elif op == 19:
                imm = w >> 20
                r[dst] = {0: a+imm, 1: a << imm, 4: a ^ imm, 7: a & imm}[f]
            elif op == 51:
                assert f == 0
                r[dst] = a + b
            else:
                assert j == 17 and w == 0xfbdff06f
                j = 0
                continue
            j += 1
        assert r[4] == 0x92000 + 64*cut
        assert k == 13 + 18*(cut.bit_length()-2) + 6
        print(f'HT{i} reaches tip {cut} in {k} instructions')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3]/'src')
