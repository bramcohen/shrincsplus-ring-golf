"""Replay the capped resume, including the helper and scan guard."""
from pathlib import Path
import runpy


def signed(n, width):
    return n - (n >> (width-1))*(1 << width)


def replay(code, paid, ix):
    r = list(range(32))
    r[2] = 0x18d0
    m = {0x18d0: ix, 0x18d8: paid, 0x18e0: 42, 0x18e8: 761,
         48: 3, 56: 4, 64: 5, 72: 6}
    path = []
    pc = 0x11cc
    while pc not in (0x1238, 0x136c):
        assert len(path) < 33
        path.append(pc)
        w = code[(pc-4096)//4]
        op, f, rd = w & 127, (w >> 12) & 7, (w >> 7) & 31
        x, y = r[(w >> 15) & 31], r[(w >> 20) & 31]
        imm = signed(w >> 20, 12)
        target, value = pc+4, None
        if op == 3 and f in (3, 6):
            value = m[x+imm] & ((1 << (64 if f == 3 else 32))-1)
        elif op == 0x37:
            value = signed(w & ~4095, 32)
        elif op == 0x13 and f in (0, 1):
            value = x + imm if f == 0 else x << imm
        elif op == 0x33 and f == 0 and w >> 25 == 32:
            value = x - y
        elif op == 0x23 and f == 3:
            m[x + signed((w >> 25)*32 + rd, 12)] = y
        elif op == 0x6f:
            value = target
            target = pc + (-(w >> 31)*1048576 + (w & 0xff000)
                           + ((w >> 20) & 1)*2048 + ((w >> 21) & 1023)*2)
        elif op == 0x67 and f == 0:
            value, target = target, (x + imm) & ~1
        elif op == 0x63 and f == 6:
            if x < y:
                target = pc + (-(w >> 31)*4096 + (rd & 1)*2048
                               + ((w >> 25) & 63)*32 + (rd & 30))
        else:
            raise AssertionError(hex(pc))
        if value is not None and rd:
            r[rd] = value % (1 << 64)
        pc = target
    assert path == (list(range(0x11cc, 0x11dc, 4)) + list(range(0x3bd4, 0x3be8, 4))
                    + list(range(0x11dc, 0x1238, 4)) + [0x1368])
    assert len(path) == 33
    assert r[8:10] == [42, 761] and r[25:27] == [ix, 2**25-paid*2**21]
    assert [m[x] for x in range(4096+24, 4096+64, 8)] == [3, 4, 5, 6, 0]
    assert pc == (0x1238 if ix < r[26] else 0x136c)


def check(src):
    read = runpy.run_path(str(Path(__file__).with_name('SignLogHeadClear2752.py')))['read']
    words = read((src/'SignLogCode2752.lean').read_text())
    for paid in range(15):
        limit = 2**25 - paid*2**21
        for ix in (0, limit-1, limit):
            replay(words, paid, ix)
    print('45 resumes, 33 ordinary instructions each, no hash calls')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3]/'src')
