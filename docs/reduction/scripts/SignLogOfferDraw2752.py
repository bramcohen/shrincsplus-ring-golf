"""Check bounded execution windows and both shared routine placements."""
from pathlib import Path
import runpy


def direct(pc, word):
    op = word & 127
    if op == 0x73:
        assert word == 0x73
        return []
    assert op != 0x67
    sign = word >> 31
    if op == 0x6f:
        off = (-1048576*sign + (word & 0xff000) + 2048*((word >> 20) & 1)
               + 2*((word >> 21) & 1023))
        return [pc + off]
    if op == 0x63:
        off = (-4096*sign + 2048*((word >> 7) & 1) + 32*((word >> 25) & 63)
               + 2*((word >> 8) & 15))
        return [pc + off, pc + 4]
    return [pc + 4]


def check(src):
    scripts = src.parent / 'docs/reduction/scripts'
    read = runpy.run_path(str(scripts / 'SignLogHeadClear2752.py'))['read']
    old = read((src / 'SignImage2752.lean').read_text())
    cap = src / 'SignLogCode2752.lean'
    new = read((cap if cap.exists() else src / 'SignLogImage2752.lean').read_text())

    def window(start, size, steps):
        j = (start - 4096) // 4
        assert len(new[j:j+size]) == size
        assert old[j:j+size] == new[j:j+size]
        live = {start}
        for i in range(steps):
            follow = set()
            for p in live:
                assert start <= p < start+4*size and p % 4 == 0, (hex(start),size,i,hex(p))
                ins = new[(p-4096)//4]
                assert ins != 0x73
                if i+1 < steps:
                    assert ins & 127 != 103
                    follow.update(direct(p, ins))
            live = follow

    for p, n in ((0x151c, 18), (0x20b0, 15)):
        window(p, n, 0)
        for i in range(n):
            pc = p+4*i
            ins = new[(pc-4096)//4]
            assert ins != 0x73
            if ins & 127 == 103:
                assert ins == 0x8067
            else:
                assert all(p <= q < p+4*n for q in direct(pc, ins))
    for p, first, total in ((0x2690, 5, 396), (0x2c58, 5, 434), (0x31b4, 7, 397)):
        for off, size, steps in ((0, 58, 46), (184, 5, 5), (204, 5, 5),
                                 (224, 2, 2), (232, 5, 5), (252, 16, 7),
                                 (280, 7, 7), (308, 4, 4), (324, first, first),
                                 (324+4*first, 4, 4)):
            window(p+off, size, steps)
        assert 13+658+2393 <= 3070
        print(f'{p:#x} passed, split upper bound {3070+20*total}')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
