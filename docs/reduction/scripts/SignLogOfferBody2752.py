"""Check the count loop, row bounds, refusal and return words at each level."""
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

    for entry, turn, mask, no, total, budget in (
        (0x27f8, 6, 0x2be4, 0x2770, 396, 386),
        (0x2dc0, 6, 0x3140, 0x2d38, 434, 353),
        (0x3324, 9, 0x371c, 0x3294, 397, 452),
    ):
        count = entry + 20
        last = count + 4*turn
        rows = last + 12
        refuse = mask + 16
        returns = {no+4, mask+12, refuse+24}
        for p in [no, no+4, *range(entry, refuse+28, 4)]:
            k = (p-4096)//4
            w = new[k]
            assert w == old[k] and w != 0x73
            if p in returns:
                assert w == 0x8067
                continue
            nexts = set(direct(p, w))
            if p == last-4:
                assert nexts == {count, last}
            elif p == last+4:
                assert nexts == {last+8, refuse}
            elif rows <= p < mask:
                assert nexts and all(p < q <= mask for q in nexts)
            elif p == mask+4:
                assert nexts == {mask+8, refuse}
            elif p == refuse+16:
                assert nexts == {no, refuse+20}
            else:
                assert nexts == {p+4}
        cap = 3146 + 20*total + budget
        assert cap <= 12179
        print(f'Entry {entry:#x}, {(mask-rows)//4} row words, {cap} cycles')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
