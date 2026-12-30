"""Compare the owner menu and stub windows and count instruction paths."""
from pathlib import Path
import runpy


def check(src):
    read = runpy.run_path(str(src.parent / 'docs/reduction/scripts/SignLogBootTop2752.py'))['code']
    old, new = (read((src / f'{name}2752.lean').read_text()) for name in ('SignImage', 'SignLogCode'))
    sites = (0x789c, 0x8080, 0x88e4)
    windows = [(0x6da8, 239)] + [(p, 25) for p in sites]
    for start, count in windows:
        j = (start - 4096) // 4
        assert j + count <= min(len(old), len(new))
        assert old[j:j+count] == new[j:j+count]
        assert not any(start <= pc < start + 4*count for pc in (0x136c, 0x8ce8))

    def word(pc):
        return new[(pc - 4096) // 4]

    def target(pc):
        w = word(pc)
        if w & 127 == 0x63:
            return pc + ((w >> 7 & 1) << 11) + ((w >> 25 & 63) << 5) + ((w >> 8 & 15) << 1) - (w >> 31 << 12)
        assert w & 127 == 0x6f
        return pc + (w & 0xff000) + ((w >> 20 & 1) << 11) + ((w >> 21 & 1023) << 1) - (w >> 31 << 20)

    controls = {pc: word(pc) & 127 for pc in range(0x6da8, 0x7164, 4)
                if word(pc) & 127 in (0x63, 0x67, 0x6f, 0x73)}
    assert {pc: target(pc) for pc, op in controls.items() if op in (0x63, 0x6f)} == {
        0x6e2c: 0x6f50, 0x6e7c: 0x6ebc, 0x6eb8: 0x7028, 0x6ee4: 0x6f24,
        0x6f20: 0x7028, 0x6f4c: 0x7028, 0x6f5c: 0x6e00, 0x70d4: 0x713c,
        0x713c: 0x714c, 0x714c: 0x70d8}
    assert [pc for pc, op in controls.items() if op == 0x67] == [0x7024, 0x7160]
    assert [pc for pc, op in controls.items() if op == 0x73] == [0x6fbc, 0x70a4, 0x7110]
    for p in sites:
        assert [word(p + 4*j) for j in range(25)] == [word(sites[0] + 4*j) for j in range(25)]
    def rank(p):
        if p < 0x7028 or p >= 0x7164:
            return 0
        if p < 0x70d8:
            return 7 + (0x70d8 - p)//4
        if p <= 0x713c:
            return 7 + (0x713c - p)//4
        return (0x7164 - p)//4

    for pc in range(0x7028, 0x7164, 4):
        op = word(pc) & 127
        if op == 0x67:
            assert rank(pc) == 1
        else:
            if op in (0x63, 0x6f):
                assert rank(pc) <= rank(target(pc)) + 1
            if op != 0x6f:
                assert rank(pc) <= rank(pc+4) + 1
    for degree in range(8):
        chain = 31 + 1 + 12 + 7*(14+1+10) + sum(2 + 3*(degree == j) for j in range(8)) + 5
        assert chain == 243
    side = [12 + 4]
    for misses in range(3):
        side.append(12 + 9 + 2*11 + misses*(15+chain) + 11 + chain + 4)
    assert max(side) == 817
    assert 22 + 2*max(side) + 23 + 1 + 26 == 1706
    print('314 identical words, 243 steps per chain, at most 1706 menu steps')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
