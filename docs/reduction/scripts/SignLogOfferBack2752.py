"""Check the status-four change and the shared lower callback suffixes."""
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
    for base, right in ((0x3d20, 0x3c34), (0x4834, 0x4748), (0x5338, 0x524c)):
        j = (base-4096)//4
        assert old[j+35] == 0x04048a63 and new[j+35] == 0x04048863
        assert set(direct(base+140, new[j+35])) == {base+144, base+220}
        assert set(direct(base+180, new[j+45])) == {right, base+184}
        for start, n in ((22, 13), (36, 1), (37, 5), (47, 5), (39, 8), (49, 8)):
            todo = {base+4*start}
            for i in range(n):
                nxt = set()
                for p in todo:
                    if p == right:
                        assert start == 39 and i == 7
                        continue
                    k = (p-4096)//4
                    assert old[k] == new[k] and new[k] != 0x73
                    assert j+22 <= k < j+58
                    if i+1 < n:
                        nxt.update(direct(p, new[k]))
                todo = nxt
        print(f'Offer {base:#x}, refusal to {base+220:#x}, shared suffixes pass')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
