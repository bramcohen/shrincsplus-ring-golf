"""Check the no-query suffix and branch destinations at initial scan."""
from pathlib import Path
import runpy


def check(src):
    read = runpy.run_path(str(src.parent / 'docs/reduction/scripts/SignLogBootTop2752.py'))['code']
    direct = runpy.run_path(str(src.parent / 'docs/reduction/scripts/SignLogReveal2752.py'))['direct']
    image = read((src / 'SignLogImage2752.lean').read_text())
    def word(pc):
        return image[(pc-4096)//4]
    pcs = list(range(0x11cc, 0x1238, 4)) + [0x1368]
    assert len(pcs) == 28
    for pc, target in zip(pcs, pcs[1:]):
        assert direct(pc, word(pc)) == [target]
    assert word(0x11d4) == 0x00013c83
    assert word(0x11d8) == 0x02000d37
    assert all(((word(pc) >> 7) & 31) not in (25, 26) for pc in pcs[4:-1]
               if word(pc) & 127 != 0x23)
    assert word(0x1368) & 0x1fff07f == (26 << 20 | 25 << 15 | 6 << 12 | 0x63)
    assert direct(0x1368, word(0x1368)) == [0x1238, 0x136c]
    print('28 ordinary steps from 0x11cc, x25 = 0 < x26 = 2^25, first scan at 0x1238')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
