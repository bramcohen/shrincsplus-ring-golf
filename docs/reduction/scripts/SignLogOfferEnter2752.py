"""Check the three lower offer entrances and their miss paths."""
from pathlib import Path
import runpy


def check(src):
    scripts = src.parent / 'docs/reduction/scripts'
    read = runpy.run_path(str(scripts / 'SignLogBootTop2752.py'))['code']
    direct = runpy.run_path(str(scripts / 'SignLogReveal2752.py'))['direct']
    old = read((src / 'SignImage2752.lean').read_text())
    cap = src / 'SignLogCode2752.lean'
    new = read((cap if cap.exists() else src / 'SignLogImage2752.lean').read_text())
    for base, callback in ((0x3d20, 0x2648), (0x4834, 0x2c10), (0x5338, 0x316c)):
        j = (base-4096)//4
        assert [i for i in range(58) if old[j+i] != new[j+i]] == [35]
        assert set(direct(base+4, new[j+1])) == {base+8, base+55*4}
        for p, n in ((base+8, 20), (base+55*4, 3), (callback, 18)):
            for i in range(n):
                pc = p+4*i
                k = (pc-4096)//4
                assert 0x2060 <= pc < 0x6000 and old[k] == new[k]
                if i+1 < n:
                    assert new[k] != 0x73 and direct(pc, new[k]) == [pc+4]
                elif p == callback:
                    assert new[k] == 0x73
                else:
                    assert new[k] & 127 == 103
        print(f'Offer {base:#x}, packet {callback:#x}, miss and call windows pass')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
