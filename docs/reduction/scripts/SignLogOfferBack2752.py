"""Check the status-four change and the shared lower callback suffixes."""
from pathlib import Path
import runpy


def check(src):
    scripts = src.parent / 'docs/reduction/scripts'
    read = runpy.run_path(str(scripts / 'SignLogBootTop2752.py'))['code']
    direct = runpy.run_path(str(scripts / 'SignLogReveal2752.py'))['direct']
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
