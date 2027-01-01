"""Check the logging image's reusable start of a tip draw."""
from pathlib import Path
import runpy


def check(src):
    scripts = src.parent / 'docs/reduction/scripts'
    read = runpy.run_path(str(scripts / 'SignLogBootTop2752.py'))['code']
    direct = runpy.run_path(str(scripts / 'SignLogReveal2752.py'))['direct']
    old = read((src / 'SignImage2752.lean').read_text())
    new = read((src / 'SignLogImage2752.lean').read_text())
    for layer, base in enumerate((0x3954, 0x4428, 0x4f2c)):
        tip = base + 4*65
        j = (tip-4096)//4
        assert old[j:j+31] == new[j:j+31] and new[j+30] == 0x73
        for i in range(30):
            p = tip + 4*i
            assert new[j+i] != 0x73 and set(direct(p, new[j+i])) == {p+4}
        for k in range(65):
            assert new[j-65+k] == old[j-65+k]
        todo = {base + 4*43}
        for _ in range(5):
            todo = {q for p in todo for q in direct(p, new[(p-4096)//4])}
        assert todo == {base + 4*(115 if layer else 99)}
        print(f'HT{layer} draw starts at {tip:#x}, ECALL at {tip+120:#x}')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
