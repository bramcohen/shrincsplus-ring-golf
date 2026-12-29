"""Check the isolated seek window and symbolic row cost inequalities."""
from pathlib import Path
import runpy


def check(src):
    scripts = src.parent / 'docs/reduction/scripts'
    read = runpy.run_path(str(scripts / 'SignLogBootTop2752.py'))['code']
    direct = runpy.run_path(str(scripts / 'SignLogReveal2752.py'))['direct']
    old = read((src / 'SignImage2752.lean').read_text())
    new = read((src / 'SignLogImage2752.lean').read_text())
    for layer, base in enumerate((0x3954, 0x4428, 0x4f2c)):
        exits = set()
        for i in range(65):
            p = base + 4*i
            j = (p-4096)//4
            assert old[j] == new[j] and new[j] != 0x73
            for dest in direct(p, new[j]):
                assert dest % 4 == 0
                if not base <= dest < base + 4*65:
                    exits.add((dest-base)//4)
        assert exits == {65, 115 if layer else 99, 175 if layer else 159}, exits
        print(f'HT{layer} seek exits {sorted(exits)}')
    assert max(9, 11, 13, 14) + 1 + 5 == 20
    assert 11 + 4 <= 20 and 6 + 9 + 1 + 5 == 21


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
