"""Check lower nonroot instruction paths without enumerating list lengths."""
from pathlib import Path
import runpy


def check(src):
    scripts = src.parent / 'docs/reduction/scripts'
    read = runpy.run_path(str(scripts / 'SignLogBootTop2752.py'))['code']
    direct = runpy.run_path(str(scripts / 'SignLogReveal2752.py'))['direct']
    old = read((src / 'SignImage2752.lean').read_text())
    new = read((src / 'SignLogImage2752.lean').read_text())
    for layer, base in enumerate((0x3954, 0x4428, 0x4f2c)):
        p = base + 4*(115 if layer else 99)
        pcs = {base + 4*i for i in range(65)} | {p + 4*i for i in range(60)}
        for pc in pcs:
            j = (pc-4096)//4
            assert 0x3000 <= pc < 0x6000 and old[j] == new[j]
        assert new[(p-4096)//4] == 0x24620063
        assert new[(p-4096)//4 + 13] == 0x73
        for start, length in ((1, 12), (14, 29), (54, 6)):
            todo = {p + 4*start}
            for _ in range(length):
                assert todo <= pcs
                assert all(new[(q-4096)//4] != 0x73 for q in todo)
                todo = {r for q in todo for r in direct(q, new[(q-4096)//4])}
            if start != 54:
                assert todo == {p + 4*(start+length)}
        print(f'HT{layer} matched at {p:#x}, all bounded windows pass')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
