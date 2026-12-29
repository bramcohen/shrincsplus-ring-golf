"""Check the bounded ordinary windows between the first hash and the first save."""
from pathlib import Path
import runpy


def check(src):
    scripts = src.parent / 'docs/reduction/scripts'
    read = runpy.run_path(str(scripts / 'SignLogBootTop2752.py'))['code']
    direct = runpy.run_path(str(scripts / 'SignLogReveal2752.py'))['direct']
    old = read((src / 'SignImage2752.lean').read_text())
    new = read((src / 'SignLogImage2752.lean').read_text())

    def check_walk(start, length, spans):
        todo = {start}
        seen = set()
        for _ in range(length):
            nxt = set()
            for p in todo:
                assert 0x3000 <= p < 0x6000 and p % 4 == 0
                j = (p - 4096)//4
                assert old[j] == new[j] and new[j] != 0x73
                seen.add(p)
                nxt.update(direct(p, new[j]))
            todo = nxt
        assert seen == {p + 4*i for p, n in spans for i in range(n)}
        return todo

    for l, base in enumerate((0x3954, 0x4428, 0x4f2c)):
        tip = base + 4*65
        final = tip + (188 if l else 124)
        reduce = base + 4*(115 if l else 99) + 60
        store = reduce + 40
        if l:
            assert check_walk(tip+124, 15, [(tip+124, 15)]) == {tip+184}
            assert new[(tip+184-4096)//4] == 0x73
        assert check_walk(final, 13, [(final, 3), (reduce, 10)]) == {store}
        check_walk(store, 23, [(store, 23), (store+108, 6), (base+72, 1)])
        print(f'HT{l}: {1 + bool(l)} queries, 13 parser words, 30 save addresses at {store:#x}')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
