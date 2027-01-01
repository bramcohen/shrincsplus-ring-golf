"""Check all ordinary successors reachable from three reveal routines."""
import runpy
from pathlib import Path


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
    read = runpy.run_path(str(src.parent / 'docs/reduction/scripts/SignLogBootTop2752.py'))['code']
    old = read((src / 'SignImage2752.lean').read_text())
    new = read((src / 'SignLogImage2752.lean').read_text())
    todo = [0x1d68, 0x1f0c, 0x2054]
    seen = set()
    while todo:
        pc = todo.pop()
        if pc in seen:
            continue
        seen.add(pc)
        assert pc >= 4096 and pc % 4 == 0
        j = (pc-4096)//4
        assert old[j] == new[j], hex(pc)
        todo.extend(direct(pc, old[j]))
    headers = {0x1d68, 0x1f0c, 0x2054}
    interior = seen - headers
    assert len(interior) == 301
    for p in seen:
        assert set(direct(p, old[(p - 4096)//4])) <= interior
    ranges = []
    for p in sorted(seen):
        if not ranges or ranges[-1][1] != p:
            ranges.append([p,p+4])
        else:
            ranges[-1][1] += 4
    print(len(seen), [(hex(a),hex(b),(b-a)//4) for a,b in ranges])


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
