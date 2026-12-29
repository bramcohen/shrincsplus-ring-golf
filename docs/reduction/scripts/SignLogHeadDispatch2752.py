"""Execute both shared dispatch paths on the installed words."""
from pathlib import Path
import runpy


def execute(words, r, mem, pc):
    for n in range(1, 14):
        w = words[(pc - 4096)//4]
        op, dest, f = w & 127, (w >> 7) & 31, (w >> 12) & 7
        a, b, imm = r[(w >> 15) & 31], r[(w >> 20) & 31], w >> 20
        if op == 3 and f == 6:
            r[dest] = mem[a + imm]
        elif op == 99 and f in (0, 1):
            assert w >> 31 == dest % 2 == 0
            if (a == b) != bool(f):
                pc += (w >> 25)*32 + dest
                continue
        elif op == 103 and dest == f == 0:
            return n, (a + imm) & ~1
        elif op == 19 and f in (0, 1):
            r[dest] = a << imm if f else a + imm
        elif op == 51 and f == w >> 25 == 0:
            r[dest] = a + b
        elif op == 35 and f == 2:
            mem[a + (w >> 25)*32 + dest] = b & 0xffffffff
        else:
            raise AssertionError(hex(pc))
        pc += 4
        if pc == 0x3c78:
            return n, pc
    raise AssertionError("step budget")


def check(src):
    read = runpy.run_path(str(Path(__file__).with_name('SignLogHeadClear2752.py')))['read']
    words = read((src/'SignLogCode2752.lean').read_text())
    root, child, supplier, base, link, node = 40960, 41024, 50000, 60000, 70028, 80000
    for label in range(256):
        head = base + 4*label
        for cursor in (0, link):
            for value in (0, node):
                for deep in (False, True):
                    r = list(range(32))
                    r[1], r[4], r[6], r[8], r[20] = 9000, root, root+64*deep, child, supplier
                    mem = {supplier+24: label, root+28: cursor, child+8: base, cursor or head: value}
                    expected = mem.copy()
                    if value and not deep:
                        expected[root+28] = node+28
                    n, pc = execute(words, r, mem, 0x3c18)
                    assert mem == expected
                    if deep:
                        assert (n, pc, r[21]) == (3, 9000, label)
                    elif value:
                        assert (n, pc, r[16]) == (10 if cursor else 13, 9020, node+32)
                    else:
                        assert (n, pc) == (7 if cursor else 10, 9048)
        for deep in (False, True):
            r = list(range(32))
            r[1], r[4], r[6], r[16] = 9000, child, root, label
            mem = {child+20: root+64*deep, child: 1024, child+8: base, head: node}
            old = mem.copy()
            n, pc = execute(words, r, mem, 0x3c54)
            assert mem == old and r[9] == mem[child+20]
            if deep:
                assert (n, pc, r[16]) == (4, 9000, 1024)
            else:
                assert (n, pc, r[16:20]) == (7, 0x3c78, [node, 256, head, 4*label])
    print('256 labels, 2048 scan and 512 append dispatches')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3]/'src')
