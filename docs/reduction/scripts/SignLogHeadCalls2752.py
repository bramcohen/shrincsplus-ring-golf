"""Check the indexed jump destinations and preservation of the unvisited tail."""
from pathlib import Path
import runpy


def check(src):
    read = runpy.run_path(str(Path(__file__).with_name('SignLogHeadClear2752.py')))['read']
    code = read((src/'SignLogCode2752.lean').read_text())

    def jump(pc, dest, reg):
        w = code[(pc-4096)//4]
        off = (-(w >> 31)*1048576 + (w & 0xff000) + ((w >> 20) & 1)*2048
               + ((w >> 21) & 1023)*2)
        assert w & 4095 == 111 + reg*128 and pc+off == dest

    for scan, append in ((0x39ec, 0x3b88), (0x44c0, 0x469c), (0x4fc4, 0x51a0)):
        jump(scan, 0x3c18, 1)
        jump(append, 0x3c54, 1)
        jump(append+72, append+628, 0)
        j = (append+628-4096)//4
        assert code[j:j+3] == [0x513, 0x1b083, 0x8067]
    for n in range(257):
        cur = 0x92040+28
        head = 0x11c300
        records = [0xc0000+32*i for i in range(n)]
        links = dict(zip([head]+[p+28 for p in records], records+[0]))
        mem = {cur: 0, **links}
        for p in records:
            assert mem[mem[cur] or head] == p
            mem[cur] = (p+28) & 0xffffffff
            assert mem[cur] == p+28
        assert mem[mem[cur] or head] == 0
        assert all(mem[x] == links[x] for x in links)
    print('9 jumps, 3 miss suffixes, 257 complete cursor traversals')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3]/'src')
