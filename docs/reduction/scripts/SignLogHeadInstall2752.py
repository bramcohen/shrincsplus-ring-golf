"""Validate the three complete capped installer slices and their frame geometry."""
from pathlib import Path
import re
import runpy


def check(src):
    read = runpy.run_path(str(Path(__file__).with_name('SignLogHeadClear2752.py')))['read']
    words = read((src/'SignLogCode2752.lean').read_text())
    rows = (src/'SignLogHeapRows2752.lean').read_text().split('def part')[0]
    for i, (start, end, count, capacity) in enumerate((
            (0x3780, 0x3954, 1024, 11800), (0x4224, 0x4428, 1984, 9270),
            (0x4d50, 0x4f2c, 1024, 10988))):
        block = words[start//4-1024:end//4-1024]
        body = rows.split(f'| .ht{i} =>')[1].split(']')[0]
        assert block == [int(x, 16) for x in re.findall('0x[0-9a-f]+', body)]
        call = block[-4]
        assert call & 0xfff == 0xef
        offset = (-(call >> 31)*1048576 + (call & 0xff000)
                  + ((call >> 20) & 1)*2048 + ((call >> 21) & 1023)*2)
        assert end - 16 + offset == 0x3be8
        assert block[-6:-4] == [0x30213, 0x393]
        assert block[-3] == 0x08300d93
        assert (block[-2] & ~4095) + (block[-1] >> 20) - 4096 == 0x92000 + 64*(count-1)
        left = 0xc0000 + capacity*32
        right = left + capacity*72
        assert left % 8 == right % 8 == 0
        assert 0x92000 + 64*count <= left and left+512 <= right and right+512 < 2**24
        print(f'HT{i} heads {left:#x}, {right:#x}, ceiling {403 + 74*(count-1)} cycles')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3]/'src')
