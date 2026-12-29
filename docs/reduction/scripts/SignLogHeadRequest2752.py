"""Replay both calls between completed reveal and the next builder."""
from pathlib import Path
import runpy


def check(src):
    read = runpy.run_path(str(Path(__file__).with_name('SignLogHeadClear2752.py')))['read']
    code = read((src/'SignLogCode2752.lean').read_text())
    for pc, target, shift in ((0x1e00, 0x41ec, 19), (0x1f64, 0x3748, 9)):
        args = code[(pc-4096)//4:(pc-4096)//4+4]
        assert args[:3] == [0x02013423, 0x81013583, (shift << 20) | 0x5d593]
        assert 0x18d0 + 40 == 0x18f8 and 0x18d0 + (args[1] >> 20) - 4096 == 4320
        call = args[3]
        assert call & 0xfff == 0xef and call >> 31 == 0
        offset = (call & 0xff000) + ((call >> 20) & 1)*2048 + ((call >> 21) & 1023)*2
        assert pc + 12 + offset == target
        print(f'{pc:#x} to {target:#x}, shift {shift}, link {pc+16:#x}, 4 cycles')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3]/'src')
