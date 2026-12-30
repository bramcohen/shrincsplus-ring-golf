"""Check the offer and refusal accounting for all reachable PAD values."""
from pathlib import Path
import re


def check():
    src = Path(__file__).resolve().parents[3] / 'src'
    code = (src / 'SignLogHeapRows2752.lean').read_text()
    code = code.split('def schedule', 1)[1].split('def modulus', 1)[0]
    for name, m, blocks, cycles in (
        ('ht2', 1328199, 1530327, 664545366),
        ('ht1', 1090041, 1293081, 600436712),
        ('ht0', 1100000, 1296448, 618190368),
    ):
        row = code.split('| .' + name + ' =>')[1].split('| .')[0]
        records = []
        for stop, cap in re.findall(r'j < (\d+) then \(\d+,(\d+)\)', row):
            records.extend([int(cap)] * (int(stop)-len(records)))
        assert records[::2] == records[1::2] and records[:2] == [0, 0]
        c = records[2]
        total = sum(records)
        squares = sum(v*v for v in records[::2])
        assert 2*total + m == blocks
        assert 11*(squares-c*c)+5120*c+764*total+206*m+14*65536 == cycles
        print(name, total, squares, blocks, cycles)
    for f in range(14):
        for drawn in (0, 1):
            charge = 206 + drawn*65536
            assert charge <= 206 + (14-f)*65536
            if f+drawn < 14:
                assert charge + (14-f-drawn)*65536 == 206 + (14-f)*65536
            assert f+drawn < 2**64
    for m in (1328199, 1090041, 1100000):
        bound = 9000000 + 2830000000 + 12244*m
        assert bound + 1000000 < 2**36
        print(f'{m} slots, coarse fuel {bound}')


if __name__ == '__main__':
    check()
