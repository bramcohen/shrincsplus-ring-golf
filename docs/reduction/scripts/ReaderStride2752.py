"""Apply the two-stride experiment to a pinned copy of ProductBatch2752.py on stdin."""
from hashlib import sha256
import sys

data = sys.stdin.buffer.read()
assert sha256(data).hexdigest() == 'd6ad1a65449cc365fefa15cb850e364208dcd103fd5601c233b9385317274994'
s = data.decode()
for old,new in [
    ('B = 144','B = 142'),
    ('STRIDE = 72*B', '''STRIDE = 55*B
CELL = 64*B
C.BITS = B
C.SLOT = R-1
C.PANEL = R**48-1
C.ONES = C.PANEL//C.SLOT
C.ROUND = (2**68-1)*C.ONES
C.KEEP = (2**74-1)*C.ONES
C.LOW = (R**4-1)//C.SLOT
C.HIGH = (R**12-1)//C.SLOT * R**52'''),
    ("FUSE = '--fuse' in sys.argv", "FUSE = True"),
    ("        return C.padded(vec", "        assert vec[0] < 2**74\n        return C.padded(vec"),
    ('STRIDE*i','CELL*i'),
    ('(d+6)//6','(d+8)//8'),
    ('start+6','start+8'),
    ('d+1,6','d+1,8'),
    ('min(6,','min(8,'),
    ('str(Path(__file__).resolve().parent)', 'str(Path.cwd() / "docs/reduction/scripts")'),
    ('range(0,len(keys),6)','(0,7,14,19,26)'),
    ('keys[i:i+6]','keys[i:i+(5 if i == 14 else 7)]'),
    ('pair[0] < 2**76','pair[0] < 2**74'),
    ('                stats[\'edges\']', '''                assert acc.bit_length() <= 65462
                stats['edges']'''),
    ('                        p = (panel', '''                        stats['maxBits'] = max(stats['maxBits'],v.bit_length())
                        p = (panel''')]:
    assert old in s, old
    s = s.replace(old,new)
sys.stdout.write(s)
