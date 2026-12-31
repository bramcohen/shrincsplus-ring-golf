"""Generate a PB Fuse replay with masking after the weighted sums."""
from hashlib import sha256
import subprocess

pin = '1ae4bcd6d4d188600f211ec576c11dc47422b052'
raw = subprocess.check_output(['git', 'show', pin + ':docs/reduction/scripts/ProductBatch2752.py'])
assert sha256(raw).hexdigest() == 'd6ad1a65449cc365fefa15cb850e364208dcd103fd5601c233b9385317274994'
s = raw.decode().replace('str(Path(__file__).resolve().parent)', "str(Path.cwd() / 'docs/reduction/scripts')")
s = s.replace("FUSE = '--fuse' in sys.argv", 'FUSE = True').replace('TOP_SHIFT = B*51','TOP_SHIFT = B*53')
s = s.replace('''                two = a + (a << B)
                return 0,b + ((two + (two << (2*B))) << TOP_SHIFT)''',
              '''                return 0,b + (a << TOP_SHIFT)''')
s = s.replace('''                    mask = C.PANEL*rep
                    if FUSE:
                        mask += ((R-1)*rep) << TOP_SHIFT
                        panel += top << TOP_SHIFT''',
              '''                    panel += top << TOP_SHIFT
                    sums = [panel,0,0,0]''')
s = s.replace('''                        panel += wt*((b >> (B*shift)) & mask)''',
              '''                        sums[shift] += wt*b
                    panel = sums[0]
                    if any(sums[1:]):
                        low = C.PANEL*rep
                        high = ((R**2-1)*rep) << TOP_SHIFT
                        stats['nonzero runs'] += 1
                        for shift in (1,2,3):
                            z = sums[shift]
                            if z:
                                stats['nonzero buckets'] += 1
                                panel += (z & high) + ((z >> (B*shift)) & low)''')
s = s.replace('off+51*B','off+TOP_SHIFT').replace('STRIDE-51*B','STRIDE-TOP_SHIFT')
assert s.count('sums[shift] += wt*b') == 1 and 'two = a' not in s and 'mask +=' not in s
print(s, end='')
