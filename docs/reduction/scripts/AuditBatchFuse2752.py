"""Write a per-slot cross-check of the pinned ProductBatchFuse replay to stdout."""
from hashlib import sha256
from pathlib import Path
import subprocess

pin = '1ae4bcd6d4d188600f211ec576c11dc47422b052'
raw_source = subprocess.check_output(['git', 'show', pin + ':docs/reduction/scripts/ProductBatch2752.py'])
assert sha256(raw_source).hexdigest() == 'd6ad1a65449cc365fefa15cb850e364208dcd103fd5601c233b9385317274994'
for suffix, digest in [
        ('Columns', 'ac8be9f1d27eeada923d7d72782da855adc8d206fcabdaff74aab4fc47cf267b'),
        ('Targets', '4a2efe539dd55c1ac8b4b89283ac7b87ca10245bf30f8f97837a11bf5ce64f7d')]:
    helper = Path('docs/reduction/scripts') / ('Uniform2754WorkerThree' + suffix + '.py')
    assert sha256(helper.read_bytes()).hexdigest() == digest

s = raw_source.decode().replace('str(Path(__file__).resolve().parent)',"str(Path.cwd() / 'docs/reduction/scripts')")
s = s.replace('        used = set()', '        raw = {}\n        used = set()').replace('                merged = Counter()', '''                raw[i,k,d,h,w] = ans[1]
                merged = Counter()''')
s = s.replace('                        off = STRIDE*(x-start)','''                        off = STRIDE*(x-start)
                        exact = pay*C.ONES
                        top0 = pay
                        for m0,r0,l0,s0,t0 in raw[i,k,d,h,w]:
                            vv,pp = contract(shape,k,x,d-x,m0,r0,l0)
                            u0 = (vv >> (i*STRIDE)) & ((1<<STRIDE)-1)
                            assert u0 < 2**135
                            top0 += t0*u0
                            exact += t0*((pp >> (i*STRIDE+B*s0)) & C.PANEL)
                        trueSlot = exact + (top0 << TOP_SHIFT)
                        assert trueSlot == ((panel >> off) & ((1<<STRIDE)-1))
                        assert top0 == trueSlot >> TOP_SHIFT''')
s = s.replace('                        row = out.setdefault','''                        assert top0 == v
                        assert pair[1] & (R-1) == pair[0]
                        row = out.setdefault''')
assert s.count('assert trueSlot ==') == s.count('assert top0 == v') == 1
print(s, end='')
