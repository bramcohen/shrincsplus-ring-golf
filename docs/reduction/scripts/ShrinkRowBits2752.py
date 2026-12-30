"""Generate Lean table modules. Arguments are excluded source, output directory, row numbers."""
import hashlib
from pathlib import Path
import re
import sys


def compress(match):
    n, off, stream = (int(x, 0) for x in match.groups())
    o = [8*((off >> (8*i)) % 256) for i in range(14)]
    assert sorted(o) == o and o[0] == 0
    widths = [b-a for a,b in zip(o,o[1:])]*((n+1)*(n+2)//2)
    z = bits = 0
    s = stream
    for w in widths:
        v = s % (1 << w)
        s >>= w
        if not v:
            bits += 1
            continue
        t = (v & -v).bit_length()-1
        a = v >> (t+1)
        b = a.bit_length()
        assert t < 256 and b < 256
        z |= (1 + 2*t + 512*b + (a << 17)) << bits
        bits += 17+b
    assert s == 0
    recovered = cursor = 0
    tail = z
    for w in widths:
        if tail & 1:
            t, b = (tail >> 1) % 256, (tail >> 9) % 256
            v = (2*((tail >> 17) % (1 << b))+1) << t
            assert v < (1 << w)
            recovered += v << cursor
            tail >>= 17+b
        else:
            tail >>= 1
        cursor += w
    assert tail == 0 and recovered == stream
    return f'End.expand {n} ⟨{off:#x}, eval% ShrinkRowBits2752.read {n} {off:#x} {z:#x}⟩'


source,out = map(Path,sys.argv[1:3])
out.mkdir(exist_ok=True, parents=True)
for i in sys.argv[3:]:
    old = 'Uniform2754ChainCompactRows'+i
    new = 'Uniform2754ChainCompactBits'+i
    raw = (source/(old+'.lean')).read_bytes()
    text,n = re.subn(r'End.expand (\d+) ⟨(0x\w+), (0x\w+)⟩',compress,raw.decode())
    assert n == text.count('End.expand') > 0
    text = 'import ShrinkRowBits2752\n'+text
    (out/(new+'.lean')).write_text(text)
    print(i,hashlib.sha256(raw).hexdigest(),hashlib.sha256(text.encode()).hexdigest(),len(raw),len(text.encode()),n)
    if i in ('5','4'):
        audit = 'import '+old+'\n'+text.replace('.Page.Rows'+i,'.Page.Trial'+i)
        audit += f'''
namespace Uniform2754.ChainCompact.Page.Audit{i}
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
theorem sameBlob : Trial{i}.blob = Rows{i}.blob := rfl
theorem sameMatrix (k r m : ℕ) : Trial{i}.matrix k r m = Rows{i}.matrix k r m := by
  unfold Trial{i}.matrix Rows{i}.matrix
  rw [sameBlob]
#print axioms sameBlob
#print axioms sameMatrix
end Uniform2754.ChainCompact.Page.Audit{i}
'''
        (out/('ShrinkRowAudit'+i+'2752.lean')).write_text(audit)
