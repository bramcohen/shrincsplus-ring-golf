"""Transform the reviewed ReaderStride replay to share common suffixes."""
from hashlib import sha256
import sys

data = sys.stdin.buffer.read()
assert sha256(data).hexdigest() == 'd5e893ddb567a51edfbad7d44d1238c4257e05cc9a9d51f3ad3c7839ad77b4ae'
s = data.decode()
for old, new in [
    ("def batch(keys,edges,guard):", """def batch(keys,edges,guard,stage4,mode):
    assert mode in ('single','store','reuse')"""),
    ('    bank = {s:[guard', '''    bank = {} if mode == 'reuse' else {s:[guard'''),
    ('for j in reversed(range(11)):', '''for j in reversed(range(5 if mode == 'reuse' else 11)):'''),
    ("            stats['contractions'] += 1", """            address = shape,k,x,y,m,role,older
            if j == 4 and mode == 'reuse':
                stats['stage4hit'] += 1
                return stage4[address]
            stats['contractions'] += 1"""),
    ('            return top,((acc >> (B*13)) & panels) + flat*ONES51', '''            ans = top,((acc >> (B*13)) & panels) + flat*ONES51
            if j == 4 and mode == 'store':
                assert address not in stage4
                stage4[address] = ans
            return ans'''),
    ('''    for i in (0,7,14,19,26):
        for key,roots in batch(keys[i:i+(5 if i == 14 else 7)],edges,guard):''','''    paired = range(12,26)
    for q in paired:
        r,s = [C.cell_inputs(q,u,C.page(f'Cell{q}_{u}Defs'))[0] for u in (16,32)]
        assert {k:v for k,v in r.items() if k[0]>=4} == {k:v for k,v in s.items() if k[0]>=4}
    batches = [('single',[(q,16) for q in (9,10,11,26,27)])]
    for q0 in (12,19):
        for u,mode in ((16,'store'),(32,'reuse')):
            batches.append((mode,[(q,u) for q in range(q0,q0+7)]))
    assert sorted(keys) == sorted(k for _,group in batches for k in group)
    stage4 = {}
    for i,(mode,group) in enumerate(batches):
        if mode == 'store':
            stage4.clear()
        for key,roots in batch(group,edges,guard,stage4,mode):''')]:
    assert s.count(old) == 1, old
    s = s.replace(old,new)
sys.stdout.write(s)
