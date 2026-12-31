"""Compare the W23 serialized marked rows to direct W19 signed corner counts."""
from base64 import b85decode
from collections import Counter
from hashlib import sha1,sha256
from itertools import product
from pathlib import Path
import re,runpy,subprocess,tempfile

with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / 'MarkStripe2752.py'
    path.write_bytes(subprocess.check_output([
        'git', 'show',
        '2c958aae7382c8e92f851c210ff5c0e336e76c28:docs/reduction/scripts/MarkStripe2752.py',
    ]))
    mod = runpy.run_path(str(path))
source=subprocess.check_output(['git','show','315d20a4c:src/Alias29Alphabet.lean'])
print('alphabet blob',sha1(f'blob {len(source)}\0'.encode()+source).hexdigest())
payloads=[]
run=mod['run']
encoder=run.__globals__['b85encode']
def capture(raw):
    wrapped=encoder(raw)
    payloads.append(wrapped)
    return wrapped
run.__globals__['b85encode']=capture
run(source)
assert len(payloads)==3
total=0
for (name,n,r),payload in zip((('second',8,255),('middle',10,1445),
                               ('last',9,2025)),payloads,strict=True):
    word=int(re.search(rb'def '+name.encode()+rb' : Nat := (0x[0-9a-f]+)',source)[1],16)
    direct=Counter()
    for i in range(r):
        point=tuple((word>>(16*i+4*j))%16 for j in range(4))
        assert max(point)<n-1
        for corner in product(*((p,n-1) for p in point)):
            direct[corner]+=(-1)**corner.count(n-1)
    decoded=b85decode(payload)
    seen={}
    cursor=0
    for point in product(range(n),repeat=3):
        length=decoded[cursor]
        cursor+=1
        for _ in range(length):
            code=int.from_bytes(decoded[cursor:cursor+2],'little')
            cursor+=2
            k=point+(code>>12,)
            assert k not in seen and k[-1]<n
            seen[k]=(-1 if code&2048 else 1)*(code%2048)
    assert not any(decoded[cursor:])
    assert dict(seen)=={k:v for k,v in direct.items() if v}
    assert all(seen.get(k,0)==direct[k] for k in product(range(n),repeat=4))
    print(name,n**4,len(seen),sha256(payload).hexdigest())
    total+=n**4
assert total==20657
print('checked',total)
