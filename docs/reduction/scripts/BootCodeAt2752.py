"""Price only literal proof subterms in the frozen boot projection."""
from pathlib import Path
from hashlib import sha256
import sys
import json

assert __debug__
folder = Path(sys.argv[1])
def read(key, digest):
    data = (folder/key).read_bytes()
    assert sha256(data).hexdigest() == digest
    return data.decode()

x = json.loads(read('ix.json','98b8f6709efc7ca8b307d389d4bdab6bfbb9917792a574b1cec2344e8a10b984'))
skip = set(read('skip.txt','bf92a6154f692ac2b734ef1837b478ba2ad20928ccd06ea884ac9198e0c07c13').split())
term = read('terminal.tsv','923ba86ba9394f26957c3773fd09bfa01d680a3fd5483eca8314f0ad3b43ede1')
skip.update(t.split()[2] for t in term.splitlines() if t.startswith('candidate'))
res = read('residual.tsv','d0696fd5f37de8b0187e37a05fff3e1d1fe2f034619fbce99885f6bfb15a0b98')
skip.update(t.split()[2] for t in res.splitlines() if t.startswith('candidate'))
names = read('names.tsv','327ca0f3daa4748a103daec05655318653712703dabecf403faaf94c6268e50d')
assert 'of_take' not in names and 'CodeAt' not in names
seen = set()
todo = ['SignLogBootComplete2752']
while todo:
    n = todo.pop()
    if n in x and n not in seen:
        seen.add(n)
        todo.extend(x[n][1])

k = 'CodeAt.of_take (by decide) (by decide) (by decide) rfl'
delta = len(''.join(k.split())) - len('CodeAt.wp (by decide) rfl')
total = 0
for n in sorted(seen-skip):
    if any(w in n for w in ['SaveTop','Top2752Scan','SignLogA5','SignLowerRange','RingReadTrace']):
        continue
    data = (folder/(n+'.lean')).read_bytes()
    assert len(data)==x[n][0]
    for i,line in enumerate(data.decode().splitlines(),1):
        if k in line and '--' not in line and '/-' not in line:
            print(n,i,sha256(data).hexdigest())
            total += 1
print(total,delta,(total-5)*delta-600)
