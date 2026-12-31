"""Price only repeated word literals in the frozen boot projection."""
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

import re
from collections import Counter

assert ' Word ' not in names and ' toNat ' not in names
counts = Counter()
for n in sorted(seen-skip):
    if n.startswith(('Top2752Scan','SignLogA5','SignLogBootPair','SignLogHeapSchedule',
                     'SignLogHT3WalkMatchInsert','SignLogHT3JoinMatch','SignLowerRange',
                     'RingReadTrace','SignSaveTop')):
        continue
    raw = (folder/(n+'.lean')).read_text()
    assert not re.search(r'\brvtn\d+\b',raw)
    raw = re.sub(r'/-.*?-/|--[^\n]*','',raw,flags=re.S)
    vals = re.findall(r'show\s*\((\d+)\s*:\s*Word\)\.toNat\s*=\s*\1\s+from\s+rfl',raw)
    if vals:
        print(n,*vals)
        counts.update(vals)
net = -200
for k,num in sorted(counts.items()):
    if num<5:
        continue
    assert 0<=int(k)<2**64
    delta = len(f'show({k}:Word).toNat={k}fromrfl')-len('rvtn'+k)
    gain = delta*num-90
    print(k,num,gain)
    net += gain
print(net)
