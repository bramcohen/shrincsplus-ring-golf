"""Combine both ten-cell runs into one wide pair without sorting loads."""
from hashlib import sha256
import sys
s=sys.stdin.read()
run=sys.argv[1]=='run'
wanted='c28c760db532ff1c2ccd5a2f8f6a0ffa62e187aa18b97ce5761f3faa8e003355' if run else '78e51462ef2664113784b3e5f739ed9f1603e40fc8fa4bd7d6af19883bebdf2c'
assert sha256(s.encode()).hexdigest()==wanted
i=s.index('    batches = []')
j=s.index('    assert sorted(keys)',i) if run else s.index('    saved = set()',i)
s=s[:i]+'''    qs=list(range(12,26))
    batches=[('store',[(q,16) for q in qs+[9,10,11,26,27]]),
             ('reuse',[(q,32) for q in qs])]
'''+s[j:]
print(s,end='')
