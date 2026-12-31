"""Conservative duplicated body cost for the two flatten inductions."""
from hashlib import sha256
from pathlib import Path
import sys
import re

assert __debug__
p = Path(sys.argv[1])
def check(file,d):
    s = (p/file).read_bytes()
    assert sha256(s).hexdigest()==d
    return s.decode().splitlines()
names = check('names.tsv','327ca0f3daa4748a103daec05655318653712703dabecf403faaf94c6268e50d')
labels = {l.split()[2] for l in names if l.startswith('label ')}
for key,d,ranges in [
    ('Valid','e180e155d090e09c57e9a5b59ae1295d0172f94348b5563d9354ab4cd91e700d',[(140,225),(231,262)]),
    ('Confluence','7ec0739cc4a344fb5dcdc5de3f047eee14f618b39e04ac1e282b74af9f3dc1c5',[(517,604),(613,639)])]:
    src = check('Top2752Recovery'+key+'.lean',d)
    s = '\n'.join(l for a,b in ranges for l in src[a-1:b])
    assert '--' not in s and '/-' not in s and 'theorem' not in s
    s = re.sub(r"\w+'?",lambda m:'' if m[0] in labels else m[0],s)
    n = len(''.join(s.split()).encode())
    print(key,n,n-3900)
