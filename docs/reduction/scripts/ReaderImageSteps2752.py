"""Compare the two signer proof pairs after the bypass list."""
from pathlib import Path
import re
import sys
from hashlib import sha1, sha256


def decls(s):
    for mat in re.finditer('^(?:private |protected )?(?:theorem|lemma|def|abbrev|structure) ([^\\s(:{]+)([^\\n]*(?:\\n[ \\t][^\\n]*)*)', s, re.M):
        yield (mat[1], mat[0])


def norm(s):
    return re.sub('\\s+|SignerLog\\.|Signer\\.Narrow\\.', '', s)


def read(m):
    h, n = files[m]
    raw = (Path(sys.argv[2]) / h).read_bytes()
    assert sha1(b'blob ' + n.encode() + b'\x00' + raw).hexdigest() == h
    s = re.sub('/-.*?-/', '', raw.decode(), flags=re.S)
    print(m, h)
    return dict(decls(re.sub('--[^\\n]*', '', s)))

files = {m: (h, n) for l in Path(sys.argv[1]).read_text().splitlines() if l.startswith(('owner\t', 'four\t')) for _, m, h, n in [l.split()]}
skip = set(Path(sys.argv[3]).read_text().split())
assert len(skip) == 58 and sha256(Path(sys.argv[3]).read_bytes()).hexdigest() == 'bf92a6154f692ac2b734ef1837b478ba2ad20928ccd06ea884ac9198e0c07c13'
for a, b in [('SignNarrow2752', 'SignLogCapNarrow2752'), ('SignHT0Screen', 'SignLogOwnerScreen2752')]:
    assert a not in skip and b not in skip
    A, B = (read(a), read(b))
    total = net = 0
    for k, v in B.items():
        if k in ['pairs', 'rows_at']:
            continue
        assert norm(A[k]) == norm(v), k
        if k.endswith('_at') or k.endswith('Code'):
            continue
        t = v.partition(':= by')[2] if 'theorem' in v else v
        if not t:
            continue
        t = t.replace('(by omega)', '(o7 _)').replace('(by decide)', '(d7 _)')
        total += len(''.join(t.split()).encode())
        net += len(''.join(re.sub("[\\w'.]+", lambda m: m[0][:3], t).split()).encode())
    print(total, net)
R = read('SignHT0Rows')
assert norm(R['pairs'].split(':= by')[0]) == norm(B['pairs'].split(':= by')[0])
