"""Disjoint signer budgets on the SignerClosure2752 --cuts --boundary S --manifest output."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'tools'))
from build import header_imports

assert __debug__
lines = [line for line in Path(sys.argv[1]).read_bytes().splitlines(True)
         if line.startswith((b'owner\t', b'four\t', b'extra\t'))]
assert sha256(b''.join(lines)).hexdigest() == 'a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce'
redirect = {'Uniform2752OwnerStops': 'Uniform2752CarryPath',
            'HT3LaunchImageCalls': 'HT3LaunchCallTrace',
            'Uniform2752JoinLeafDet': 'Uniform2752JoinLeafBuild'}
edges, sizes, source = {}, {}, {}
with subprocess.Popen(['git','cat-file','--batch'],
                      stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
    for line in lines:
        role, m, h, b = line.decode().split()
        if role == 'extra':
            continue
        proc.stdin.write((h+'\n').encode())
        proc.stdin.flush()
        assert proc.stdout.readline().split() == [h.encode(), b'blob', b.encode()]
        sizes[m] = int(b)
        source[m] = proc.stdout.read(int(b)).decode()
        imports = header_imports(source[m])
        assert proc.stdout.read(1) == b'\n'
        edges[m] = {redirect.get(i,i) for i in imports}
    proc.stdin.close()
assert proc.returncode == 0
for v in edges.values():
    v.intersection_update(sizes)


def reach(roots, stop=()):
    seen = set()
    pending = list(roots)
    while pending:
        m = pending.pop()
        if m in seen or m in stop:
            continue
        seen.add(m)
        pending.extend(edges[m])
    return seen


def report(label, ms):
    print(label, len(ms), sum(sizes[m] for m in ms))


O, B, F, L = roots = ['SignLogOwnerComplete2752', 'SignLogBootComplete2752',
                      'SignCallFloor2752', 'SignLogCapLocalWitness2752']
J, P = 'SignLogS11Complete2752', 'SignLogOwnerPhysical2752'
assert reach(roots) == sizes.keys()
groups = defaultdict(set)
for tag, root in zip('OBFL',roots):
    groups[tag] = reach([root])
    report(tag, groups[tag])
parts = defaultdict(set)
for m in sizes:
    parts[''.join(k for k in groups if m in groups[k])].add(m)
for tag in sorted(parts):
    report(tag, parts[tag])
for tag in ('B','F','L','O','J','P','BJ','BJP','BF','BFJ','BFJP','BFJPL'):
    stop = {dict(zip('OBFLJP', roots+[J,P]))[c] for c in tag}
    report('cut '+tag, sizes.keys()-reach(roots,stop))
stop = {B,F,J,P,L}
live = reach(roots,stop)
for m in sorted(live):
    if 'Owner' in m and ('PhysicalRows' in m or 'Complete' in m):
        print(m,sorted(edges[m]-stop))
rank = sorted(((sum(sizes[k] for k in live-reach(roots,stop|{m})),m)
               for m in live),reverse=True)
print(rank[:12])
for m in ['SignLogS11Owner2752','SignLogOwnerReferenceCarry2752','SignLogUpperRecorded2752']:
    report(m,reach([m],stop))
    print(sorted(edges[m]))
