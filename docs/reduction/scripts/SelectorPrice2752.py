"""Check the staged source deltas and proof interfaces for the shorter front."""
import re
import subprocess

base = '3e604e076ef0fd7f7ba26669eb44325680d6e0f3'
production = '228a314def3f75e5450d9309f94208e4b0ba7dad'
ordered = '7e3285ac7eab26cb2309238ee5d714f06e6d1773'
nine = 'bc980c847d69ea01abca4161043aa5f06c43f2bc'
selected = 'd94caa134b9a7f21655a08c8834d8e1a28516bed'

def git(*args):
    return subprocess.check_output(['git', *args])

def paths(start, stop):
    return set(git('diff','--name-only',start,stop,'--','src').decode().splitlines())

def files(ref):
    buf = git_batch(ref)
    result = {}
    for p in sorted(names):
        header, buf = buf.split(b'\n',1)
        n = int(header.split()[-1])
        result[p], buf = buf[:n], buf[n+1:]
    assert not buf
    return result

def git_batch(ref):
    return subprocess.check_output(['git','cat-file','--batch'],
        input=''.join(f'{ref}:{p}\n' for p in sorted(names)).encode())

def table(family,n):
    return {f'src/Uniform2752InteriorBandSieve{family}{i}.lean' for i in range(n)}

def size(snapshot,subset):
    return sum(len(snapshot[p]) for p in subset)

bins = table('BinsData',34)
other = table('AggData',7) | table('MinimalTable',7)
B = bins | {'src/BinDifferences2752.lean'}
A = other | {'src/MinimalReplay2752.lean','src/AggregateReplay2752.lean'}
names = paths(base,production)
assert len(names)==108 and B|A <= names
assert paths(production,ordered)==paths(ordered,nine)==B
assert paths(nine,selected)==A
initial = files(production)
for rev in (production,ordered,nine,selected):
    assert paths(base,rev)==names
    snap = files(rev)
    for p in bins:
        if rev in (production,ordered):
            assert snap[p].split(b'theorem ',1)[1]==initial[p].split(b'theorem ',1)[1]
        claim = rb'theorem rows_good : .*? := by'
        assert re.findall(claim,snap[p])==re.findall(claim,initial[p]) and len(re.findall(claim,snap[p]))==1
    for p in other:
        assert snap[p].split(b'theorem tab_ok')[1]==initial[p].split(b'theorem tab_ok')[1]
    for p in names-(A|B):
        assert snap[p]==initial[p]
    total = size(snap,names)
    price = 35357969-1238815+total
    print(rev[:9],size(snap,B),size(snap,A),total,price,price-2**25)
assert price-2**25 == 727777
