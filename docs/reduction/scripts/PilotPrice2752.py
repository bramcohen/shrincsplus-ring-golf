"""Pass the pack41 members TSV. Run from the repository root."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
import subprocess
import sys

assert len(sys.argv) == 2
with redirect_stdout(StringIO()):
    f = runpy.run_path(str(Path(__file__).with_name('ForecastSplit2752.py')))
manifest = f['manifest']
purchases = {n: rev for _,rev,names in f['groups'] for n in names}
assert len(purchases) == 609
sources = f['sources']
pilots = {
    1:'1b3b8295c663b13817b13b31b204cc397582d05b',
    2:'9ed3cfe3b3eebe0a2c89cbc4a643f9fe4457fb8b',
    3:'a8bf503578658d9454640e330b326c33a6460794',
    4:'d2e3ecdbbd5182ccfa1e8dd89ce37b45f286db44',
    5:'c3d7b5f8f6189fab40239a89422bbb0feb156e71',
    6:'0bbd4a96e5f73b59b49fd14992ae62c2ff3aa4ca',
    7:'f8d672e16181d181d8f9ad87a613d36eb3fbd21a',
    9:'1e697f64daad97a558cf1d1b97965f7fac1216bb',
    10:'e003f9b54ffb2b02aac592bbe66435cf2decd3e7',
    'extra':'fe02e3c46b6591cd1b37ed7fd4003a5e265a6fce',
}
used = set()
saving = matched = raw = 0
for rank,rev in pilots.items():
    base = 'dd3892580f1720c71538576107b48598f60d85f6' if rank == 3 else rev+'^'
    paths = subprocess.check_output(['git','diff','--name-only',base,rev,'--','src']).decode().splitlines()
    names = [Path(p).stem for p in paths]
    assert used.isdisjoint(names)
    used.update(names)
    old = {n:(z,h) for n,z,h in sources(base,names)}
    new = {n:(z,h) for n,z,h in sources(rev,names)}
    same = [n for n in names if old[n] == manifest.get(n)]
    charged = [n for n in names if n in purchases]
    assert len(charged) in (0,len(names))
    if charged:
        assert len({purchases[n] for n in names}) == 1
        assert old == {n:(z,h) for n,z,h in sources(purchases[names[0]],names)}
        assert all(new[n] != manifest.get(n) for n in names)
    a,b = [sum(z for z,h in data.values()) for data in (old,new)]
    if rank == 'extra':
        print('before extra',len(used)-len(names),raw,saving,matched)
    raw += a-b
    saving += (a-b) if charged else 0
    matched += sum(old[n][0]-new[n][0] for n in same)
    print(rank,len(names),a,b,a-b,len(charged),len(same),sum(manifest.get(n,(0,''))[0] for n in names))
print('distinct files, raw delta, B delta, int3 matched delta',len(used),raw,saving,matched)
a,b,total = sum(f['a'].values()),sum(f['b'].values()),sum(f['budgets'].values())
print('A B C total gap',a,b-saving,total-a-b,total-saving,total-saving-2**25)
