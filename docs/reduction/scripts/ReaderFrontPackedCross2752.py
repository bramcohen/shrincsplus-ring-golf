"""Replay all retained prices with the historical sieve and a direct table decoder."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

tables = '2a54a2d0dd4690a810aca9b38fa59d1732b3fbcc'
sieve_revision = '3ebc9588313a461fe839d02c28a575bafeb3e74a'
scripts = Path(__file__).resolve().parent
for module in ('Uniform2754WorkerThreeEarlySieve', 'Uniform2754WorkerThreeEarlyWave'):
    path = f'docs/reduction/scripts/{module}.py'
    pinned = subprocess.check_output(['git', 'show', f'{sieve_revision}:{path}'])
    assert (scripts / f'{module}.py').read_bytes() == pinned
sys.path.insert(0, str(scripts))
import Uniform2754WorkerThreeEarlySieve as sieve


def source(name):
    return subprocess.check_output(['git', 'show', f'{tables}:src/{name}.lean'], text=True)


def unpack(word, base, count):
    for _ in range(count):
        word, value = divmod(word, base)
        yield value


dated = {}
rows = re.findall(r'(?ms)^def datedRow(\d+)\b([^\n]*\n.*?)(?=^def |\Z)',
                  source('Uniform2752RetainedDated'))
for end, body in rows:
    for date, triple, ordinary in re.findall(
            r'if j = (\d+) then \(if b then (0x[0-9a-f]+) else (0x[0-9a-f]+)\)', body):
        dated[int(end), int(date), 0] = int(ordinary, 16)
        dated[int(end), int(date), 1] = int(triple, 16)
assert len(dated) == 648

raw = source('Uniform2752RetainedArithmetic')
words = {name: int(value, 16) for name, value in re.findall(
    r'(?m)^def (front\d+) : ℕ := (0x[0-9a-f]+)', raw)}
cases = sorted((int(e), int(j), int(b), fields.split(',')[-1].strip())
               for e, j, b, fields in re.findall(
                   r'(?m)^def a(\d+)_(\d+)_(\d+) : Raw := ⟨([^⟩]+)⟩', raw))

digest = sha256()
counts = [0, 0]
rates = set()
for end, date, triple, entry in cases:
    packed = words[entry] if entry in words else int(entry, 0)
    slots = list(unpack(dated[end, date, triple], 2**16, 45))
    rate = -(-max(slots[date+1:date+(3 if triple else 10)])//32)
    fields = tuple(unpack(packed, 2**225, 7))
    first = max(5-date, 0)
    if triple:
        price = -(-(rate*(rate-1)*(rate-2)*2**224)//2048**3)
        expected = (0, price if first == 0 else 0, price*max(2-first, 0), 0, 0, 0, 0)
    else:
        rates.add(rate)
        expected = sieve.sieve(29, rate)[min(first, 2)]
    assert fields == expected, (end, date, triple, rate)
    counts[triple] += 1
    digest.update((' '.join(map(str, (end, date, triple, rate, *fields)))+'\n').encode())

assert counts == [324, 288]
print('checked', len(cases), 'cases', 7*len(cases), 'prices', len(rates), 'ordinary rates')
print(digest.hexdigest())
