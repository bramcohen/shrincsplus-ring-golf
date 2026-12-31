"""Usage: NextFive2752.py DIR REPORT path/to/IssuedRoots2752.py"""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import ast
import re
import runpy
import sys

script = sys.argv.pop()
with redirect_stdout(StringIO()):
    inventory = runpy.run_path(script)
src = Path(sys.argv[1]) / 'hand-src'
raw = {n: (src / (n + '.lean')).stat().st_size for n in inventory['before']}
assert len(raw) == 13954
prices = inventory['cost']
order = sorted(raw, key=lambda n: (-raw[n], n))
omit = re.compile(
    'Retained(Arithmetic|Donor|RankPacking|SelectionTab|FrontMenus)|RimArithmeticEndExact78'
    '|FinalPProduct(FullLowDefs|EBankDefs)|CachedRows'
    '|InteriorBandSieve(ColData|ColGroups|SetsData|ShortData|Pieces)|LowTables')
remaining = [n for n in order if not omit.search(n)]
for names in (order[5:10], remaining[:5], sorted(remaining, key=lambda n: (-prices[n], n))[:5]):
    for n in names:
        print(n, raw[n], prices[n])
    print('total', sum(raw[n] for n in names), sum(prices[n] for n in names))

codec = runpy.run_path(str(Path(__file__).resolve().parents[3] / 'generators/image_streams_2752.py'))
model = (src / 'Uniform2752InteriorBandTransportCheckG.lean').read_text()
fields = re.findall(r'def (\w+) : List \(List Nat\) := (.*)', model)
assert [n for n, _ in fields] == ['JG'] + ['WG' + str(i) for i in range(25)]
discount = 0
for name, literal in fields:
    rows = ast.literal_eval(literal)
    h, w, k = (130, 40, 2) if name == 'JG' else (1 if name == 'WG24' else 64, 32, 1)
    assert len(rows) == h and all(len(row) == w for row in rows)
    data = b''.join(x.to_bytes(k, 'little') for row in rows for x in row)
    text = codec['legacy_encode'](data)
    back = codec['legacy_decode'](text)
    assert back == data
    cells = [int.from_bytes(back[i:i+k], 'little') for i in range(0, len(data), k)]
    assert [cells[i:i+w] for i in range(0, len(cells), w)] == rows
    discount += len(literal) - len(text)
print('literal saving before syntax', discount)
assert discount == 235449
