"""Split the optional diagnostic from the original Lean source into a fresh directory."""
from ast import literal_eval
from hashlib import sha256
from math import comb
from pathlib import Path
from subprocess import check_output
from sys import argv

base = 'cee444f0abf4f09f2509f38dac20fcf8d441ef0a'
source = check_output(['git', 'show', base + ':src/MorePairs.lean'])
assert sha256(source).hexdigest() == 'cf218ddf68917d1c9e746ae76e1fe5f7aebcbf6684c28310c65b37a78fb5fb8a'
text = source.decode()
start = text.index('-- Each entry')
totals = text.index('def totals')
checked = text.index('theorem checked')
rates = text.index('def rates')
rows = literal_eval(text[text.index(':= [', text.index('def rows')) + 3:totals].strip())
nums = literal_eval(text[text.index(':= [', totals) + 3:text.index('def indices')].strip())
assert [(u, q) for u, q, _ in rows] == [(16, q) for q in range(10, 28)] + [(32, q) for q in range(15, 28)]
assert all(len(items) == q-1 and all(len(r) == 4 for r in items) for _, q, items in rows)
assert [sum(comb(q, i) * sum(r) for i, r in enumerate(items, 1)) for _, q, items in rows] == nums
print(len(rows), sum(len(items) for _, _, items in rows))
main = text[:start] + text[totals:checked] + text[rates:].replace('#print axioms checked', '#print axioms bridge')
audit = 'import MorePairs\n' + text[text.index('namespace '):totals] + text[checked:rates]
audit += '#print axioms checked\nend Short2755.Primary.MorePairs\n'
out = Path(argv[1])
out.mkdir()
for name, body in [('MorePairs', main), ('MorePairsAudit', audit)]:
    raw = body.encode()
    (out / (name + '.lean')).write_bytes(raw)
    print(name, len(raw), sha256(raw).hexdigest())
