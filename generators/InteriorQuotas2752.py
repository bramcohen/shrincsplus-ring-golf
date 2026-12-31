"""Print the 75 Interior allowances in low-first 32-bit lanes."""
from pathlib import Path

source = Path(__file__).resolve().parents[1] / 'docs/reduction/InteriorJointClosure2752.md'
table = source.read_text().split('The exact 75-entry integer table', 1)[1].split('| **Column sums**', 1)[0]
values = []
for line in table.splitlines():
    if line.startswith('| ') and line[2].isdigit():
        q, a, _, b, _, c, _ = map(int, line.replace(',', '').strip('|').split('|'))
        assert q == 4 + len(values) // 3
        values.extend((a, b, c))
assert len(values) == 75 and all(0 <= n < 2**32 for n in values)
assert [sum(values[k::3]) for k in range(3)] == [1632531462, 560484232, 27752549]
assert sum(values) == 2220768243
word = sum(n << (32 * i) for i, n in enumerate(values))
assert list(word.to_bytes(300, 'little')) == list(b''.join(n.to_bytes(4, 'little') for n in values))
print(f'def capWord : Nat := 0x{word:x}')
