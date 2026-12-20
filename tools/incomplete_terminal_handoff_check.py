"""Check a new arrival is billed once over two consecutive words."""
from itertools import product


def valid(x):
    return x != 'dark'


runs = ['dark', 'initial', 'arrives', 'stays', 'joins']
count = 0
for a, b in product(runs, repeat=2):
    live = a in ('stays', 'joins')
    starts = b in ('initial', 'stays')
    if live != starts or (valid(a) and b in ('arrives', 'joins')):
        continue
    charge_a = valid(a)
    charge_b = valid(b) and not starts
    assert charge_a + charge_b == int(valid(a) or valid(b))
    count += 1
print(count, "compatible transitions")
