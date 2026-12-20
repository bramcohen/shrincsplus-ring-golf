"""Partition all valid runs for paid and unpaid starts."""
runs = [('dark',)] + [('initial', d) for d in range(5)]
for i in range(4):
    runs.extend([('visit', i), ('send', i)])
    runs.extend(('joins', i, d) for d in range(i+1, 5))
count = 0
for paid in (True, False):
    for x in runs:
        initial = x[0] == 'initial'
        old = initial and not paid
        new = x[0] in ('visit', 'send', 'joins') or (initial and paid)
        assert (old or new) == (x[0] != 'dark')
        assert not (old and new)
        if x[0] in ('initial', 'joins') and x[-1] == 4:
            assert old or new
        count += 1
print(count, "run classifications")
