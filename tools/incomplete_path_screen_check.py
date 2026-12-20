"""Count the interval witnesses needed for both site and predecessor bounds."""
from incomplete_path_discount_check import certificate

count = shifted = 0
for q in range(4, 29):
    known, previous, rows, _ = certificate(q)
    assert known[45] == 2*q and previous[45] == 3*q
    for t in range(1, 45):
        for intervals in rows[t]:
            for low, h, m in intervals:
                assert 1 <= low <= 2049 and 1 <= h <= 11 and t+h <= 45
                assert 0 <= m <= 2049 and (not m or h == 11)
                count += 1
                shifted += m > 0
print(count, "intervals including", shifted, "with a positive correction")
