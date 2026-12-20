"""Move each noncenter guard role back through every target prefix."""
from itertools import product

count = 0
for cut in (36,40):
    c = 44-cut
    for q in range(2**c):
        for lag in (0,1):
            for off in range(1024,1025+2**lag):
                lifted = (2**lag)*q+off
                assert 1024 <= lifted <= 1024+2**(c+lag)
                for start in (0,1,511,1024,2048):
                    target = (2**c*start+q)%2049
                    actual = (2**lag*target+off)%2049
                    assert actual == (2**(c+lag)*start+lifted)%2049
                    count += 1
print(count, "guard role translations")
