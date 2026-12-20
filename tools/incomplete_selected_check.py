"""Check selected direct logs, pair logs and centered continuation through departure."""
from itertools import product

count = 0
for j in range(5):
    for actions in product((0,1,2),repeat=j):
        logs = {t+a for t,a in enumerate(actions) if a}
        for central in product((0,1),repeat=j+1):
            seen = {0}
            for t in range(j+1):
                if t in seen and central[t] or t+1 in logs:
                    seen.add(t+1)
            expanded = set()
            for start in logs|{0}:
                e = start
                expanded.add(e)
                while e<=j and central[e]:
                    e += 1
                    expanded.add(e)
            assert seen==expanded and max(seen)<=j+1
            assert all(t+1 in seen for t in seen if t<=j and central[t])
            count += 1
print(count, "selected stop comparisons checked")
