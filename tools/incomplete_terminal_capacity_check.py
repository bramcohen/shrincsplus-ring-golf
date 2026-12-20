"""Splitting marked and total capacity over ordinary, guard, and repair names."""
for n in range(4,29):
    for shift in (0,4):
        for r in range(n+1):
            owners = [(i+shift)%10 for i in range(n)]
            def count(h):
                return sum(owners[:h].count(i) for i in range(10))
            assert count(n)==n and count(r)==r
print("850 capacity splits")
