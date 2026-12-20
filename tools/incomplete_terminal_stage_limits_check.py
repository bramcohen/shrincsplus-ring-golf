"""Check every feasible incoming, arrival and repair size through the cap."""
count = 0
for k in range(29):
    for h in range(29-k):
        for n in range(h+1):
            for a in range(h-n+1):
                rest = h-n-a
                assert k <= 28 and n <= 28-k and n+a <= h
                assert rest+k+n <= 28 and rest+(k+n) <= k+h
                for r0 in range(n+1):
                    for r1 in range(a+1):
                        assert r0+r1 <= h and r0+r1+rest <= h
                        count += 1
print(count, "size and mark limits")
