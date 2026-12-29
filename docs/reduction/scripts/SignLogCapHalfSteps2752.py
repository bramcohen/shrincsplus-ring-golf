"""Check both discovery orders with asymmetric exhaustion."""

for left in range(15):
    for right in range(15):
        stop = min(2*left, 2*right+1)
        count = 0
        full, stopped = [], []
        for k in range(30):
            assert count == min(k, stop)
            side, j = k % 2, k // 2
            if k < stop:
                full.extend((x, j) if side else (j, x) for x in range(j+side))
                count += 1
            if j < (stop+1-side)//2:
                stopped.extend((x, j) if side else (j, x)
                               for x in range(min(j+side, (stop+side)//2)))
        assert full == stopped and count == stop
print("6750 scheduled half-steps")
