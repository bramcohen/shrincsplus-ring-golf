"""Compare stopped lists with both physical draw orders."""

cases = 0
for left in range(33):
    for right in range(33):
        stop = min(2*left, 2*right+1)
        raw = (list(range(left)), list(range(right)))
        short = (raw[0][:(stop+1)//2], raw[1][:stop//2])
        for k in range(2*max(left, right)+2):
            side, j = k % 2, k//2
            assert (j < len(short[side])) == (k < stop)
            if k < stop:
                x = short[side][j]
                assert x == raw[side][j] and x not in short[side][:j]
                assert short[1-side][:j+side] == raw[1-side][:j+side]
            cases += 1
for n in (255, 256, 257):
    xs = list(range(0, 128*n, 128))
    assert all(len(xs[:j+1]) <= 256 for j in range(min(n, 256)))
    assert (len(xs) > 256) == (n == 257)
print(cases, "half-step checks and three bucket boundaries")
