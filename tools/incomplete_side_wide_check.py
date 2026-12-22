"""Compare parallel rate calculations with the scalar recurrence by distance."""
from incomplete_side_witness import cutoff


def rates(w, n, length, height, cap, j):
    o = ((1 << (n*w))-1)//((1 << w)-1)
    d = ((n << (n*w))-(o << w))//((1 << w)-1)

    def flags(z):
        return (z & (o << 16)) >> 16

    def sub(x, y):
        z = (o << 16) + x - y
        return z & (flags(z)*65535)

    def reduce(x):
        return x-flags(x+o*(65536-2049))*2049

    residue, remaining, value = reduce(3074*o-d), cap*o, 0
    for i in range(height):
        if j <= i:
            return value+remaining
        span = 1 << (11-j+i)
        width = (length << i)+1
        a = reduce(residue+o*(2049-span))
        v, u = sub(width*o, a), sub(a+span*o, 2049*o)
        hits = (v-sub(v, span*o))+(u-sub(u, width*o))
        rest = sub(remaining, hits)
        value += (remaining-rest) << (j-i)
        remaining = rest
        residue = reduce(reduce(2*residue+1024*o))
    return value


count = 0
for w, n, length, height, cap in [(192, 2048, 5, 7, 6), (17, 2048, 1, 10, 28),
                                  (32, 513, 8, 7, 2), (64, 1025, 3, 8, 0)]:
    for j in range(11):
        b = 1 << (10-j)
        expected = [cutoff(length, height, cap, b+d, j, 0)[1] for d in range(n)]
        packed = rates(w, n, length, height, cap, j)
        assert packed == sum(v << (w*d) for d, v in enumerate(expected))
        count += n
print(f"{count} parallel prices passed")
