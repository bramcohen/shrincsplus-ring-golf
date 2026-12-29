"""Check contiguous packing of a rank table against scalar sums."""
from random import Random


def packed(v, rows):
    stride = ((sum(v)+1)*(sum(map(sum, rows))+1)).bit_length()
    width = len(v)
    a = sum(x << (j*stride) for j, x in enumerate(reversed(v)))
    b = sum(x << ((i*width+j)*stride) for i, row in enumerate(rows)
            for j, x in enumerate(row))
    z = a*b
    return [(z >> (((i+1)*width-1)*stride)) % (1 << stride) for i in range(len(rows))]


def main():
    rand = Random(2752)
    tested = 0
    for n, c, bits in [(0, 0, 0), (1, 6, 1200), (4, 7, 1500),
                       (6, 10, 2100), (8, 19, 3260), (12, 28, 6250)]:
        v = [rand.getrandbits(bits) for _ in range(n+1)]
        rows = [[rand.getrandbits(512) for _ in v] for _ in range(c+1)]
        assert packed(v, rows) == [sum(a*b for a, b in zip(v, row)) for row in rows]
        tested += c+1
    print(tested, "rank sums")
    for n in (6, 10, 19, 28):
        print(n, "flattened entries at c=28", (n+1)*29, "versus", (2*n+1)*29)


if __name__ == "__main__":
    main()
