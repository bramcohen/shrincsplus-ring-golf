"""Count candidate (b,p,t,D,k) positions before checking hot and cold coefficients."""


def count(q, m):
    return sum(
        d + 1
        for b in range(q + 1)
        for p in range(min(25, b) + 1)
        for t in range(p + 1)
        for d in range(m, b - p + 1)
    )


def main():
    old = new = 0
    for q in range(6, 29):
        m = 2 if q <= 7 else 1 if q <= 19 else 0
        a, b = count(q, 0), count(q, m)
        assert a >= b
        assert a - b == sum(
            (d + 1) * (q - d + 1) * (q - d + 2) * (q - d + 3) // 6
            for d in range(m)
        )
        if m:
            old += a
            new += b
            print(q, a, b)
    print(old, new, old - new)


if __name__ == "__main__":
    main()
