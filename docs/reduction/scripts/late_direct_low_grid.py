"""Compare the low-degree and rectangular pick coordinates."""


def check(n, m):
    count = 0
    for d in range(min(n + 1, m)):
        for e in range(d + 1):
            for x in range(n + 1):
                for y in range(n + 1):
                    low = m * (x + y) + x == m * d + e
                    rectangular = x + (n + 1) * y == e + (n + 1) * (d - e)
                    if low != rectangular:
                        raise ArithmeticError((n, m, d, e, x, y))
                    count += 1
    return count


if __name__ == "__main__":
    print(sum(check(n, m) for n in range(29) for m in range(7)))
