"""Check the support of each possible five-bit header pair."""


def check():
    for start in range(32):
        for length in range(32):
            for limit in range(30):
                old = [s for s in range(limit) if start <= s < start + length]
                new = [start + r for r in range(min(length, max(0, limit - start)))]
                if old != new:
                    raise ArithmeticError((start, length, limit))
    return 32 * 32 * 30


if __name__ == "__main__":
    print(check())
