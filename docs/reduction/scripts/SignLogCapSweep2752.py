"""Check suffix and cursor accounting for a capped labelled scan."""


def check():
    total = 0
    for n in range(257):
        bucket = list(range(n))
        for slots in (0, 1, n//2, n, n+1, 1150000):
            seen = []
            for label in bucket:
                if len(seen) == slots:
                    break
                seen.append(label)
            assert seen == bucket[:slots]
            assert bucket[len(seen):] == bucket[slots:]
            total += 1
    print(total, "bounded sweeps")


if __name__ == "__main__":
    check()
