"""Verify that every read lands at the correct horizon and window width."""
def check():
    seen = set()
    for b in (28, 32):
        for i in range(1, 5):
            t = b+i
            for inner in (False, True):
                if inner and i == 4:
                    continue
                h = 10 if inner or t >= 35 else 11
                width = 2**(h-1-int(inner))
                if t+h == 46:
                    assert t == 36 and not inner
                    continue
                seen.add((t+h, width))
    assert seen == ({(t, 256) for t in range(39, 46)}
                    | {(t, 1024) for t in range(40, 46)} | {(45, 512)}) - {(42, 256)}
    print(len(seen), "distinct capacity reads")


if __name__ == "__main__":
    check()
