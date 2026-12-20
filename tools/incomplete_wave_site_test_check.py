"""Recover a physical position for each retained noncentral tier."""
def check():
    count = 0
    for b in (28, 32):
        for i in range(1, 5):
            t = b+i
            for inner in (False, True):
                if i == 4 and inner:
                    continue
                h = 10 if inner or t >= 35 else 11
                lo, hi = (512, 768) if inner else (0, 2**(h-1))
                scale = 2**(h-10)
                for r in range(h):
                    for x in range(2**r+1):
                        half = 2**(h-r-1)
                        if (2*x+1)*half <= lo or hi <= (2*x-1)*half:
                            continue
                        edge = x*2**h in (lo*2**r, hi*2**r)
                        d = 0 if r <= int(inner) else r+int(edge)
                        if 2+int(inner) <= d <= 8:
                            assert r <= d and d < h
                            assert x < 2**r
                            assert d == r or x*1024*scale in (lo*2**r, hi*2**r)
                            count += 1
    print(count, "retained tier witnesses")


if __name__ == "__main__":
    check()
