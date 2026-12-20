"""Check the low-generation alternatives and the first noncentral tier."""
def check():
    count = 0
    for inner in (False, True):
        h = 10
        lo, hi = (512, 768) if inner else (0, 512)
        for i in range(h):
            for x in range(2**i+1):
                half = 2**(h-i-1)
                if (2*x+1)*half <= lo or hi <= (2*x-1)*half:
                    continue
                if i <= int(inner):
                    assert x == int(inner)
                else:
                    level = i + int(x*1024 in (lo*2**i, hi*2**i))
                    assert level >= 2+int(inner)
                count += 1
    print(count, "level alternatives")


if __name__ == "__main__":
    check()
