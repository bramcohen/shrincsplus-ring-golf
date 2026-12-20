"""Check that the outer central helper cannot supply an inner position."""
def check():
    count = 0
    for j in range(10):
        for u in range(2**j):
            x = (1024*2**j + u - 1024) % 2049
            half = 2**(9-j)
            assert (2*x+1)*half <= 512 or (2*x-1)*half >= 768
            count += 1
    print(count, "outer central continuations")


if __name__ == "__main__":
    check()
