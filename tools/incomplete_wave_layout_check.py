"""Compare the consecutive stock layout to all solver class fields."""
def check():
    count = 0
    for inner in (False, True):
        for i in range(1, 5):
            for last in range(9):
                for tail in (-1, 0, 1):
                    fields = [(1024//2**j-512//2**last, 1+2**(j-1-int(inner)),
                               3*2**(j+1+tail), i+j <= 4)
                              for j in range(last+1) if 2+int(inner) <= j]
                    start = 2+int(inner)
                    assert len(fields) == max(0, last+1-start)
                    for j, (w, n, r, e) in enumerate(fields, start):
                        assert w+512//2**last == 1024//2**j
                        assert n == (2**j)//(4 if inner else 2)+1
                        assert r == 3*2**(j+1+tail)
                        assert e == (j <= 4-i)
                    count += 1
    print(count, "class layouts")


if __name__ == "__main__":
    check()
