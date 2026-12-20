"""Check that essentially simultaneous aliases must share the endpoint."""
def check():
    count = 0
    for j in range(9):
        for h in range(1, 9):
            for x in range(2**j+1):
                if x == 2**j and j != 0:
                    continue
                if h >= j:
                    shift = 2**(h-j)
                    relative = {((1024+x)*shift+d-1024) % 2049 for d in range(shift)}
                    assert relative.isdisjoint(range(2**h, 2**(h+1)+1))
                else:
                    shift = 2**(j-h)
                    assert ((1024+x)//shift-1024) % 2049 not in range(2**h, 2**(h+1)+1)
                    for z in range(2**h, 2**(h+1)+1):
                        assert (1024+x-(1024+z)*shift) % 2049 >= shift
                count += 1
    print(count, "early marker comparisons")


if __name__ == "__main__":
    check()
