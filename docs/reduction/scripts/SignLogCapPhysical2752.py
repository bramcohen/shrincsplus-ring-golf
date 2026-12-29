"""Check active row, counter, and address indexing on boundary examples."""


def check():
    n = 0
    for j in range(15):
        limit = 2**25 - 2**21*j
        for i in (j, limit-1):
            rem = 2**25-1-i
            assert 2**25-1-rem == i
            assert i + j*2**21 < 2**25
            for stage, name in enumerate(("owner", "ht0", "ht1", "ht2")):
                if stage:
                    assert int(name[-1])+1 == stage
                assert 0 <= rem < 2**25
                n += 1
    print(n, "active row endpoints")


if __name__ == "__main__":
    check()
