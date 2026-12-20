"""Check that the suffix of each failed-slot list contains only earlier dates."""
def check():
    count = 0
    for m in range(16):
        failed = [i for i in reversed(range(4)) if m >> i & 1]
        for r, i in enumerate(failed):
            assert i < 4 and all(j < i for j in failed[r+1:])
            for b in (28, 32):
                assert 29 <= b+i+1 <= 36
                if i < 3:
                    assert b+i+1 <= 35
                count += 1
    print(count, 'failed-slot dates')


if __name__ == "__main__":
    check()
