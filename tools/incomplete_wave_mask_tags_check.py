"""Verify valid dates for tests generated at every failed-mask slot."""
def check():
    count = 0
    for b in (28, 32):
        for mask in range(16):
            for good in (False, True):
                for slot in range(4):
                    if not mask >> slot & 1:
                        continue
                    i = slot+1
                    for inner in (False, True):
                        if inner and not (good and i < 4):
                            continue
                        assert 1 <= i <= 4
                        assert b+i+int(inner) <= b+4
                        count += 1
    print(count, "tagged slot modes")


if __name__ == "__main__":
    check()
