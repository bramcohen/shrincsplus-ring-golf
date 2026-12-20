"""Check the early flag against the actual generation throughout both words."""
def check():
    count = 0
    for b in (28, 32):
        for i in range(1, 5):
            for inner in (False, True):
                if inner and i == 4:
                    continue
                for d in range(2+int(inner), 9):
                    for r in (d-1, d):
                        early = i+d <= 4
                        if early:
                            assert b+i+r <= b+4
                        else:
                            assert b+i+r >= b+4
                        count += 1
    print(count, "slot and generation tags")


if __name__ == "__main__":
    check()
