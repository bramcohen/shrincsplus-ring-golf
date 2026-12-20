"""Check every possible slot and load against the physical retained horizon."""
def check():
    count = 0
    for b in (28, 32):
        for i in range(1, 5):
            for inner in (False, True):
                if inner and i == 4:
                    continue
                for p in range(30):
                    t = b+i
                    last = 7 if inner else (8 if t <= 34 else min(7, 9-i+(p <= 10)+(p <= 5)))
                    for d in range(2+int(inner), last+1):
                        assert d <= 8 and t+d < 44
                        assert (i+d <= 4) == (t+d <= b+4)
                        count += 1
    print(count, "physical generation tags")


if __name__ == "__main__":
    check()
