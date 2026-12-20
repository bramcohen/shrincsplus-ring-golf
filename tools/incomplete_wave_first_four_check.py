"""Check first contact and early-window membership for each retained test."""
def check():
    count = 0
    for b in (28, 32):
        for inner in (False, True):
            for i in range(1, 5-int(inner)):
                for d in [0, *range(2+int(inner), 9)]:
                    for r in (range(1+int(inner)) if not d else (d-1, d)):
                        date = b+i+r
                        early = not d or i+d <= 4
                        assert (b <= date-1 < b+4) if early else (date >= b+4)
                        count += 1
    print(count, "first contact classifications")


if __name__ == "__main__":
    check()
