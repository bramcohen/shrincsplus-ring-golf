"""Check the age ranges needed for prior activations and earlier repairs."""
def check():
    count = 0
    for i in range(1, 5):
        for j in range(10-i):
            for s in range(4):
                assert max(0, i-1-s)+j <= 8
                assert s <= i-1+9
                if s < i-1:
                    assert (i-1)-s+j < 9
                count += 1
    print(count, "same-word exclusion cases")


if __name__ == "__main__":
    check()
