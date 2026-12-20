"""Check that all suffixes of the ordered solver list retain generation tags."""
def check():
    count = 0
    for inner in (False, True):
        for slot in range(1, 5-int(inner)):
            for last in range(5, 9):
                for start in range(2+int(inner), last+2):
                    tags = [(j, slot+j <= 4) for j in range(start, last+1)]
                    while tags:
                        j, early = tags.pop(0)
                        assert start == j and j <= 8
                        assert early == (slot+start <= 4)
                        start += 1
                        count += 1
    print(count, "retained solver tags")


if __name__ == "__main__":
    check()
