"""Validate prefix partition and terminal suffix agreement at both cuts."""


def check():
    count = 0
    for cut in (28, 32):
        size = 44 - cut
        seen = {}
        for value in range(1 << (size + 2)):
            bits = format(value, f"0{size + 2}b")
            row = bits[:size]
            assert row[36 - cut:] == bits[-10:-2]
            seen[row] = seen.get(row, 0) + 1
            count += 1
        assert len(seen) == 1 << size and set(seen.values()) == {4}
    print(count, "target words checked")


if __name__ == "__main__":
    check()
