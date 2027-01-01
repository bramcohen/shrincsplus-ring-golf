"""Check the per-bucket budget including the final reload."""


def check():
    for length in range(257):
        for credit in range(length+2):
            used = min(length, credit)
            remaining = 38*length
            for _ in range(used):
                remaining -= 19
                assert remaining >= 19
                remaining -= 19
            assert remaining == 38*(length-used)
            assert (remaining == 0) == (credit >= length)
    print("257 bucket lengths with all early cuts")


if __name__ == "__main__":
    check()
