"""Check step decoding and the repeated-offer traversal bound."""


def check():
    for step in range(2*12250):
        j, b = divmod(step, 2)
        assert (step & 1) == b
        assert ((step >> 1) << 5) == 32*j
        assert 64*b ^ 64 == 64*(1-b)
        assert (0x104000+32*j+28) % 2**32 != 0
    assert 19+1+13+5 == 38
    print("24500 side and index combinations")


if __name__ == "__main__":
    check()
