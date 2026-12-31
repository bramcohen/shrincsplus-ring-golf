"""Verify the two local cycle envelopes and the PAD reserve."""
def check():
    setup = 22 + 17
    suffix = max(13 + 4*(n-13) for n in range(13, 26))
    assert setup + 73 + suffix == 173 <= 206
    assert setup + 12179 + suffix == 12279 <= 206 + 65536
    assert 5*4 < 206
    assert 14*65536 + 6058 + 10**6 + 80441 < 4*10**6
    print("Ordinary bounds 173 and 12279, 14-hit reserve fits")


if __name__ == '__main__':
    check()
