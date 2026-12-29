"""Check the startup limit and separate normalized entry allowances."""


def check():
    assert 4_416_150_000 < 2**36
    for stage, steps in (("ht2", 5523), ("ht1", 4), ("ht0", 4)):
        assert steps <= 10_000_000
        print(stage, 10_000_000 - steps)


if __name__ == "__main__":
    check()
