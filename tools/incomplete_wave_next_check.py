"""Verify separation of two activations within consecutive words."""
def check():
    count = 0
    for lag in range(1, 8):
        for start in (0, 1024, 1025):
            for x in range(2**lag):
                for y in range(2**lag):
                    assert (start*2**lag+x-y) % 2049 not in (1024, 1025)
                    count += 1
    print(count, "activation separations")


if __name__ == "__main__":
    check()
