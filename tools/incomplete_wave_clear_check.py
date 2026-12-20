"""Verify the next-arrival exclusion for all failure masks and arrival sets."""
def check():
    count = 0
    for mask in range(16):
        for arrivals in range(16):
            clean = all(not (2*(mask % 8) >> j & 1) for j in range(4) if arrivals >> j & 1)
            assert clean == all(not (arrivals >> (i+1) & 1) for i in range(3) if mask >> i & 1)
            count += 1
    print(count, 'next-arrival exclusions')


if __name__ == "__main__":
    check()
